import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import PEqualNP.Defs

-- The alternating-rank proof is adapted from L-lib-3121 (public PR #67085).
-- The winding criterion and the elementary reader compiler are adapted from
-- L-lib-3067 (public PR #67039).

namespace PEqualNP.Outside.L_lib_3122.Alternating
open Finset Matrix
open scoped Matrix

theorem rank_sum_products {K X Y P : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype P]
    (A : P → X → K) (B : P → Y → K) (ha : LinearIndependent K A) (hb : LinearIndependent K B) :
    Matrix.rank (fun x y => ∑ p,A p x * B p y) = Fintype.card P := by
  classical
  let U : Matrix X P K := fun x p => A p x
  let V : Matrix P Y K := B
  change (U*V).rank=_
  have surj : Function.Surjective V.mulVecLin := LinearIndependent.mulVec_surjective (M:=V) hb
  have eq : (U*V).rank=U.rank := by
    rw [Matrix.rank,Matrix.rank,Matrix.mulVecLin_mul,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj)]
  exact eq.trans ((Matrix.rank_transpose U).symm.trans (LinearIndependent.rank_matrix (M:=U.transpose) ha))

theorem independent_pi_products {K I : Type*} [Field K] [Fintype I]
    (E X : I → Type*) [∀ i,Fintype (E i)] [∀ i,Fintype (X i)]
    (f : ∀ i,E i → X i → K) (h : ∀ i,LinearIndependent K (f i)) :
    LinearIndependent K (fun (e : ∀ i,E i) (x : ∀ i,X i) => ∏ i,f i (e i) (x i)) := by
  classical
  let A : Matrix (∀ i,E i) (∀ i,X i) K := fun e x => ∏ i,f i (e i) (x i)
  change LinearIndependent K A.row
  have localDual (i : I) (u : E i) : ∃ v : X i → K, ∀ j : E i,
      ∑ x, f i j x*v x = if j=u then 1 else 0 := by
    obtain ⟨v,hv⟩ := LinearIndependent.mulVec_surjective (M:=(f i : Matrix (E i) (X i) K)) (h i)
      (fun j => if j=u then 1 else 0)
    exact ⟨v,congrFun hv⟩
  choose v hv using localDual
  let B : Matrix (∀ i,X i) (∀ i,E i) K := fun x e => ∏ i,v i (e i) (x i)
  have inv : A*B=1 := by
    ext e e'
    change (∑ x : ∀ i, X i,(∏ i, f i (e i) (x i))*(∏ i,v i (e' i) (x i)))=_
    simp_rw [←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (i : I) (x : X i) => f i (e i) x*v i (e' i) x)]
    simp_rw [hv]
    by_cases eq : e=e'
    · subst e'; simp
    · obtain ⟨i,ne⟩ : ∃ i,e i≠e' i := by
        by_contra! contra
        exact eq (funext contra)
      rw [Finset.prod_eq_zero (mem_univ i) (if_neg ne)]
      simp [Matrix.one_apply,eq]
  apply Matrix.vecMul_injective_iff.mp
  intro u w eq
  have h' := congrArg (fun z => z ᵥ* B) eq
  simpa only [Matrix.vecMul_vecMul,inv,Matrix.vecMul_one] using h'
end PEqualNP.Outside.L_lib_3122.Alternating
namespace PEqualNP.Outside.L_lib_3122.Alternating
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Name (d : Nat) := Fin (d+1)
abbrev Label (a b : Nat) := Option (Name a × Fin b)

def flag {α : Type} [DecidableEq α] (x y : α) : K := if x=y then 1 else 0

def mass {a : Nat} (u : Name a) (v : Name a) : K :=
  if u=0 then 1 else flag v u

def localEntry {a b : Nat} : Label a b → (Name a→Name b)→K
  | none,_ => 1
  | some (i,j),f => flag (f i) j.succ - if i=0 then 0 else flag (f 0) j.succ

def readValue (b : Bool) : K := if b then 1 else 0

def finalEntry {a : Nat} (u : Name a) (h : Name a→Bool) : K :=
  if u=0 then readValue (h 0) else readValue (h u)-readValue (h 0)

def validPair {a b : Nat} (u : Name a) (v : Name b) : Prop := v=0 → u=0

def labelOf {a b : Nat} (u : Name a) (v : Name b) : Label a b :=
  Fin.cases none (fun j=>some (u,j)) v

def transition {a b : Nat} (u : Name a) (v : Name b) (f : Name a→Name b) : K :=
  if v=0 ∧ u≠0 then 0 else localEntry (labelOf u v) f

theorem sum_mass {a : Nat} (z : Name a) (h : Name a → K) :
    ∑ u, mass u z * h u = h 0 + (if z=0 then 0 else h z) := by
  rw [Fin.sum_univ_succ]
  simp only [mass,ite_true,one_mul,Fin.succ_ne_zero,ite_false,flag,ite_mul,zero_mul]
  cases z using Fin.cases with
  | zero => simp [fun j : Fin a=>Ne.symm (Fin.succ_ne_zero j)]
  | succ z => simp [eq_comm]

theorem transition_sum {a b : Nat} (f : Name a→Name b) (z : Name a) (v : Name b) :
    ∑ u, mass u z * transition u v f = mass v (f z) (K:=K) := by
  rw [sum_mass]
  cases v using Fin.cases with
  | zero =>
    by_cases h : z=0 <;> simp [h,transition,mass,labelOf,localEntry]
  | succ v =>
    by_cases h : z=0 <;> simp [h,transition,mass,localEntry,labelOf]

theorem final_sum {a : Nat} (h : Name a→Bool) (z : Name a) :
    ∑ u, mass u z * finalEntry u h = readValue (h z) (K:=K) := by
  rw [sum_mass]
  by_cases e : z=0 <;> simp [finalEntry,e]

private theorem independent_of_tests {I X : Type} [Fintype I] (f : I→X→K)
    (test : ∀ c : I→K, (∀ x, ∑ i, c i * f i x=0) → ∀ i, c i=0) : LinearIndependent K f := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  apply test c
  intro x
  simpa [Finset.sum_apply] using congrFun h x

theorem mass_independent (a : Nat) : LinearIndependent K (mass (a:=a) (K:=K)) := by
  apply independent_of_tests
  intro c z
  have eval (u : Name a) : c 0 + (if u=0 then 0 else c u)=0 := by
    rw [←sum_mass u c]
    simpa [mul_comm] using z u
  have zero : c 0=0 := by simpa using eval 0
  intro u
  by_cases hu : u=0
  · simpa [hu] using zero
  · simpa [hu,zero] using eval u

theorem final_independent (a : Nat) : LinearIndependent K (finalEntry (a:=a) (K:=K)) := by
  apply independent_of_tests
  intro c z
  have zero : c 0=0 := by
    have h := z (fun _=>true)
    rw [Fin.sum_univ_succ] at h
    simpa [finalEntry,readValue] using h
  intro u
  by_cases hz : u=0
  · simpa [hz] using zero
  have h := z (fun i=>decide (i=u))
  have val (j : Name a) : finalEntry j (fun i=>decide (i=u))=(if j=u then (1:K) else 0) := by
    by_cases z : j=0 <;> simp [finalEntry,readValue,z,hz,Ne.symm hz]
  simpa [val,mul_ite] using h

private def spike {a b : Nat} (u : Name a) (v : Fin b) (i : Name a) : Name b :=
  if i=u then v.succ else 0

theorem entry_independent (a b : Nat) : LinearIndependent K (localEntry (a:=a) (b:=b) (K:=K)) := by
  apply independent_of_tests
  intro c z
  have expansion (f : Name a→Name b) :
      c none + ∑ u : Name a, ∑ v : Fin b, c (some (u,v)) * localEntry (some (u,v)) f=0 := by
    simpa only [Fintype.sum_option,Fintype.sum_prod_type,localEntry,mul_one] using z f
  have zero : c none=0 := by
    simpa [localEntry,flag,fun j : Fin b=>Ne.symm (Fin.succ_ne_zero j)] using expansion (fun _=>0)
  have other (u : Name a) (v : Fin b) (hu : u≠0) : c (some (u,v))=0 := by
    have h := expansion (spike u v)
    have val (i : Name a) (j : Fin b) : localEntry (some (i,j)) (spike u v)=
        (if i=u then if j=v then (1:K) else 0 else 0) := by
      by_cases hi : i=u <;> by_cases hj : j=v <;> simp [localEntry,flag,spike,hi,hj,Ne.symm hu,fun j : Fin b=>Ne.symm (Fin.succ_ne_zero j)] <;> tauto
    simpa [val,mul_ite,zero] using h
  intro p
  cases p with
  | none => exact zero
  | some p =>
    obtain ⟨u,v⟩ := p
    by_cases h : u=0
    · subst u
      have r := expansion (spike 0 v)
      rw [Fin.sum_univ_succ] at r
      simpa [other,localEntry,flag,spike,mul_ite,zero,eq_comm] using r
    · exact other u v h

end PEqualNP.Outside.L_lib_3122.Alternating
namespace PEqualNP.Outside.L_lib_3122.Alternating
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Path (d : Nat→Nat) (k : Nat) := (i : Fin k)→Name (d i.val)
abbrev Maps (d : Nat→Nat) := (i : Nat)→Name (d i)→Name (d (i+1))

def splitLast (d : Nat→Nat) (k : Nat) : Path d (k+1) ≃ Path d k × Name (d k) where
  toFun q := (Fin.init q,q (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv := fun q=>Fin.snoc_init_self q
  right_inv := by rintro ⟨q,v⟩;simp

theorem sum_last {d k} (h : Path d (k+1)→K) :
    ∑ q, h q = ∑ p : Path d k, ∑ v : Name (d k), h (Fin.snoc p v) := by
  rw [←Fintype.sum_prod_type']
  exact ((splitLast d k).symm.sum_comp h).symm

def simulate {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) : (k : Nat)→Name (d k)
  | 0 => z
  | k+1 => f k (simulate f z k)

def first (k : Nat) : Fin (k+1) := ⟨0,Nat.zero_lt_succ _⟩

def weight {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat) (p : Path d (k+1)) : K :=
  mass (p (first k)) z * ∏ i : Fin k, transition (p i.castSucc) (p i.succ) (f i.val)

theorem weight_snoc {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat)
    (p : Path d (k+1)) (v : Name (d (k+1))) :
    weight f z (k+1) (Fin.snoc p v) =
      weight f z k p * transition (p (Fin.last k)) v (f k) (K:=K) := by
  unfold weight
  rw [Fin.prod_univ_castSucc]
  have at0 : Fin.snoc (α:=fun i : Fin (k+2)=>Name (d i.val)) p v (first (k+1))=p (first k) :=
    Fin.snoc_castSucc (α:=fun i : Fin (k+2)=>Name (d i.val)) v p (first k)
  simp only [at0,Fin.snoc_castSucc,←Fin.castSucc_succ,Fin.succ_last,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
  exact (mul_assoc ..).symm

theorem contraction {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat) (h : Name (d k)→K) :
    ∑ p : Path d (k+1), weight f z k p * h (p (Fin.last k)) =
      ∑ u, mass u (simulate f z k) * h u := by
  classical
  induction k with
  | zero =>
    rw [sum_last]
    simp only [weight,Finset.univ_eq_empty,Finset.prod_empty,mul_one,simulate,Finset.univ_unique,Finset.sum_singleton]
    apply Finset.sum_congr rfl
    intro x _
    change mass (Fin.snoc (α:=fun i : Fin 1=>Name (d i.val)) default x (Fin.last 0)) z *
      h (Fin.snoc (α:=fun i : Fin 1=>Name (d i.val)) default x (Fin.last 0))=_
    simp only [Fin.snoc_last]
  | succ k ih =>
    rw [sum_last]
    simp only [weight_snoc,Fin.snoc_last,mul_assoc]
    simp_rw [←Finset.mul_sum]
    rw [ih (fun u=>∑ v,transition u v (f k) * h v)]
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,transition_sum]
    rfl

theorem matrix_path {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat) (read : Name (d k)→Bool) :
    readValue (read (simulate f z k)) =
       ∑ p : Path d (k+1), weight f z k p * finalEntry (p (Fin.last k)) read (K:=K) := by
  rw [contraction f z k (fun u=>finalEntry u read),final_sum]

def Up {d : Nat→Nat} {k : Nat} (p : Path d k) :=
  ∀ i j : Fin k, i≤j → p j=0 → p i=0

theorem adj_up {d : Nat→Nat} {k : Nat} (p : Path d (k+1)) :
    Up p ↔ ∀ i : Fin k, validPair (p i.castSucc) (p i.succ) := by
  constructor
  · intro h i
    exact h _ _ (show i.val ≤ i.val+1 from Nat.le_succ _)
  · intro adj i j ij
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    change a≤b at ij
    induction b,ij using Nat.le_induction with
    | base => exact id
    | succ b le ih =>
      intro zero
      apply ih (by omega)
      exact adj ⟨b,by omega⟩ zero

theorem weight_zero {d : Nat→Nat} (f : Maps d) (z : Name (d 0)) (k : Nat)
    (p : Path d (k+1)) (bad : ¬Up p) : weight f z k p=(0:K) := by
  classical
  have h : ¬∀ i : Fin k,validPair (p i.castSucc) (p i.succ) := fun q=>bad ((adj_up p).mpr q)
  obtain ⟨i,j⟩ := not_forall.mp h
  have b : p i.succ=0 ∧ p i.castSucc≠0 := by simpa [validPair,not_imp] using j
  unfold weight
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (show transition (p i.castSucc) (p i.succ) (f i.val)=(0:K) by
    simp [transition,b])]
  simp

end PEqualNP.Outside.L_lib_3122.Alternating
namespace PEqualNP.Outside.L_lib_3122.Alternating
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Alice (d : Nat→Nat) (s : Nat) := (i : Fin (s+1))→Name (d (2*i.val))→Name (d (2*i.val+1))
abbrev Gaps (d : Nat→Nat) (s : Nat) := (i : Fin s)→Name (d (2*i.val+1))→Name (d (2*(i.val+1)))
abbrev Bob (d : Nat→Nat) (s : Nat) := Name (d 0) × Gaps d s × (Name (d (2*s+1))→Bool)

private theorem heq_apply {A : Type} {B : A→Type} (f : ∀ i,B i) {i j : A} (e : i=j) : HEq (f i) (f j) := by
  cases e
  rfl

def alternatingMaps {d s} (x : Alice d s) (g : Gaps d s) (j : Nat) : Name (d j)→Name (d (j+1)) :=
  if h : j % 2=0 ∧ j/2<s+1 then
    cast (congrArg (fun k=>Name (d k)→Name (d (k+1))) (show 2*(j/2)=j by omega)) (x ⟨j/2,h.2⟩)
  else if t : j % 2=1 ∧ j/2<s then
    cast (congrArg (fun k=>Name (d k)→Name (d (k+1))) (show 2*(j/2)+1=j by omega)) (g ⟨j/2,t.2⟩)
  else fun _=>0

theorem even_map {d s} (x : Alice d s) (g : Gaps d s) (i : Fin (s+1)) :
    alternatingMaps x g (2*i.val)=x i := by
  have div : 2*i.val/2=i.val := by omega
  have rem : 2*i.val % 2=0 := by omega
  simp [alternatingMaps,rem,div,i.isLt]
  exact eq_of_heq ((cast_heq _ _).trans (heq_apply x (Fin.ext div)))

theorem odd_map {d s} (x : Alice d s) (g : Gaps d s) (i : Fin s) :
    alternatingMaps x g (2*i.val+1)=g i := by
  have div : (2*i.val+1)/2=i.val := by omega
  have rem : (2*i.val+1) % 2=1 := by omega
  simp [alternatingMaps,rem,div,i.isLt]
  exact eq_of_heq ((cast_heq _ _).trans (heq_apply g (Fin.ext div)))

def readStep {d s} (x : Alice d s) (g : Gaps d s) (a : Nat) (i : Fin s) : Nat :=
  (g i (x i.castSucc (Fin.ofNat _ a))).val

theorem fold_state {d s} (x : Alice d s) (g : Gaps d s) (z : Name (d 0)) (k : Nat) (hk : k≤s) :
    (List.finRange k).foldl (fun a (i : Fin k)=>readStep x g a ⟨i.val,by omega⟩) z.val =
      (simulate (alternatingMaps x g) z (2*k)).val := by
  induction k with
  | zero => simp [simulate]
  | succ k ih =>
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map]
    let j : Fin s := ⟨k,by omega⟩
    change readStep x g ((List.finRange k).foldl (fun a i=>readStep x g a ⟨i.val,by omega⟩) z.val) j=_
    rw [ih (by omega)]
    change (g j (x j.castSucc (Fin.ofNat _ _))).val=
      (alternatingMaps x g (2*k+1) (alternatingMaps x g (2*k) (simulate (alternatingMaps x g) z (2*k)))).val
    rw [show alternatingMaps x g (2*k+1)=g j from odd_map x g j,
      show alternatingMaps x g (2*k)=x j.castSucc from even_map x g j.castSucc]
    have back (v : Name (d (2*k))) : Fin.ofNat _ v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    change (g j (x j.castSucc (Fin.ofNat (d (2*k)+1) (simulate (alternatingMaps x g) z (2*k)).val))).val=_
    rw [back]

theorem terminal_eq {d s} (x : Alice d s) (y : Bob d s) :
    simulate (alternatingMaps x y.2.1) y.1 (2*s+1)=
      x (Fin.last s) (Fin.ofNat _ ((List.finRange s).foldl (readStep x y.2.1) y.1.val)) := by
  change alternatingMaps _ _ (2*s) _=_
  rw [show alternatingMaps x y.2.1 (2*s)=x (Fin.last s) from even_map x y.2.1 (Fin.last s)]
  congr 1
  apply Fin.ext
  have eq : (List.finRange s).foldl (readStep x y.2.1) y.1.val=(simulate (alternatingMaps x y.2.1) y.1 (2*s)).val :=
    fold_state x y.2.1 y.1 s le_rfl
  rw [eq]
  exact (Nat.mod_eq_of_lt (Fin.isLt _)).symm

def evenPos {s : Nat} (i : Fin (s+1)) : Fin (2*s+2) := ⟨2*i.val,by have := i.isLt;omega⟩
def oddPos {s : Nat} (i : Fin (s+1)) : Fin (2*s+2) := ⟨2*i.val+1,by have := i.isLt;omega⟩
def evenGate {s : Nat} (i : Fin (s+1)) : Fin (2*s+1) := ⟨2*i.val,by have := i.isLt;omega⟩
def oddGate {s : Nat} (i : Fin s) : Fin (2*s+1) := ⟨2*i.val+1,by have := i.isLt;omega⟩

theorem positions {s} (j : Fin (2*s+2)) : ∃ i : Fin (s+1), j=evenPos i ∨ j=oddPos i := by
  refine ⟨⟨j.val/2,by have := j.isLt;omega⟩,?_⟩
  by_cases h : j.val % 2=0
  · exact Or.inl (Fin.ext (by dsimp [evenPos];omega))
  · exact Or.inr (Fin.ext (by dsimp [oddPos];omega))

private def gateEquiv (s : Nat) : Fin (s+1) ⊕ Fin s ≃ Fin (2*s+1) where
  toFun := Sum.elim evenGate oddGate
  invFun j := if h : j.val % 2=0 then .inl ⟨j.val/2,by have := j.isLt;omega⟩
    else .inr ⟨j.val/2,by have := j.isLt;omega⟩
  left_inv := by
    rintro (i|i)
    · simp [evenGate,show 2*i.val % 2=0 by omega,show 2*i.val/2=i.val by omega]
    · simp [oddGate,show (2*i.val+1) % 2=1 by omega,show (2*i.val+1)/2=i.val by omega]
  right_inv := by
    intro j
    dsimp only
    split <;> apply Fin.ext <;> dsimp [evenGate,oddGate] <;> omega

theorem gate_product {s : Nat} (h : Fin (2*s+1)→K) :
    ∏ j,h j = (∏ i : Fin (s+1),h (evenGate i)) * ∏ i : Fin s,h (oddGate i) := by
  rw [←(gateEquiv s).prod_comp h,Fintype.prod_sum_type]
  rfl

end PEqualNP.Outside.L_lib_3122.Alternating
namespace PEqualNP.Outside.L_lib_3122.Alternating
open scoped BigOperators
variable {K : Type} [Field K]

abbrev Admissible (d : Nat→Nat) (s : Nat) := {p : Path d (2*s+2) // Up p}
abbrev XLabels (d : Nat→Nat) (s : Nat) := (i : Fin (s+1))→Label (d (2*i.val)) (d (2*i.val+1))
abbrev GLabels (d : Nat→Nat) (s : Nat) := (i : Fin s)→Label (d (2*i.val+1)) (d (2*(i.val+1)))
abbrev YLabels (d : Nat→Nat) (s : Nat) := Name (d 0) × GLabels d s × Name (d (2*s+1))

def leftCodes {d s} (p : Admissible d s) : XLabels d s :=
  fun i=>labelOf (p.val (evenPos i)) (p.val (oddPos i))

def middleCodes {d s} (p : Admissible d s) : GLabels d s :=
  fun i=>labelOf (p.val (oddPos i.castSucc)) (p.val (evenPos i.succ))

def rightCodes {d s} (p : Admissible d s) : YLabels d s :=
  (p.val 0,middleCodes p,p.val (Fin.last (2*s+1)))

theorem label_inj {a b} {u u' : Name a} {v v' : Name b} (h : validPair u v) (h' : validPair u' v')
    (eq : labelOf u v=labelOf u' v') : u=u' ∧ v=v' := by
  cases v using Fin.cases with
  | zero =>
    cases v' using Fin.cases with
    | zero => exact ⟨(h rfl).trans (h' rfl).symm,rfl⟩
    | succ j => simp [labelOf] at eq
  | succ i =>
    cases v' using Fin.cases with
    | zero => simp [labelOf] at eq
    | succ j => simpa [labelOf] using eq

theorem left_inj (d s) : Function.Injective (leftCodes (d:=d) (s:=s)) := by
  intro p q h
  apply Subtype.ext
  funext j
  have pair (i : Fin (s+1)) := label_inj
    (p.property (evenPos i) (oddPos i) (show 2*i.val≤2*i.val+1 by omega))
    (q.property (evenPos i) (oddPos i) (show 2*i.val≤2*i.val+1 by omega)) (congrFun h i)
  obtain ⟨i,rfl|rfl⟩ := positions j
  · exact (pair i).1
  · exact (pair i).2

theorem right_inj (d s) : Function.Injective (rightCodes (d:=d) (s:=s)) := by
  intro p q h
  have start := congrArg Prod.fst h
  have mid := congrArg (fun w : YLabels d s=>w.2.1) h
  have finish := congrArg (fun w : YLabels d s=>w.2.2) h
  have pair (i : Fin s) := label_inj
    (p.property (oddPos i.castSucc) (evenPos i.succ) (show 2*i.val+1≤2*(i.val+1) by omega))
    (q.property (oddPos i.castSucc) (evenPos i.succ) (show 2*i.val+1≤2*(i.val+1) by omega)) (congrFun mid i)
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl|rfl⟩ := positions j
  · cases i using Fin.cases with
    | zero => exact start
    | succ i => exact (pair i).2
  · exact Fin.lastCases finish (fun k=>(pair k).1) i

theorem pair_products {I J X Y : Type} [Fintype I] [Fintype J]
    (f : I→X→K) (g : J→Y→K) (hf : LinearIndependent K f) (hg : LinearIndependent K g) :
    LinearIndependent K (fun (t : I×J) (u : X×Y)=>f t.1 u.1*g t.2 u.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c zero
  have part (y : Y) (i : I) : ∑ j,c (i,j)*g j y=0 := by
    apply Fintype.linearIndependent_iff.mp hf (fun i=>∑ j,c (i,j)*g j y) _ i
    funext x
    have atXY := congrFun zero (x,y)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Fintype.sum_prod_type] at atXY ⊢
    simp_rw [Finset.sum_mul]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using atXY
  intro t
  apply Fintype.linearIndependent_iff.mp hg (fun j=>c (t.1,j)) _ t.2
  funext y
  simpa [Finset.sum_apply] using part y t.1

def rowFn {d s} (p : Admissible d s) (x : Alice d s) : K :=
  ∏ i,localEntry (leftCodes p i) (x i)
def colFn {d s} (p : Admissible d s) (y : Bob d s) : K :=
  mass (rightCodes p).1 y.1 *
    ((∏ i,localEntry (middleCodes p i) (y.2.1 i)) * finalEntry (rightCodes p).2.2 y.2.2)

theorem row_independent (d s) : LinearIndependent K (rowFn (K:=K) (d:=d) (s:=s)) := by
  have all := independent_pi_products
    (fun i : Fin (s+1)=>Label (d (2*i.val)) (d (2*i.val+1)))
    (fun i : Fin (s+1)=>Name (d (2*i.val))→Name (d (2*i.val+1)))
    (fun _=>localEntry (K:=K)) (fun _=>entry_independent _ _)
  exact all.comp leftCodes (left_inj d s)

theorem col_independent (d s) : LinearIndependent K (colFn (K:=K) (d:=d) (s:=s)) := by
  have gap := independent_pi_products
    (fun i : Fin s=>Label (d (2*i.val+1)) (d (2*(i.val+1))))
    (fun i : Fin s=>Name (d (2*i.val+1))→Name (d (2*(i.val+1))))
    (fun _=>localEntry (K:=K)) (fun _=>entry_independent _ _)
  have all := pair_products _ _ (mass_independent (K:=K) (d 0))
    (pair_products _ _ gap (final_independent (K:=K) (d (2*s+1))))
  exact all.comp rightCodes (right_inj d s)
end PEqualNP.Outside.L_lib_3122.Alternating
namespace PEqualNP.Outside.L_lib_3122.Alternating
open scoped BigOperators
variable {K : Type} [Field K]

theorem factor_weight {d s} (p : Admissible d s) (x : Alice d s) (y : Bob d s) :
    weight (alternatingMaps x y.2.1) y.1 (2*s+1) p.val * finalEntry (p.val (Fin.last (2*s+1))) y.2.2 =
      rowFn p x * colFn p y (K:=K) := by
  let gate (j : Fin (2*s+1)) : K := transition (p.val j.castSucc) (p.val j.succ) (alternatingMaps x y.2.1 j.val)
  have ev (i : Fin (s+1)) : gate (evenGate i)=localEntry (leftCodes p i) (x i) := by
    change transition (p.val (evenPos i)) (p.val (oddPos i)) (alternatingMaps x y.2.1 (2*i.val))=_
    rw [even_map]
    have ok := p.property (evenPos i) (oddPos i) (show 2*i.val≤2*i.val+1 by omega)
    exact if_neg (fun h=>h.2 (ok h.1))
  have od (i : Fin s) : gate (oddGate i)=localEntry (middleCodes p i) (y.2.1 i) := by
    change transition (p.val (oddPos i.castSucc)) (p.val (evenPos i.succ)) (alternatingMaps x y.2.1 (2*i.val+1))=_
    rw [odd_map]
    have ok := p.property (oddPos i.castSucc) (evenPos i.succ) (show 2*i.val+1≤2*(i.val+1) by omega)
    exact if_neg (fun h=>h.2 (ok h.1))
  have split := gate_product gate
  simp_rw [ev,od] at split
  change mass (p.val 0) y.1*(∏ j,gate j)*finalEntry (p.val (Fin.last (2*s+1))) y.2.2=_
  rw [split]
  dsimp only [rowFn,colFn,rightCodes]
  have commute (a b c e : K) : a*(b*c)*e=b*(a*(c*e)) := by ring
  exact commute .. 

private theorem restrict_paths {d : Nat→Nat} {k : Nat} (f : Path d k→K) [Fintype {p : Path d k // Up p}]
    (z : ∀ p,¬Up p → f p=0) :
    ∑ p,f p=∑ p : {p : Path d k // Up p}, f p.val := by
  classical
  let S := Finset.univ.filter (fun p : Path d k=>Up p)
  calc
    ∑ p,f p=∑ p ∈ S,f p := (Finset.sum_subset (Finset.subset_univ S) (by
      intro p _ h;exact z p (fun good=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩)))).symm
    _ = _ := Finset.sum_subtype S (by simp [S]) f

def posted {d s} (x : Alice d s) (y : Bob d s) : K :=
  readValue (y.2.2 (x (Fin.last s) (Fin.ofNat _ ((List.finRange s).foldl (readStep x y.2.1) y.1.val))))

theorem factor_posted {d s} [Fintype (Admissible d s)] (x : Alice d s) (y : Bob d s) :
    posted x y = ∑ p : Admissible d s,rowFn p x*colFn p y (K:=K) := by
  unfold posted
  rw [←terminal_eq x y,matrix_path (alternatingMaps x y.2.1) y.1 (2*s+1) y.2.2]
  let val (p : Path d (2*s+2)) : K := weight (alternatingMaps x y.2.1) y.1 (2*s+1) p * finalEntry (p (Fin.last _)) y.2.2
  change (∑ p,val p)=_
  rw [restrict_paths val (by intro p bad;simp [val,weight_zero _ _ _ p bad])]
  exact Finset.sum_congr rfl (fun p _=>factor_weight p x y)

end PEqualNP.Outside.L_lib_3122.Alternating
namespace PEqualNP.Outside.L_lib_3122.Alternating
open Finset
private theorem snoc_zero_ok {d k} (p : Path d k) :
    Up (Fin.snoc p (0 : Name (d k))) ↔ p = fun _ => 0 := by
  constructor
  · intro h
    funext i
    have f := h i.castSucc (Fin.last _) (Fin.le_last _) (Fin.snoc_last ..)
    simpa using f
  · rintro rfl i j _ _
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simp
    · simp

private theorem snoc_pos_ok {d k} (p : Path d k) (v : Fin (d k)) :
    Up (Fin.snoc p v.succ) ↔ Up p := by
  constructor
  · intro h i j hle hz
    have q := h i.castSucc j.castSucc (by exact hle) (by simpa using hz)
    simpa using q
  · intro h i j
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simpa using h i j

private noncomputable def admissible (d : Nat → Nat) (k : Nat) := Nat.card {p : Path d k // Up p}
private theorem count_sum (d : Nat→Nat) (k : Nat) :
    admissible d k = ∑ p : Path d k, @ite Nat (Up p) (Classical.propDecidable _) 1 0 := by
  classical
  unfold admissible
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.sum_boole]
private theorem count_step (d : Nat→Nat) (k : Nat) :
    admissible d (k+1)=1+admissible d k*d k := by
  classical
  rw [count_sum]
  let h (p : Path d (k+1)) : Nat := if Up p then 1 else 0
  change (∑ p : Path d (k+1),h p)=_
  rw [←(splitLast d k).symm.sum_comp h,Fintype.sum_prod_type]
  change (∑ p : Path d k,∑ v : Name (d k), if Up (Fin.snoc p v) then 1 else 0)=_
  simp_rw [Fin.sum_univ_succ,snoc_zero_ok,snoc_pos_ok]
  rw [Finset.sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [←Finset.mul_sum,←count_sum]
  simp [Nat.mul_comm]
theorem path_count (d : Nat→Nat) (k : Nat) :
    Nat.card {p : Path d k // Up p} = ∑ t ∈ Finset.range (k+1), ∏ j ∈ Finset.Ico t k, d j := by
  classical
  change admissible d k=_
  induction k with
  | zero =>
    rw [count_sum]
    have h (p : Path d 0) : Up p := by intro i; exact i.elim0
    simp only [h,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
    simp [Path,Name]
  | succ k ih =>
    rw [count_step,ih,Finset.sum_mul,sum_range_succ (n:=k+1)]
    have hp (t : Nat) (ht : t∈range (k+1)) : (∏ j∈Ico t (k+1),d j)=(∏ j∈Ico t k,d j)*d k :=
      Finset.prod_Ico_succ_top (by simpa using ht) _
    rw [sum_congr rfl hp]
    simp [Nat.add_comm]
end PEqualNP.Outside.L_lib_3122.Alternating
namespace PEqualNP.Outside.L_lib_3122
open Alternating in
theorem Alternating :
∀ (K : Type) [Field K] (s : Nat) (d : Nat → Nat),
  let width := fun j => d j + 1
  let X := (i : Fin (s+1)) → Fin (width (2*i.val)) → Fin (width (2*i.val+1))
  let G := (i : Fin s) → Fin (width (2*i.val+1)) → Fin (width (2*(i.val+1)))
  let Y := Fin (width 0) × G × (Fin (width (2*s+1)) → Bool)
  let M : Matrix X Y K := fun x y =>
    let state := (List.finRange s).foldl (fun (a : Nat) i =>
      (y.2.1 i (x i.castSucc (Fin.ofNat _ a))).val) y.1.val
    if y.2.2 (x (Fin.last s) (Fin.ofNat _ state)) then 1 else 0
  Matrix.rank M =
    ∑ t ∈ Finset.range (2*(s+1)+1), ∏ j ∈ Finset.Ico t (2*(s+1)), d j := by
  intro K inst s d
  classical
  dsimp only
  change Matrix.rank (posted (K:=K) (d:=d) (s:=s))=_
  letI : Fintype (Admissible d s) := Fintype.ofFinite _
  have mat : (posted (K:=K) (d:=d) (s:=s))=(fun x y=>∑ p : Admissible d s,rowFn p x*colFn p y) :=
    funext (fun x=>funext (fun y=>factor_posted x y))
  rw [mat,rank_sum_products _ _ (row_independent d s) (col_independent d s),←Nat.card_eq_fintype_card]
  exact path_count d (2*(s+1))

end PEqualNP.Outside.L_lib_3122

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_3122.Winding

def bottom (n i : Nat) := 1+i*(3*n+1)

def live (n holes x y : Nat) : Prop :=
  ∀ i < holes, ¬ (x=2 ∧ bottom n i < y ∧ y < bottom n i+3*n)

def step (a b : Fin 3) : Int := if (a.val+1) % 3 = b.val then 1 else -1

def colVal (z : ℤ) : Fin 3 :=
  ⟨(z % 3).toNat,by omega⟩

theorem stepCol (z d : ℤ) (hd : d=1 ∨ d= -1) :
    step (colVal z) (colVal (z+d)) = d ∧ colVal z ≠ colVal (z+d) := by
  have val (t : ℤ) : ((colVal t).val : ℤ) = t % 3 := by
    change (↑(t % 3).toNat : ℤ) = t % 3
    omega
  unfold step
  split <;> rename_i hh
  · have eq : (((colVal z).val:ℤ)+1) % 3 = ((colVal (z+d)).val:ℤ) := by exact_mod_cast hh
    simp only [val] at eq
    refine ⟨by omega,?_⟩
    intro e
    have eq' := congrArg (fun c : Fin 3 => (c.val:ℤ)) e
    simp only [val] at eq'
    omega
  · have ne : ¬ (((colVal z).val:ℤ)+1) % 3 = ((colVal (z+d)).val:ℤ) := by exact_mod_cast hh
    simp only [val] at ne
    refine ⟨by omega,?_⟩
    intro e
    have eq' := congrArg (fun c : Fin 3 => (c.val:ℤ)) e
    simp only [val] at eq'
    omega

theorem stepMod {a b : Fin 3} (ne : a ≠ b) :
    step a b ≡ (b.val:ℤ)-(a.val:ℤ) [ZMOD 3] := by
  have na : a.val ≠ b.val := fun h => ne (Fin.ext h)
  unfold step Int.ModEq
  split <;> omega

theorem stepAnti {a b : Fin 3} (ne : a ≠ b) : step a b = -step b a := by
  have na : a.val ≠ b.val := fun h => ne (Fin.ext h)
  unfold step
  split <;> split <;> omega

abbrev Coloring := Nat → Nat → Fin 3

def RiseWith (steps : Fin 3 → Fin 3 → ℤ) (n : Nat) (c : Coloring) (y : Nat) : ℤ :=
  (∑ x ∈ Finset.range 2, (steps (c (1+x) y) (c (2+x) y) -
        steps (c (1+x) (y+3*n)) (c (2+x) (y+3*n)))) +
    (∑ j ∈ Finset.range (3*n),
      (steps (c 3 (y+j)) (c 3 (y+j+1)) - steps (c 1 (y+j)) (c 1 (y+j+1))))

def rise := RiseWith step

def GoodWith (steps : Fin 3 → Fin 3 → ℤ) (bot top : Nat → Fin 3)
    (n holes : Nat) (names : Nat → Nat) (c : Coloring) (t : Nat) : Prop :=
  let Y := bottom n holes
  (∀ x ≤ 4, ∀ y ≤ Y,
    (¬live n holes x y → c x y=0) ∧
    (live n holes x y → (x<4 → live n holes (x+1) y → c x y ≠ c (x+1) y) ∧
      (y<Y → live n holes x (y+1) → c x y ≠ c x (y+1)))) ∧
  (∀ x ≤ 4, x ≠ 2 →
    c x 0=top x ∧ c x Y=bot x ∧ ∀ i < holes,
      c x (bottom n i)=bot x ∧ c x (bottom n i+3*n)=top x) ∧
  ∀ i < holes,
    RiseWith steps n c (bottom n i) ≡ 6*((n:ℤ)-(names i:ℤ)+(t:ℤ)) [ZMOD 6*((2*n:Nat):ℤ)]

def Good := GoodWith step (fun x => if x=0 ∨ x=4 then 1 else 0) (fun x => if x=0 ∨ x=4 then 0 else 1)

def Fits (n holes : Nat) (names : Nat → Nat) : Prop :=
  ∃ (f : Fin 5 → Fin (bottom n holes+1) → Fin 3) (t : Fin (2*n)),
    Good n holes names (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (bottom n holes+1) y)) t.val

theorem bottomSucc (n i : Nat) : bottom n (i+1) = bottom n i+3*n+1 := by unfold bottom; ring

theorem bottomMono (n : Nat) : StrictMono (bottom n) := by
  intro i j h
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by omega)) _

theorem bandY {n i holes : Nat} (hi : i<holes) : bottom n i+3*n < bottom n holes := by
  have h := (bottomMono n).monotone (show i+1≤holes by omega)
  rw [bottomSucc] at h
  omega

theorem liveSide {n holes x y : Nat} (hx : x≠2) : live n holes x y := by
  intro i hi h
  exact hx h.1

theorem liveBorders (n holes i : Nat) (_hi : i≤holes) (s : Nat) (hs : s=0 ∨ s=3*n) :
    live n holes 2 (bottom n i+s) := by
  intro j hj h
  rcases lt_trichotomy j i with lt | eq | gt
  · have h' := (bottomMono n).monotone (show j+1 ≤ i by omega)
    rw [bottomSucc] at h'
    omega
  · subst j
    omega
  · have h' := (bottomMono n).monotone (show i+1 ≤ j by omega)
    rw [bottomSucc] at h'
    omega

theorem riseSides {n holes : Nat} {names : Nat → Nat} {c : Coloring} {t : Nat}
    (ok : Good n holes names c t) {i : Nat} (hi : i<holes) :
    rise n c (bottom n i) =
      (∑ j ∈ Finset.range (3*n), step (c 3 (bottom n i+j)) (c 3 (bottom n i+j+1))) -
      (∑ j ∈ Finset.range (3*n), step (c 1 (bottom n i+j)) (c 1 (bottom n i+j+1))) := by
  let y := bottom n i
  have hY := bandY (n := n) hi
  have left := (ok.2.1 1 (by decide) (by decide)).2.2 i hi
  have right := (ok.2.1 3 (by decide) (by decide)).2.2 i hi
  norm_num at left right
  have p₁ := (ok.1 1 (by decide) y (by dsimp [y]; omega)).2
    (liveSide (by decide))
  have p₂ := (ok.1 1 (by decide) (y+3*n) (by dsimp [y]; omega)).2
    (liveSide (by decide))
  have pn₁ := p₁.1 (by decide) (liveBorders n holes i (by omega) 0 (Or.inl rfl))
  have pn₂ := p₂.1 (by decide) (liveBorders n holes i (by omega) (3*n) (Or.inr rfl))
  have eq₁ : c 3 y = c 1 y := right.1.trans left.1.symm
  have eq₂ : c 3 (y+3*n) = c 1 (y+3*n) := right.2.trans left.2.symm
  unfold rise RiseWith
  change (∑ x ∈ Finset.range 2, _) + _ = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change (step (c 1 y) (c 2 y) - step (c 1 (y+3*n)) (c 2 (y+3*n))) +
    (step (c 2 y) (c 3 y) - step (c 2 (y+3*n)) (c 3 (y+3*n))) + _ = _
  rw [eq₁,eq₂,stepAnti (show c 2 y ≠ c 1 y from Ne.symm pn₁),
    stepAnti (show c 2 (y+3*n) ≠ c 1 (y+3*n) from Ne.symm pn₂),Finset.sum_sub_distrib]
  ring

def SumPath (f : Nat → Fin 3) (h : Nat) : ℤ :=
  ∑ j ∈ Finset.range h, step (f j) (f (j+1))

theorem pathMod (f : Nat → Fin 3) (h : Nat) (ok : ∀ i<h, f i≠f (i+1)) :
    SumPath f h ≡ ((f h).val:ℤ)-((f 0).val:ℤ) [ZMOD 3] := by
  induction h with
  | zero => simp [SumPath]
  | succ h ih =>
    have e := (ih (fun i hi => ok i (by omega))).add (stepMod (ok h (by omega)))
    unfold SumPath at *
    rw [Finset.sum_range_succ]
    convert e using 1; ring

theorem pathCount (f : Nat → Fin 3) (h : Nat) :
    ∃ b : Nat, b≤h ∧ SumPath f h = (h:ℤ)-2*(b:ℤ) := by
  induction h with
  | zero => exact ⟨0,le_rfl,by simp [SumPath]⟩
  | succ h ih =>
    obtain ⟨b,hb,e⟩ := ih
    have x : step (f h) (f (h+1)) = 1 ∨ step (f h) (f (h+1)) = -1 := by
      unfold step
      split <;> simp
    unfold SumPath at *
    rw [Finset.sum_range_succ,e]
    rcases x with hs | hs
    · exact ⟨b,by omega,by omega⟩
    · exact ⟨b+1,by omega,by omega⟩

theorem stablePath (n : Nat) (f : Nat → Fin 3)
    (h₀ : f 0=0) (h₁ : f (3*n)=1) (ok : ∀ i<3*n, f i≠f (i+1)) :
    ∃ b<n, SumPath f (3*n) = 3*(n:ℤ)-2-6*(b:ℤ) := by
  obtain ⟨u,hu,eq⟩ := pathCount f (3*n)
  have hl := pathMod f (3*n) ok
  rw [eq,h₀,h₁] at hl
  change (((3*n:Nat):ℤ)-2*(u:ℤ)) % 3 = 1 at hl
  exact ⟨u/3, by omega, by omega⟩

theorem riseBound {n holes : Nat} {names : Nat → Nat} {c : Coloring} {t : Nat}
    (ok : Good n holes names c t) {i : Nat} (hi : i<holes) :
    ∃ a b : Nat, a<n ∧ b<n ∧ rise n c (bottom n i) = 6*((a:ℤ)-(b:ℤ)) := by
  let y := bottom n i
  have hY := bandY (n := n) hi
  have left := (ok.2.1 1 (by decide) (by decide)).2.2 i hi
  have right := (ok.2.1 3 (by decide) (by decide)).2.2 i hi
  norm_num at left right
  have ver (x : Nat) (hx : x≤4) (ne : x≠2) (j : Nat) (hj : j<3*n) :
      c x (y+j) ≠ c x (y+j+1) := by
    exact ((ok.1 x hx (y+j) (by dsimp [y]; omega)).2 (liveSide ne)).2
      (by dsimp [y]; omega) (liveSide ne)
  obtain ⟨a,ha,ae⟩ := stablePath n (fun j => c 1 (y+j)) (by simp [y,left.1]) left.2 (ver 1 (by decide) (by decide))
  obtain ⟨b,hb,be⟩ := stablePath n (fun j => c 3 (y+j)) (by simp [y,right.1]) right.2 (ver 3 (by decide) (by decide))
  refine ⟨a,b,ha,hb,?_⟩
  rw [riseSides ok hi]
  change SumPath (fun j => c 3 (y+j)) (3*n) - SumPath (fun j => c 1 (y+j)) (3*n) = _
  rw [ae,be]
  ring

theorem fitsOmit {n holes : Nat} {names : Nat → Nat} (fit : Fits n holes names) :
    ∃ t : Fin (2*n), ∀ i<holes, names i≠t.val := by
  obtain ⟨f,t,ok⟩ := fit
  refine ⟨t,fun i hi he => ?_⟩
  obtain ⟨a,b,ha,hb,eq⟩ := riseBound ok hi
  have h := ok.2.2 i hi
  change rise n _ (bottom n i) ≡ _ [ZMOD _] at h
  rw [eq,he] at h
  have e := h.dvd
  have pos : 0 < (n:ℤ)-(a:ℤ)+(b:ℤ) := by omega
  have up : (n:ℤ)-(a:ℤ)+(b:ℤ) < 2*(n:ℤ) := by omega
  change 6*((2*n:Nat):ℤ) ∣ 6*((n:ℤ)-(t.val:ℤ)+(t.val:ℤ))-6*((a:ℤ)-(b:ℤ)) at e
  have div : 2*(n:ℤ) ∣ (n:ℤ)-(a:ℤ)+(b:ℤ) := by
    apply (Int.dvd_of_mul_dvd_mul_left (by decide : (6:ℤ)≠0))
    convert e using 1 <;> push_cast <;> ring
  exact (not_le_of_gt up) (Int.le_of_dvd pos div)

def Lift (a j : Nat) : ℤ := (j:ℤ)-2*((min j (3*a+1):Nat):ℤ)

theorem liftStep (a j : Nat) :
    Lift a (j+1) = Lift a j + (if j<3*a+1 then -1 else 1) := by
  unfold Lift
  by_cases h : j<3*a+1
  · rw [ite_eq_left h,min_eq_left (by omega),min_eq_left (by omega)]
    omega
  · rw [ite_eq_right h,min_eq_right (by omega),min_eq_right (by omega)]
    omega

theorem liftFirst (a : Nat) : colVal (Lift a 0) = 0 := by
  apply Fin.ext
  simp [Lift,colVal]

theorem liftLast {n a : Nat} (ha : a<n) : Lift a (3*n) = 3*(n:ℤ)-6*(a:ℤ)-2 := by
  unfold Lift
  rw [min_eq_right (by omega)]
  omega

theorem liftColLast {n a : Nat} (ha : a<n) : colVal (Lift a (3*n)) = 1 := by
  rw [liftLast ha]
  apply Fin.ext
  simp only [colVal]
  change ((3*(n:ℤ)-6*(a:ℤ)-2) % 3).toNat = 1
  omega

theorem blockNat (n i j : Nat) (hj : j<3*n+1) :
    (bottom n i+j-1)/(3*n+1) = i ∧ (bottom n i+j-1) % (3*n+1) = j := by
  have eq : bottom n i+j-1 = j+i*(3*n+1) := by unfold bottom; omega
  rw [eq,Nat.mul_comm i,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,zero_add]
  exact ⟨rfl,rfl⟩

def pairColor (n a j : Nat) (isInner : Bool) : Fin 3 :=
  colVal (Lift a j + if isInner then 0 else if j=3*n then -1 else 1)

theorem pairBottom {n a : Nat} (hn : 0<n) (side : Bool) :
    pairColor n a 0 side = if side then 0 else 1 := by
  cases side <;> (apply Fin.ext; simp [pairColor,Lift,colVal,show n≠0 by omega])

theorem pairTop {n a : Nat} (ha : a<n) (side : Bool) :
    pairColor n a (3*n) side = if side then 1 else 0 := by
  rw [pairColor,liftLast ha]
  cases side <;> apply Fin.ext <;> (simp only [colVal,ite_true,ite_false,Bool.false_eq_true]; omega)

theorem pairHoriz {n a j : Nat} : pairColor n a j false ≠ pairColor n a j true := by
  unfold pairColor
  by_cases h : j=3*n
  · simpa [h] using (stepCol (Lift a j) (-1) (Or.inr rfl)).2.symm
  · simpa [h] using (stepCol (Lift a j) 1 (Or.inl rfl)).2.symm

theorem pairVert {n a j : Nat} (ha : a<n) (hj : j<3*n) (side : Bool) :
    pairColor n a j side ≠ pairColor n a (j+1) side := by
  cases side
  · by_cases ht : j+1=3*n
    · have hp : ¬ j<3*a+1 := by omega
      have e : Lift a (j+1)+(-1) = Lift a j+1+(-1) := by rw [liftStep,ite_eq_right hp]
      rw [pairColor,pairColor]
      simp only [Bool.false_eq_true,ite_false,ite_eq_left ht,ite_eq_right (Nat.ne_of_lt hj),e]
      have h := (stepCol (Lift a j+1) (-1) (Or.inr rfl)).2
      simpa using h
    · by_cases hx : j<3*a+1
      · have e := (liftStep a j).trans (by rw [ite_eq_left hx])
        simp only [pairColor,Bool.false_eq_true,ite_false,ite_eq_right ht,ite_eq_right (Nat.ne_of_lt hj),e]
        convert (stepCol (Lift a j+1) (-1) (Or.inr rfl)).2 using 2; ring
      · have e := (liftStep a j).trans (by rw [ite_eq_right hx])
        simp only [pairColor,Bool.false_eq_true,ite_false,ite_eq_right ht,ite_eq_right (Nat.ne_of_lt hj),e]
        exact (stepCol (Lift a j+1) 1 (Or.inl rfl)).2
  · simp only [pairColor,ite_true,add_zero,liftStep a j]
    apply (stepCol (Lift a j) _ _).2
    split <;> simp

def Block (n : Nat) (a b : Nat → Nat) (x i j : Nat) : Fin 3 :=
  if x=2 then (if j=0 then 1 else 0)
  else pairColor n (if x≤1 then a i else b i) j (!(x==0 || x==4))

def Paint (n : Nat) (a b : Nat → Nat) (x y : Nat) : Fin 3 :=
  if y=0 then (if x=1 ∨ x=3 then 1 else 0)
  else Block n a b x ((y-1)/(3*n+1)) ((y-1) % (3*n+1))

theorem paintAt (n : Nat) (a b : Nat → Nat) (x i j : Nat) (hj : j<3*n+1) :
    Paint n a b x (bottom n i+j) = Block n a b x i j := by
  have ne : bottom n i+j≠0 := by unfold bottom; omega
  obtain ⟨hl,hu⟩ := blockNat n i j hj
  rw [Paint,ite_eq_right ne,hl,hu]

theorem pathLift (a h : Nat) :
    SumPath (fun j => colVal (Lift a j)) h = Lift a h := by
  induction h with
  | zero => simp [SumPath,Lift]
  | succ h ih =>
    unfold SumPath at *
    rw [Finset.sum_range_succ,ih]
    have eq : step (colVal (Lift a h)) (colVal (Lift a (h+1))) =
        (if h<3*a+1 then -1 else 1) := by
      rw [liftStep a h]
      refine (stepCol (Lift a h) _ ?_).1
      split <;> simp
    rw [eq]
    exact (liftStep a h).symm

theorem liveInterior {n holes i j : Nat} (hi : i<holes) (hj : 0<j) (hu : j<3*n) :
    ¬ live n holes 2 (bottom n i+j) := fun h => h i hi ⟨rfl,by omega,by omega⟩

theorem columnValues (n : Nat) (a b : Nat → Nat) (i j : Nat) :
    Block n a b 0 i j = pairColor n (a i) j false ∧
    Block n a b 1 i j = pairColor n (a i) j true ∧
    Block n a b 2 i j = (if j=0 then 1 else 0) ∧
    Block n a b 3 i j = pairColor n (b i) j true ∧
    Block n a b 4 i j = pairColor n (b i) j false := by simp [Block]

theorem rowBottom (n : Nat) (hn : 0<n) (a b : Nat → Nat) (i x : Nat) (hx : x≤4) :
    Block n a b x i 0 = if x=0 ∨ x=2 ∨ x=4 then 1 else 0 := by
  interval_cases x <;> simp [Block,pairBottom hn]

theorem rowTop (n : Nat) (a b : Nat → Nat) (i x : Nat) (hn : 0<n) (hx : x≤4)
    (ha : a i<n) (hb : b i<n) :
    Block n a b x i (3*n) = if x=1 ∨ x=3 then 1 else 0 := by
  interval_cases x <;> simp [Block,pairTop ha,pairTop hb,show n≠0 by omega]

theorem coordinates {n holes y : Nat} (hy : 0<y) (hY : y≤bottom n holes) :
    ∃ i ≤ holes, ∃ j≤3*n, y=bottom n i+j ∧ (i=holes → j=0) := by
  let d := 3*n+1
  let i := (y-1)/d
  let j := (y-1) % d
  have hj : j≤3*n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by dsimp [d]; omega))
  have eq : y=bottom n i+j := by
    have hs := Nat.mod_add_div (y-1) d
    change j+d*i=y-1 at hs
    unfold bottom
    rw [Nat.mul_comm i]
    change y=1+d*i+j
    omega
  have hi : i≤holes := by
    by_contra! h
    have e := bottomMono n h
    omega
  exact ⟨i,hi,j,hj,eq,fun hi => by rw [hi] at eq; omega⟩

theorem paintProper (n holes : Nat) (hn : 0<n) (a b : Nat → Nat)
    (ha : ∀ i<holes, a i<n) (hb : ∀ i<holes, b i<n) :
    ∀ x ≤ 4, ∀ y ≤ bottom n holes,
      (¬live n holes x y → Paint n a b x y=0) ∧
      (live n holes x y → (x<4 → live n holes (x+1) y → Paint n a b x y ≠ Paint n a b (x+1) y) ∧
        (y<bottom n holes → live n holes x (y+1) → Paint n a b x y ≠ Paint n a b x (y+1))) := by
  intro x hx y hy
  by_cases h₀ : y=0
  · subst y
    have all : ∀ x, live n holes x 0 := by
      intro x i hi h
      omega
    refine ⟨fun h => (h (all x)).elim,fun _ => ⟨?_,?_⟩⟩
    · intro hx' _
      interval_cases x <;> simp [Paint]
    · intro _ _
      change (if 0=0 then _ else _) ≠ _
      have e : Paint n a b x 1 = Block n a b x 0 0 :=
        by simpa [bottom] using paintAt n a b x 0 0 (by omega)
      rw [e,rowBottom n hn a b 0 x hx]
      interval_cases x <;> simp
  · obtain ⟨i,hi,j,hj,rfl,hend⟩ := coordinates (by omega) hy
    have h₁ : Paint n a b x (bottom n i+j) = Block n a b x i j :=
      paintAt n a b x i j (by omega)
    have hx₁ : Paint n a b (x+1) (bottom n i+j) = Block n a b (x+1) i j :=
      paintAt n a b (x+1) i j (by omega)
    have this := columnValues n a b i j
    constructor
    · intro hd
      have xeq : x=2 := by by_contra h; exact hd (liveSide h)
      subst x
      have hj' : j≠0 := fun h => hd (liveBorders n holes i hi j (Or.inl h))
      rw [h₁,this.2.2.1,ite_eq_right hj']
    · intro hl
      constructor
      · intro hx' hl'
        rw [h₁,hx₁]
        by_cases hj₀ : j=0
        · subst j
          rw [rowBottom n hn a b i x hx,rowBottom n hn a b i (x+1) (by omega)]
          interval_cases x <;> decide
        by_cases hj₁ : j=3*n
        · have hi' : i<holes := by
            by_contra! h
            have hj' := hend (by omega)
            omega
          subst j
          rw [rowTop n a b i x hn hx (ha i hi') (hb i hi'),
            rowTop n a b i (x+1) hn (by omega) (ha i hi') (hb i hi')]
          interval_cases x <;> decide
        have hi' : i<holes := by by_contra! h; exact hj₀ (hend (by omega))
        have no := liveInterior (n := n) hi' (by omega : 0<j) (by omega : j<3*n)
        interval_cases x
        · exact pairHoriz
        · exact (no hl').elim
        · exact (no hl).elim
        · exact pairHoriz.symm
      · intro below liveNext
        have hi' : i<holes := by
          by_contra! h
          have eq : i=holes := by omega
          have jz := hend eq
          rw [eq,jz,Nat.add_zero] at below
          omega
        by_cases hj₁ : j=3*n
        · have eq : bottom n i+j+1 = bottom n (i+1)+0 := by rw [hj₁,bottomSucc,Nat.add_zero]
          rw [h₁,eq,paintAt n a b x (i+1) 0 (by omega),hj₁,
            rowTop n a b i x hn hx (ha i hi') (hb i hi'),rowBottom n hn a b (i+1) x hx]
          interval_cases x <;> decide
        have h₂ : Paint n a b x (bottom n i+j+1) = Block n a b x i (j+1) := by
          rw [Nat.add_assoc]
          exact paintAt n a b x i (j+1) (by omega)
        rw [h₁,h₂]
        have no : ¬ (x=2) := by
          intro e
          subst x
          by_cases h : j=0
          · have bad := liveInterior (n := n) hi' (j := j+1) (by omega) (by omega)
            exact bad (Nat.add_assoc (bottom n i) j 1 ▸ liveNext)
          · exact liveInterior (n := n) hi' (by omega : 0<j) (by omega : j<3*n) hl
        have aa := ha i hi'
        have bb := hb i hi'
        interval_cases x
        · exact pairVert aa (by omega) false
        · exact pairVert aa (by omega) true
        · exact (no rfl).elim
        · exact pairVert bb (by omega) true
        · exact pairVert bb (by omega) false

theorem residuePick (n : Nat) (hn : 0<n) {v t : Nat} (hv : v<2*n) (ht : t<2*n) (ne : v≠t) :
    ∃ a b : Nat, a<n ∧ b<n ∧
      6*((a:ℤ)-(b:ℤ)) ≡ 6*((n:ℤ)-(v:ℤ)+(t:ℤ)) [ZMOD 6*((2*n:Nat):ℤ)] := by
  let N := 2*(n:ℤ)
  let u := (n:ℤ)-(v:ℤ)+(t:ℤ)
  let d := u % N
  have poss : - (n:ℤ) < u ∧ u < 3*(n:ℤ) := by dsimp [u]; omega
  have hN : 0<N := by dsimp [N]; omega
  have hd : 0≤d ∧ d<N :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hN⟩
  have he : u ≡ d [ZMOD N] := by simp only [Int.ModEq,d,Int.emod_emod]
  have mid : d ≠ (n:ℤ) := by
    intro eq
    rw [eq] at he
    have h := he.dvd
    have hlt : |(n:ℤ)-u| < N := by dsimp [u,N]; rw [abs_lt]; omega
    have hz : (n:ℤ)-u=0 := Int.eq_zero_of_abs_lt_dvd h hlt
    dsimp [u] at hz
    omega
  by_cases h : d < (n:ℤ)
  · refine ⟨d.toNat,0,by omega,hn,?_⟩
    have eq : (d.toNat:ℤ)-(0:Nat) = d := by omega
    rw [eq]
    simpa [N,u,Nat.cast_mul] using he.symm.mul_left' (c := 6)
  · refine ⟨0,(N-d).toNat,hn,by dsimp [N] at *; omega,?_⟩
    have eq : ((0:Nat):ℤ)-((N-d).toNat:ℤ) = d-N := by omega
    rw [eq]
    have hm : d-N ≡ d [ZMOD N] := by
      unfold Int.ModEq
      rw [Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod]
    simpa [N,u,Nat.cast_mul] using (hm.trans he.symm).mul_left' (c := 6)

theorem paintAnchors (n holes : Nat) (hn : 0<n) (a b : Nat → Nat)
    (ha : ∀ i<holes, a i<n) (hb : ∀ i<holes, b i<n) :
    ∀ x ≤ 4, x ≠ 2 →
      let bot : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let top : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      Paint n a b x 0=top ∧ Paint n a b x (bottom n holes)=bot ∧
        ∀ i < holes, Paint n a b x (bottom n i)=bot ∧ Paint n a b x (bottom n i+3*n)=top := by
  intro x hx ne
  dsimp only
  have f₁ (i : Nat) : Paint n a b x (bottom n i) = if x=0 ∨ x=4 then 1 else 0 := by
    have e := paintAt n a b x i 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e,rowBottom n hn a b i x hx]
    simp [ne]
  have f₂ (i : Nat) (hi : i<holes) :
      Paint n a b x (bottom n i+3*n)=if x=0 ∨ x=4 then 0 else 1 := by
    rw [paintAt n a b x i (3*n) (by omega),rowTop n a b i x hn hx (ha i hi) (hb i hi)]
    interval_cases x <;> simp_all
  refine ⟨?_,f₁ holes,fun i hi => ⟨f₁ i,f₂ i hi⟩⟩
  interval_cases x <;> simp_all [Paint]

theorem paintRise (n holes : Nat) (hn : 0<n) (a b : Nat → Nat)
    (ha : ∀ i<holes, a i<n) (hb : ∀ i<holes, b i<n) {i : Nat} (hi : i<holes) :
    rise n (Paint n a b) (bottom n i) = 6*((a i:ℤ)-(b i:ℤ)) := by
  let c := Paint n a b
  let y := bottom n i
  let h := 3*n
  have lv (x j : Nat) (ht : j≤3*n) : c x (y+j)=Block n a b x i j :=
    paintAt n a b x i j (by omega)
  have hl (j : Nat) (hj : j≤3*n) : c 1 (y+j) = colVal (Lift (a i) j) := by
    rw [lv 1 j hj]
    simp [Block,pairColor]
  have hr (j : Nat) (hj : j≤3*n) : c 3 (y+j) = colVal (Lift (b i) j) := by
    rw [lv 3 j hj]
    simp [Block,pairColor]
  have left : (∑ j ∈ Finset.range h, step (c 1 (y+j)) (c 1 (y+j+1))) = Lift (a i) h := by
    rw [← pathLift (a i) h]
    unfold SumPath
    apply Finset.sum_congr rfl
    intro j hj
    rw [hl j (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega),
      Nat.add_assoc,hl (j+1) (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega)]
  have right : (∑ j ∈ Finset.range h, step (c 3 (y+j)) (c 3 (y+j+1))) = Lift (b i) h := by
    rw [← pathLift (b i) h]
    unfold SumPath
    apply Finset.sum_congr rfl
    intro j hj
    rw [hr j (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega),
      Nat.add_assoc,hr (j+1) (by have := Finset.mem_range.mp hj; dsimp [h] at *; omega)]
  have bot (x : Nat) (hx : x≤4) : c x y=if x=0 ∨ x=2 ∨ x=4 then 1 else 0 := by
    have e := lv x 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e,rowBottom n hn a b i x hx]
  have top (x : Nat) (hx : x≤4) : c x (y+h)=if x=1 ∨ x=3 then 1 else 0 := by
    rw [lv x h (by rfl),rowTop n a b i x hn hx (ha i hi) (hb i hi)]
  have cancel :
      (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
        step (c (1+x) (y+h)) (c (2+x) (y+h)))) = 0 := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    change (step (c 1 y) (c 2 y) - step (c 1 (y+h)) (c 2 (y+h))) +
      (step (c 2 y) (c 3 y) - step (c 2 (y+h)) (c 3 (y+h))) = 0
    rw [bot 1 (by decide),bot 2 (by decide),bot 3 (by decide),
      top 1 (by decide),top 2 (by decide),top 3 (by decide)]
    decide
  change rise n c y = _
  rw [rise,RiseWith,cancel,zero_add,Finset.sum_sub_distrib,left,right,liftLast (ha i hi),liftLast (hb i hi)]
  ring

theorem goodRestrict {n holes : Nat} {names : Nat → Nat} {t : Nat} {c f : Coloring}
    (eq : ∀ x≤4, ∀ y≤bottom n holes, f x y = c x y)
    (h : Good n holes names c t) : Good n holes names f t := by
  have rs (i : Nat) (hi : i<holes) : rise n f (bottom n i) = rise n c (bottom n i) := by
    have bound := bandY (n := n) hi
    unfold rise RiseWith
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      have h := Finset.mem_range.mp hx
      rw [eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega),
        eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega)]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega),
        eq _ (by omega) _ (by omega),eq _ (by omega) _ (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hn,hs⟩ := h.1 x hx y hy
    refine ⟨fun g => (eq x hx y hy).trans (hn g),fun g => ⟨?_,?_⟩⟩
    · intro h₁ h₂
      rw [eq x hx y hy,eq (x+1) (by omega) y hy]
      exact (hs g).1 h₁ h₂
    · intro h₁ h₂
      rw [eq x hx y hy,eq x hx (y+1) (by omega)]
      exact (hs g).2 h₁ h₂
  · intro x hx he
    obtain ⟨h₁,h₂,hh⟩ := h.2.1 x hx he
    refine ⟨(eq x hx 0 (by omega)).trans h₁,(eq x hx _ le_rfl).trans h₂,?_⟩
    intro i hi
    have hp := bandY (n := n) hi
    exact ⟨(eq x hx _ (by omega)).trans (hh i hi).1,(eq x hx _ (by omega)).trans (hh i hi).2⟩
  · intro i hi
    change rise n f (bottom n i) ≡ _ [ZMOD _]
    rw [rs i hi]
    exact h.2.2 i hi

theorem omitFit {n holes : Nat} (hn : 0<n) (names : Nat → Nat)
    (hname : ∀ i<holes, names i<2*n)
    (hmiss : ∃ t : Fin (2*n), ∀ i<holes, names i≠t.val) : Fits n holes names := by
  classical
  obtain ⟨t,ht⟩ := hmiss
  have picks (i : Nat) : ∃ a b : Nat, i<holes →
      a<n ∧ b<n ∧
        6*((a:ℤ)-(b:ℤ)) ≡ 6*((n:ℤ)-(names i:ℤ)+(t.val:ℤ)) [ZMOD 6*((2*n:Nat):ℤ)] := by
    by_cases h : i<holes
    · obtain ⟨a,b,ha,hb,e⟩ := residuePick n hn (hname i h) t.isLt (ht i h)
      exact ⟨a,b,fun _ => ⟨ha,hb,e⟩⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose a b good using picks
  have ha (i : Nat) (hi : i<holes) : a i<n := (good i hi).1
  have hb (i : Nat) (hi : i<holes) : b i<n := (good i hi).2.1
  let c := Paint n a b
  have gg : Good n holes names c t.val := by
    refine ⟨paintProper n holes hn a b ha hb,paintAnchors n holes hn a b ha hb,?_⟩
    intro i hi
    change rise n c (bottom n i) ≡ _ [ZMOD _]
    rw [paintRise n holes hn a b ha hb hi]
    exact (good i hi).2.2
  let f (x : Fin 5) (y : Fin (bottom n holes+1)) : Fin 3 := c x.val y.val
  refine ⟨f,t,goodRestrict ?_ gg⟩
  intro x hx y hy
  change c (x % 5) (y % (bottom n holes+1)) = _
  rw [Nat.mod_eq_of_lt (by omega : x<5), Nat.mod_eq_of_lt (by omega : y<bottom n holes+1)]

abbrev Word (p : Nat) := Fin p → Fin p

def Target {p : Nat} (E : Fin p → Fin p → Prop) (x : Word p) : Prop :=
  ∀ i, x (x i)=i ∧ (x i=i ∨ E i (x i))

def WordFits {n : Nat} [NeZero (2*n)] (x : Word (2*n)) : Prop :=
  Fits n (2*n) (fun i => (x (Fin.ofNat (2*n) i)).val)

noncomputable def PostedFits {n : Nat} [NeZero (2*n)] (x : Word (2*n)) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let steps := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1:ℤ) else -1
  let bot := fun j : Nat => if j=0 ∨ j=4 then (1:Fin 3) else 0
  let top := fun j : Nat => if j=0 ∨ j=4 then (0:Fin 3) else 1
  ∃ (f : Fin 5 → Fin (bottom n (2*n)+1) → Fin 3) (t : Fin (2*n)),
    GoodWith steps bot top n (2*n) (fun i => (x (Fin.ofNat (2*n) i)).val)
      (fun a b => f (Fin.ofNat 5 a) (Fin.ofNat (bottom n (2*n)+1) b)) t.val

theorem iteInstances {A : Type} (P : Prop) (a b : Decidable P) (x y : A) :
    @ite _ P a x y = @ite _ P b x y :=
  congrArg (fun d => @ite _ P d x y) (Subsingleton.elim _ _)

theorem postedFitEq {n : Nat} [NeZero (2*n)] (x : Word (2*n)) : PostedFits x = WordFits x := by
  unfold PostedFits WordFits Fits Good
  dsimp only
  apply congrArg Exists
  funext f
  apply congrArg Exists
  funext t
  congr 1
  · funext a b
    exact iteInstances _ _ _ _ _
  · funext j
    exact iteInstances _ _ _ _ _
  · funext j
    exact iteInstances _ _ _ _ _

theorem wordFitsIff {n : Nat} [NeZero (2*n)] (hn : 0<n) (x : Word (2*n)) :
    WordFits x ↔ ¬Function.Injective x := by
  have existsSym : (∃ t : Fin (2*n), ∀ i<2*n, (x (Fin.ofNat (2*n) i)).val≠t.val) ↔
      ¬Function.Surjective x := by
    classical
    constructor
    · rintro ⟨t,ht⟩ h
      obtain ⟨i,hi⟩ := h t
      have e : Fin.ofNat (2*n) i.val = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact ht i.val i.isLt (by rw [e,hi])
    · intro h
      unfold Function.Surjective at h
      push Not at h
      obtain ⟨t,ht⟩ := h
      exact ⟨t,fun i _ e => ht _ (Fin.ext e)⟩
  rw [Finite.injective_iff_surjective,← existsSym]
  constructor
  · exact fitsOmit
  · apply omitFit hn
    exact fun _ _ => Fin.isLt _


end PEqualNP.Outside.L_lib_3122.Winding

namespace PEqualNP.Outside.L_lib_3122.Slots
open Finset
def pos (w : Nat → Nat) (i : Nat) := ∑ k ∈ range i,w k
theorem pos_zero (w : Nat → Nat) : pos w 0=0 := by simp [pos]
theorem pos_next (w : Nat → Nat) (i : Nat) : pos w (i+1)=pos w i+w i := sum_range_succ ..
theorem pos_mono (w : Nat → Nat) : Monotone (pos w) := monotone_nat_of_le_succ (fun i => by rw [pos_next]; omega)
def first (w : Nat → Nat) (r width i : Nat) := min (r-1) (pos w i / width)
def last (w : Nat → Nat) (r width i : Nat) := min (r-1) ((pos w i+(w i-1))/width)
def visit (w : Nat → Nat) (r width i j : Nat) : Prop := first w r width i ≤ j ∧ j ≤ last w r width i
instance (w : Nat → Nat) (r width i j : Nat) : Decidable (visit w r width i j) :=
  inferInstanceAs (Decidable (_ ∧ _))
def upto (width j z : Nat) := min width (z-j*width)
def bits (w : Nat → Nat) (width i j : Nat) := upto width j (pos w (i+1))-upto width j (pos w i)
def visits (w : Nat → Nat) (r width n j : Nat) := (List.range n).filter (fun i => decide (visit w r width i j))
theorem first_le_last (w : Nat → Nat) (r width i : Nat) : first w r width i≤last w r width i := by
  apply min_le_min_left
  exact Nat.div_le_div_right (by omega)
theorem last_le_next (w : Nat → Nat) (r width i : Nat) : last w r width i≤first w r width (i+1) := by
  unfold last first
  apply min_le_min_left
  apply Nat.div_le_div_right
  rw [pos_next]; omega
theorem coverage (w : Nat → Nat) {n r width i : Nat} (hr : 0<r) (hi : i<n) :
    ∃ j<r,i ∈ visits w r width n j := by
  refine ⟨first w r width i,lt_of_le_of_lt (min_le_left ..) (by omega),?_⟩
  simpa [visits,hi,visit] using first_le_last w r width i

private theorem telescope (h : Nat → Nat) (mono : Monotone h) (n : Nat) :
    ∑ i ∈ range n,(h (i+1)-h i)=h n-h 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    change h n-h 0+(h (n+1)-h n)=h (n+1)-h 0
    have hu : h 0≤h n := mono (Nat.zero_le n)
    have hn : h n≤h (n+1) := mono (Nat.le_succ n)
    omega

theorem block_bits (w : Nat → Nat) (width n j : Nat) : (∑ i∈range n,bits w width i j)≤width := by
  have hm : Monotone (fun i => upto width j (pos w i)) := by
    intro a b hab
    exact min_le_min_left _ (Nat.sub_le_sub_right (pos_mono w hab) _)
  rw [show (∑ i∈range n,bits w width i j)=_ from telescope _ hm n]
  exact le_trans (Nat.sub_le _ _) (min_le_left ..)

private theorem count_is (w : Nat → Nat) {r width n j : Nat} :
    (visits w r width n j).length = ∑ i∈range n, if visit w r width i j then 1 else 0 := by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    simp only [visits,List.range_succ,List.filter_append,List.length_append] at ih ⊢
    rw [Finset.sum_range_succ,ih]
    by_cases h : visit w r width n j <;> simp [h]

theorem total_visits (w : Nat → Nat) {r width : Nat} (hr : 0<r) (n : Nat) :
    (∑ j∈range r,(visits w r width n j).length)≤n+(r-1) := by
  have count (i : Nat) : (∑ j∈range r,if visit w r width i j then 1 else 0)=
      last w r width i+1-first w r width i := by
    have hlast : last w r width i<r := lt_of_le_of_lt (min_le_left ..) (by omega)
    rw [Finset.sum_boole]
    have he : (range r).filter (fun j => visit w r width i j)=Icc (first w r width i) (last w r width i) := by
      apply Finset.ext
      intro j
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
      unfold visit
      omega
    rw [he,Nat.card_Icc]
    rfl
  have prefixCount (k : Nat) : (∑ i∈range k,(last w r width i+1-first w r width i))≤k+first w r width k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have := last_le_next w r width k
      have := first_le_last w r width k
      omega
  simp_rw [count_is]
  rw [sum_comm]
  simp_rw [count]
  have := prefixCount n
  have up : first w r width n≤r-1 := min_le_left .. 
  omega
private theorem sum_upto (width z r : Nat) : ∑ j∈range r,upto width j z=min (r*width) z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,Nat.succ_mul]
    unfold upto
    omega
theorem center_bits (w : Nat→Nat) (r width n i : Nat) (hi : i<n)
    (fit : pos w n ≤ r*width) : (∑ j∈range r,bits w width i j)=w i := by
  have hmin (j : Nat) : upto width j (pos w i) ≤ upto width j (pos w (i+1)) :=
    min_le_min_left _ (Nat.sub_le_sub_right (pos_mono w (Nat.le_succ _)) _)
  have h (j : Nat) : bits w width i j + upto width j (pos w i)=upto width j (pos w (i+1)) :=
    Nat.sub_add_cancel (hmin j)
  have eq : (∑ j∈range r,bits w width i j)+(∑ j∈range r,upto width j (pos w i))=
      ∑ j∈range r,upto width j (pos w (i+1)) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun j _ => h j)
  have hu := le_trans (pos_mono w (show i+1≤n by omega)) fit
  have hl := le_trans (pos_mono w (Nat.le_of_lt hi)) fit
  rw [sum_upto,sum_upto,min_eq_right hl,min_eq_right hu,pos_next] at eq
  omega
theorem visit_of_bits (w : Nat→Nat) (width r i j : Nat) (wide : 0<width) (hj : j<r)
    (touch : 0<bits w width i j) : visit w r width i j := by
  unfold bits upto at touch
  rw [pos_next] at touch
  have stem : pos w i < (j+1)*width := by rw [Nat.add_mul]; simp; omega
  have finish : j*width≤pos w i+(w i-1) := by omega
  have hh : pos w i /width<j+1 := (Nat.div_lt_iff_lt_mul wide).mpr stem
  have hf : j≤(pos w i+(w i-1))/width := (Nat.le_div_iff_mul_le wide).mpr finish
  exact ⟨le_trans (min_le_right ..) (by omega),le_min (by omega) hf⟩

end PEqualNP.Outside.L_lib_3122.Slots

namespace PEqualNP.Outside.L_lib_3122.Register
abbrev Reg (b : Nat) := Fin b → Bool
abbrev State (b : Nat) := Option (Reg b)
private def covers (lo hi k : Nat) := lo ≤ k ∧ k < hi
private instance (lo hi k : Nat) : Decidable (covers lo hi k) :=
  inferInstanceAs (Decidable (_ ∧ _))
def agrees {b : Nat} (lo hi : Nat) (data : Nat→Bool) (a : Reg b) :=
  ∀ i : Fin b, covers lo hi i.val → a i=data i.val
def write {b : Nat} (lo hi : Nat) (data : Nat→Bool) (a : Reg b) : Reg b :=
  fun i => if covers lo hi (b+i.val) then data (b+i.val) else a i
noncomputable def process {b : Nat} (lo hi : Nat) (data : Nat→Bool) (s : State b) : State b := by
  classical exact s.bind (fun a => if agrees lo hi data a then some (write lo hi data a) else none)

theorem process_some {b : Nat} (lo hi : Nat) (data : Nat→Bool) (a : Reg b) :
    process lo hi data (some a)=@ite _ (agrees lo hi data a) (Classical.propDecidable _)
      (some (write lo hi data a)) none := rfl
theorem process_none {b : Nat} (lo hi : Nat) (data : Nat→Bool) : process lo hi data (none : State b)=none := rfl
theorem write_at {b : Nat} (lo hi : Nat) (data : Nat→Bool) (a : Reg b) (i : Fin b) :
    write lo hi data a i = if lo ≤ b+i.val ∧ b+i.val < hi then data (b+i.val) else a i := rfl
private theorem agree_join {b lo mid hi : Nat} (hm : lo≤mid) (hh : mid≤hi) (d : Nat→Bool) (a : Reg b) :
    agrees lo hi d a ↔ agrees lo mid d a ∧ agrees mid hi d (write lo mid d a) := by
  have stays (i : Fin b) (h : mid ≤ i.val) : write lo mid d a i = a i := by
    rw [write_at,if_neg (by omega)]
  constructor
  · intro f
    constructor
    · intro i c
      exact f i ⟨c.1,by have := c.2; omega⟩
    · intro i c
      rw [stays i c.1]
      exact f i ⟨by have := c.1; omega,c.2⟩
  · rintro ⟨f,g⟩ i c
    by_cases e : i.val < mid
    · exact f i ⟨c.1,e⟩
    · have v := g i ⟨by omega,c.2⟩
      rwa [stays i (by omega)] at v

private theorem write_join {b lo mid hi : Nat} (hm : lo≤mid) (hh : mid≤hi) (d : Nat→Bool) (a : Reg b) :
    write mid hi d (write lo mid d a) = write lo hi d a := by
  funext i
  simp only [write_at]
  split_ifs <;> first | rfl | omega

theorem process_join {b lo mid hi : Nat} (hm : lo≤mid) (hh : mid≤hi) (d : Nat→Bool) (s : State b) :
    process mid hi d (process lo mid d s) = process lo hi d s := by
  classical
  cases s with
  | none => rfl
  | some a =>
    by_cases f : agrees lo mid d a
    · by_cases g : agrees mid hi d (write lo mid d a)
      · have ok := (agree_join hm hh d a).mpr ⟨f,g⟩
        simp [process_some,f,g,ok,write_join hm hh]
      · have bad : ¬agrees lo hi d a := fun h => g ((agree_join hm hh d a).mp h).2
        simp [process_some,f,g,bad]
    · have bad : ¬agrees lo hi d a := fun h => f ((agree_join hm hh d a).mp h).1
      simp [process_some,f,bad,process_none]

theorem process_local {b lo hi : Nat} {d d' : Nat→Bool}
    (same : ∀ k, lo≤k → k<hi → d k=d' k) (s : State b) : process lo hi d s = process lo hi d' s := by
  classical
  cases s with
  | none => rfl
  | some a =>
    have he : agrees lo hi d a ↔ agrees lo hi d' a := by
      constructor <;> intro h i c
      · rw [←same _ c.1 c.2]; exact h i c
      · rw [same _ c.1 c.2]; exact h i c
    have hw : write lo hi d a=write lo hi d' a := by
      funext i
      rw [write_at,write_at]
      split <;> rename_i h
      · exact same _ h.1 h.2
      · rfl
    simp only [process_some,he,hw]

theorem process_nil {b lo : Nat} (d : Nat→Bool) (s : State b) : process lo lo d s=s := by
  classical
  cases s with
  | none => rfl
  | some a =>
    have h : agrees lo lo d a := by intro i c; have := c.1; have := c.2; omega
    have e : write lo lo d a=a := by funext i; rw [write_at,if_neg (by omega)]
    simp [process_some,h,e]

noncomputable def run {b : Nat} (bounds : Nat→Nat) (data : Nat→Nat→Bool) (s : State b) : Nat→State b
  | 0 => s
  | j+1 => process (bounds j) (bounds (j+1)) (data j) (run bounds data s j)

theorem run_eq {b : Nat} (bounds : Nat→Nat) (mono : Monotone bounds) (chunks : Nat→Nat→Bool) (data : Nat→Bool)
    (s : State b) (n : Nat)
    (ok : ∀ j<n, ∀ k, bounds j≤k → k<bounds (j+1) → chunks j k=data k) :
    run bounds chunks s n = process (bounds 0) (bounds n) data s := by
  induction n with
  | zero => exact (process_nil data s).symm
  | succ n ih =>
    change process _ _ _ (run bounds chunks s n)=_
    rw [ih (fun j hj => ok _ (Nat.lt_succ_of_lt hj)),process_local (ok n (Nat.lt_succ_self _))]
    exact process_join (mono (Nat.zero_le _)) (mono (Nat.le_succ _)) _ _

theorem state_card (b : Nat) : Fintype.card (State b)=2^b+1 := by simp [State,Reg]
end PEqualNP.Outside.L_lib_3122.Register

namespace PEqualNP.Outside.L_lib_3122.LeafScan
variable {V : Type} [DecidableEq V]
abbrev Screen := Option Bool

def tag (center vertex value : V) : Option Bool :=
  if value=vertex then some false else if value=center then some true else none

def screenStep : Screen → Option Bool → Screen
  | none, _ => none
  | _, none => none
  | some false, some b => some b
  | some true, some false => some true
  | some true, some true => none

def claims {α : Type} (tags : α→Option Bool) (l : List α) :=
  l.filter (fun v => decide (tags v=some true))

def clean {α : Type} (tags : α→Option Bool) (l : List α) := ∀ a∈l,tags a≠none

theorem screen_card : Fintype.card Screen=3 := by decide

theorem screen_fold {α : Type} (tags : α→Option Bool) (l : List α) (a : Bool) :
    l.foldl (fun seen u => screenStep seen (tags u)) (some a) =
      @ite _ (clean tags l ∧ a.toNat+(claims tags l).length ≤ 1) (Classical.propDecidable _)
        (some (a || decide (0<(claims tags l).length))) none := by
  classical
  have dead (s : List α) : s.foldl (fun seen u => screenStep seen (tags u)) none=none := by
    induction s with
    | nil => rfl
    | cons u s ih => exact ih
  induction l generalizing a with
  | nil => cases a <;> simp [claims,clean]
  | cons u l ih =>
    have c : clean tags (u::l) ↔ tags u≠none ∧ clean tags l := by simp [clean]
    have cl : claims tags (u::l)=(if tags u=some true then u::claims tags l else claims tags l) := by
      by_cases t : tags u=some true <;> simp [claims,t]
    have table (a b : Bool) : screenStep (some a) (some b) = (if a && b then none else some (a || b)) := by cases a <;> cases b <;> rfl
    rw [List.foldl_cons]
    cases a <;> cases t : tags u with
    | none =>
      change l.foldl _ none=_
      rw [dead]
      simp [c,t]
    | some b =>
      cases b <;>
        rw [table] <;>
        cases lz : claims tags l with
        | nil => by_cases h : clean tags l <;> simp [ih,dead,c,cl,t,lz,h]
        | cons v vs => cases vs <;> by_cases h : clean tags l <;> simp [ih,dead,c,cl,t,lz,h]

theorem tag_ok (c v u : V) : tag c v u ≠ none ↔ u=v ∨ u=c := by
  by_cases e : u=v <;> by_cases f : u=c <;> simp only [tag,if_pos,if_neg,e,f] <;> simp_all
theorem tag_claim (c v u : V) (other : v≠c) : tag c v u = some true ↔ u=c := by
  by_cases e : u=v <;> by_cases f : u=c <;> simp_all [tag]

def plus {b : Nat} (a z : Fin b→Bool) : Fin b→Bool := fun i => xor (a i) (z i)
def loadStep {α : Type} {b : Nat} (mask : α→Fin b→Bool) (a : Fin b→Bool) (v : α) (t : Option Bool) :=
  if t=some true then plus a (mask v) else a

theorem load_fold {α : Type} {b : Nat} (tags : α→Option Bool) (mask : α→Fin b→Bool) (l : List α) (a : Fin b→Bool) :
    l.foldl (fun z v => loadStep mask z v (tags v)) a =
      (claims tags l).foldl (fun z v => plus z (mask v)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldl_cons,ih]
    by_cases h : tags v=some true <;> simp [claims,loadStep,h]

theorem load_no_claim {α : Type} {b} (tags : α→Option Bool) (mask : α→Fin b→Bool) (l : List α)
    (a : Fin b→Bool) (nil : claims tags l=[]) :
    l.foldl (fun z v => loadStep mask z v (tags v)) a=a := by rw [load_fold,nil]; rfl
theorem load_one_claim {α : Type} {b} (tags : α→Option Bool) (mask : α→Fin b→Bool) (l : List α)
    (a : Fin b→Bool) (v : α) (one : claims tags l=[v]) :
    l.foldl (fun z u => loadStep mask z u (tags u)) a=plus a (mask v) := by rw [load_fold,one]; rfl

theorem load_fresh {b} (a : Fin b→Bool) : plus (fun _ => false) a=a := by funext i; simp [plus]
theorem load_cancel {b} (a z : Fin b→Bool) : plus a z=(fun _ => false) ↔ a=z := by
  constructor
  · intro eq; funext i
    have h := congrFun eq i
    cases ax : a i <;> cases zx : z i <;> simp_all [plus]
  · rintro rfl; funext i; simp [plus]

theorem zero_or_one {α : Type} (l : List α) (hl : l.length≤1) : l=[] ∨ ∃ a,l=[a] := by
  cases l with
  | nil => exact Or.inl rfl
  | cons x l =>
    obtain rfl : l=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    exact Or.inr ⟨x,rfl⟩

end PEqualNP.Outside.L_lib_3122.LeafScan

namespace PEqualNP.Outside.L_lib_3122.Register
def trim {b : Nat} (hi : Nat) (a : Reg b) : Reg b := fun i => if b+i.val < hi then a i else false
def post {b : Nat} (hi : Nat) (expected : Nat→Bool) (s : State b) : Prop :=
  ∃ a, s=some a ∧ trim hi a=trim hi (fun i => expected (b+i.val))
theorem checkBlock (b hi : Nat) (bound : hi≤2*b) (expected observed : Nat→Bool) :
    post hi expected (process 0 hi observed (some (fun i : Fin b => expected i.val))) ↔
      ∀ k<hi, observed k=expected k := by
  classical
  let init : Reg b := fun i => expected i.val
  have hwrite (i : Fin b) (hit : b+i.val<hi) : write 0 hi observed init i=observed (b+i.val) := by
    simp [write_at,hit]
  change post hi expected (process 0 hi observed (some init)) ↔ _
  rw [process_some]
  by_cases ok : agrees 0 hi observed init
  · rw [if_pos ok]
    constructor
    · rintro ⟨a,eq,h⟩ k hk
      obtain rfl := Option.some.inj eq
      by_cases low : k<b
      · exact (ok ⟨k,low⟩ ⟨Nat.zero_le _,hk⟩).symm
      · let i : Fin b := ⟨k-b,by omega⟩
        have e : b+i.val=k := by dsimp [i]; omega
        have hit : b+i.val<hi := e ▸ hk
        have v := congrFun h i
        simpa [trim,hit,hwrite i hit,e,hk] using v
    · intro h
      refine ⟨_,rfl,?_⟩
      funext i
      by_cases hit : b+i.val<hi
      · simp [trim,hit,hwrite i hit,h _ hit]
      · simp [trim,hit]
  · rw [if_neg ok]
    constructor
    · rintro ⟨a,eq,_⟩; cases eq
    · intro h
      exact (ok (fun i hk => (h i.val hk.2).symm)).elim
end PEqualNP.Outside.L_lib_3122.Register

namespace PEqualNP.Outside.L_lib_3122.Stars

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

structure Family (V : Type) [Fintype V] [DecidableEq V] where
  C : Finset V
  leaves : V → Finset V
  w : V → ℕ
  clear : ∀ c ∈ C, Disjoint C (leaves c)
  apart : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (leaves c) (leaves d)
  size : ∀ c ∈ C, (leaves c).card + 1 = 2^(w c)

namespace Family
variable (F : Family V)

def edge (v u : V) : Prop :=
  (v ∈ F.C ∧ u ∈ F.leaves v) ∨ (u ∈ F.C ∧ v ∈ F.leaves u)

def target (x : V → V) : Prop := ∀ v, x (x v) = v ∧ (x v = v ∨ F.edge v (x v))

def site (c : F.C) : Finset V := insert c.val (F.leaves c.val)

theorem leaf_out {c : F.C} {v : V} (h : v ∈ F.leaves c.val) : v ∉ F.C :=
  fun hc => Finset.disjoint_left.mp (F.clear c.val c.property) hc h

theorem owner_eq {c d : F.C} {v : V} (h : v ∈ F.leaves c.val) (h' : v ∈ F.leaves d.val) :
    c = d := by
  by_contra he
  exact Finset.disjoint_left.mp (F.apart c c.property d d.property (fun e => he (Subtype.ext e))) h h'

theorem site_owner {c d : F.C} {v : V} (h : v ∈ F.site c) (h' : v ∈ F.site d) : c = d := by
  rcases Finset.mem_insert.mp h with hv | hv <;> rcases Finset.mem_insert.mp h' with hu | hu
  · exact Subtype.ext (hv.symm.trans hu)
  · exact False.elim ((F.leaf_out hu) (hv ▸ c.property))
  · exact False.elim ((F.leaf_out hv) (hu ▸ d.property))
  · exact F.owner_eq hv hu

theorem site_card (c : F.C) : (F.site c).card = 2^(F.w c) := by
  have hc : c.val ∉ F.leaves c.val := fun h => F.leaf_out h c.property
  rw [site, Finset.card_insert_of_notMem hc, F.size c c.property]

abbrev Choice := (c : F.C) → ↥(F.site c)

theorem choice_card : Fintype.card (F.Choice) = 2^(∑ c ∈ F.C, F.w c) := by
  classical
  change Fintype.card ((c : F.C) → ↥(F.site c)) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe, F.site_card]
  rw [← Finset.prod_pow_eq_pow_sum F.C F.w (2 : ℕ)]
  exact Finset.prod_attach F.C (fun v : V => (2 : ℕ)^(F.w v))

noncomputable def owner (v : V) : Option F.C := by
  classical
  exact if h : ∃ c : F.C, v ∈ F.leaves c.val then some h.choose else none

theorem owner_some {c : F.C} {v : V} : F.owner v = some c ↔ v ∈ F.leaves c.val := by
  classical
  unfold owner
  split
  next h =>
    constructor
    · intro e
      have he := Option.some.inj e
      exact he ▸ h.choose_spec
    · intro hv
      exact congrArg some (F.owner_eq h.choose_spec hv)
  next h =>
    constructor
    · intro e; cases e
    · intro hv; exact (h ⟨c,hv⟩).elim

noncomputable def word (a : F.Choice) (v : V) : V := by
  classical
  exact if hc : v ∈ F.C then (a ⟨v,hc⟩).val else
    match F.owner v with
    | none => v
    | some c => if (a c).val = v then c.val else v

theorem word_center (a : F.Choice) (c : F.C) : F.word a c.val = (a c).val := by
  classical
  simp [word,c.property]

theorem word_leaf (a : F.Choice) {c : F.C} {v : V} (hv : v ∈ F.leaves c.val) :
    F.word a v = if (a c).val = v then c.val else v := by
  classical
  simp [word, F.leaf_out hv, (F.owner_some).2 hv]

theorem word_target (a : F.Choice) : F.target (F.word a) := by
  classical
  intro v
  by_cases hc : v ∈ F.C
  · let c : F.C := ⟨v,hc⟩
    change F.word a (F.word a c.val) = c.val ∧ _
    rw [F.word_center a c]
    rcases Finset.mem_insert.mp (a c).property with he | hl
    · exact ⟨by rw [he,F.word_center,he], Or.inl he⟩
    · exact ⟨by simp [F.word_leaf a hl], Or.inr (Or.inl ⟨hc,hl⟩)⟩
  · cases ho : F.owner v with
    | none =>
      have fx : F.word a v = v := by simp [word,hc,ho]
      exact ⟨by rw [fx,fx],Or.inl fx⟩
    | some c =>
      have hv := F.owner_some.mp ho
      by_cases ha : (a c).val = v
      · have fx : F.word a v = c.val := by simp [F.word_leaf a hv,ha]
        exact ⟨by rw [fx,F.word_center,ha],Or.inr (Or.inr (fx ▸ ⟨c.property,hv⟩))⟩
      · have fx : F.word a v = v := by simp [F.word_leaf a hv,ha]
        exact ⟨by rw [fx,fx],Or.inl fx⟩

noncomputable def splice (a b : F.Choice) (v : V) : V :=
  if v ∈ F.C then F.word a v else F.word b v

theorem splice_same (a : F.Choice) : F.splice a a = F.word a := by
  funext v
  simp [splice]

theorem splice_injective {a b : F.Choice} (h : Function.Injective (F.splice a b)) : a = b := by
  classical
  funext c
  apply Subtype.ext
  by_contra ne
  have fc : F.splice a b c.val = (a c).val := by simp [splice,c.property,F.word_center]
  rcases Finset.mem_insert.mp (a c).property with ha | ha
  · rcases Finset.mem_insert.mp (b c).property with hb | hb
    · exact ne (ha.trans hb.symm)
    · have f : F.splice a b (b c).val = c.val := by simp [splice,F.leaf_out hb,F.word_leaf b hb]
      have e := h (fc.trans (ha.trans f.symm))
      exact F.leaf_out hb (e ▸ c.property)
  · have f : F.splice a b (a c).val = (a c).val := by
      simp [splice,F.leaf_out ha,F.word_leaf b ha, Ne.symm ne]
    have e := h (fc.trans f.symm)
    exact F.leaf_out ha (e ▸ c.property)

end Family
end PEqualNP.Outside.L_lib_3122.Stars

namespace PEqualNP.Outside.L_lib_3122.Stars.Family
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (F : Family V)

def leafGood (x : V → V) (c : F.C) : Prop :=
  (∀ v ∈ F.leaves c.val, x v = v ∨ x v = c.val) ∧
  ∀ u ∈ F.leaves c.val, ∀ v ∈ F.leaves c.val, x u = c.val → x v = c.val → u = v

def padding (v : V) : Prop := v ∉ F.C ∧ F.owner v = none

noncomputable def pick (x : V → V) (c : F.C) : ↥(F.site c) := by
  classical
  exact if h : ∃ v ∈ F.leaves c.val, x v = c.val then
    ⟨h.choose, Finset.mem_insert_of_mem h.choose_spec.1⟩
  else ⟨c.val,Finset.mem_insert_self ..⟩

theorem pick_eq {x : V → V} {c : F.C} (ok : F.leafGood x c) {v : V}
    (hv : v ∈ F.leaves c.val) : (F.pick x c).val = v ↔ x v = c.val := by
  classical
  unfold pick
  split
  next h =>
    dsimp only
    constructor
    · intro eq; exact eq ▸ h.choose_spec.2
    · exact fun eq => ok.2 _ h.choose_spec.1 _ hv h.choose_spec.2 eq
  next h =>
    dsimp only
    constructor
    · intro eq; exact (F.leaf_out hv (eq ▸ c.property)).elim
    · intro eq; exact (h ⟨v,hv,eq⟩).elim

theorem pick_self {x : V → V} {c : F.C} (h : ∀ v ∈ F.leaves c.val, x v ≠ c.val) :
    (F.pick x c).val = c.val := by
  classical
  have no : ¬ ∃ v ∈ F.leaves c.val, x v = c.val := by
    rintro ⟨v,hv,e⟩; exact h v hv e
  simp [pick,no]

theorem word_pick {x : V → V} (lg : ∀ c, F.leafGood x c)
    (pg : ∀ v, F.padding v → x v = v)
    (cg : ∀ c : F.C, x c.val = (F.pick x c).val) : x = F.word (F.pick x) := by
  classical
  funext v
  by_cases hc : v ∈ F.C
  · let c : F.C := ⟨v,hc⟩
    change x c.val = F.word (F.pick x) c.val
    rw [F.word_center, cg]
  · cases ho : F.owner v with
    | none => simpa [word,hc,ho] using pg v ⟨hc,ho⟩
    | some c =>
      have hv := F.owner_some.mp ho
      rw [F.word_leaf _ hv]
      by_cases e : x v = c.val
      · simp [(F.pick_eq (lg c) hv).2 e,e]
      · have ne : (F.pick x c).val ≠ v := fun eq => e ((F.pick_eq (lg c) hv).1 eq)
        simpa [ne] using ((lg c).1 v hv).resolve_right e

theorem target_iff (x : V → V) : F.target x ↔
    (∀ c, F.leafGood x c) ∧ (∀ v, F.padding v → x v = v) ∧
      (∀ c : F.C, x c.val = (F.pick x c).val) := by
  classical
  constructor
  · intro h
    have inj : Function.Injective x := fun u v e =>
      (h u).1.symm.trans ((congrArg x e).trans (h v).1)
    have lg (c : F.C) : F.leafGood x c := by
      constructor
      · intro v hv
        rcases (h v).2 with e | ⟨hc,_⟩ | ⟨hc,hv'⟩
        · exact Or.inl e
        · exact (F.leaf_out hv hc).elim
        · exact Or.inr (congrArg Subtype.val (F.owner_eq (c:=⟨x v,hc⟩) (d:=c) hv' hv))
      · intro u _ v _ eu ev
        exact inj (eu.trans ev.symm)
    refine ⟨lg,?_,?_⟩
    · intro v hv
      rcases (h v).2 with e | ⟨hc,_⟩ | ⟨hc,hl⟩
      · exact e
      · exact (hv.1 hc).elim
      · have eq := (F.owner_some (c:=⟨x v,hc⟩)).2 hl
        rw [hv.2] at eq
        cases eq
    · intro c
      rcases (h c.val).2 with e | ⟨_,hl⟩ | ⟨hc,hl⟩
      · rw [e,F.pick_self]
        intro v hv ev
        have eq := inj (ev.trans e.symm)
        exact F.leaf_out hv (eq ▸ c.property)
      · exact ((F.pick_eq (lg c) hl).2 (h c.val).1).symm
      · exact (F.leaf_out (c:=⟨x c.val,hc⟩) hl c.property).elim
  · rintro ⟨lg,pg,cg⟩
    have eq := F.word_pick lg pg cg
    exact eq ▸ F.word_target (F.pick x)

end PEqualNP.Outside.L_lib_3122.Stars.Family

namespace PEqualNP.Outside.L_lib_3122.Program
variable {V S : Type}
inductive Op (V S : Type) where
  | changeState (f : S → S)
  | read (v : V) (f : S → V → S)

def applyOp (x : (V → V)) : Op V S → S → S
  | .changeState f => f
  | .read v f => fun s => f s (x v)

def Exec (x : (V → V)) (P : List (Op V S)) (s : S) : S :=
  P.foldl (fun u op => applyOp x op u) s

theorem execAppend (x : (V → V)) (P R : List (Op V S)) (s : S) :
    Exec x (P++R) s=Exec x R (Exec x P s) := List.foldl_append

def Trace (P : List (Op V S)) : List (V) :=
  P.filterMap (fun x => match x with | .changeState _ => none | .read v _ => some v)

theorem traceAppend (P R : List (Op V S)) : Trace (P++R)=Trace P++Trace R :=
  List.filterMap_append

theorem execTick (x : (V → V)) (f : S → S) (s : S) :
    Exec x [.changeState f] s=f s := rfl

theorem execRead (x : (V → V)) (v : V) (f : S → V → S) (s : S) :
    Exec x [.read v f] s=f s (x v) := rfl

theorem traceTick (f : S → S) : Trace [Op.changeState (V := V) f] = [] := rfl

theorem traceRead (v : V) (f : S → V → S) : Trace [Op.read v f] = [v] := rfl

abbrev ReadOp (V S : Type) := V × (S → V → S)

def RunRead (x : (V → V)) (P : List (ReadOp V S)) (s : S) : S :=
  P.foldl (fun u t => t.2 u (x t.1)) s

def compile : List (Op V S) → List (ReadOp V S) × (S → S)
  | [] => ([],id)
  | .read v f :: xs =>
    let c := compile xs
    ((v,f)::c.1,c.2)
  | .changeState f :: xs =>
    let c := compile xs
    match c.1 with
    | [] => ([],c.2 ∘ f)
    | (v,g)::ys => ((v,fun s => g (f s))::ys,c.2)

theorem compileSound (P : List (Op V S)) :
    ((compile P).1.map Prod.fst = Trace P) ∧
      ∀ x s, (compile P).2 (RunRead x (compile P).1 s)=Exec x P s := by
  induction P with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons a xs ih =>
    cases a with
    | read v f =>
      refine ⟨?_,fun x s => ih.2 x (f s (x v))⟩
      change v::(compile xs).1.map Prod.fst = v::Trace xs
      rw [ih.1]
    | changeState f =>
      cases h : (compile xs).1 with
      | nil =>
        simp only [compile,h,Trace,List.filterMap_cons_none,List.map_nil]
        refine ⟨by simpa only [h,List.map_nil,Trace] using ih.1,fun x s => ?_⟩
        have hh := ih.2 x (f s)
        rw [h] at hh
        exact hh
      | cons a ys =>
        obtain ⟨v,g⟩ := a
        simp only [compile,h,Trace,List.filterMap_cons_none,List.map_cons]
        refine ⟨by simpa only [h,List.map_cons,Trace] using ih.1,fun x s => ?_⟩
        have hh := ih.2 x (f s)
        rw [h] at hh
        exact hh

theorem listIdx {A : Type} (P : List A) (d : A) :
    (List.range P.length).map (fun i => (P[i]?).getD d) = P := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hk]

theorem reads {n : ℕ} (P : List (Op V S)) (start : S) (acc : S → Prop) (eqv : S ≃ Fin n) (d : V) :
    ∃ (ini : Fin n) (step : ℕ → Fin n → V → Fin n) (test : Fin n → Prop),
    ∀ x, acc (Exec x P start) ↔ test ((List.range (Trace P).length).foldl
      (fun a j => step j a (x ((Trace P).getD j d))) ini) := by
  let R := (compile P).1
  let default : ReadOp V S := (d,fun s _ => s)
  let get (j : ℕ) := (R[j]?).getD default
  let pos (j : ℕ) := (get j).1
  have e : (List.range R.length).map get = R := listIdx R default
  have trace : (List.range R.length).map pos = Trace P := by
    change (List.range R.length).map (Prod.fst ∘ get) = _
    rw [← List.map_map,e,(compileSound P).1]
  have sz : (Trace P).length = R.length := by simp [← trace]
  have addr (j : ℕ) (hj : j < R.length) : (Trace P).getD j d = pos j := by
    rw [←trace]
    simp [List.getD_eq_getElem?_getD,hj]
  let step (j : ℕ) (s : Fin n) (v : V) := eqv ((get j).2 (eqv.symm s) v)
  refine ⟨eqv start,step,fun s => acc ((compile P).2 (eqv.symm s)),?_⟩
  intro x
  have tr (L : List ℕ) (s : S) (hL : ∀ j ∈ L, j<R.length) :
      L.foldl (fun a j => step j a (x ((Trace P).getD j d))) (eqv s) =
        eqv (L.foldl (fun a j => (get j).2 a (x (pos j))) s) := by
    induction L generalizing s with
    | nil => rfl
    | cons j L ih =>
      simp only [List.foldl_cons,step,Equiv.symm_apply_apply,addr j (hL _ List.mem_cons_self)]
      apply ih
      exact fun k hk => hL k (List.mem_cons_of_mem _ hk)
  have ev : (List.range R.length).foldl (fun a j => (get j).2 a (x (pos j))) start = RunRead x R start := by
    have h := List.foldl_map (f := get) (g := fun u (j : ReadOp V S) => j.2 u (x j.1))
      (l := List.range R.length) (init := start)
    rw [e] at h
    exact h.symm
  rw [sz,tr _ _ (fun _ => List.mem_range.mp),ev]
  simp only [Equiv.symm_apply_apply]
  change acc (Exec x P start) ↔ acc ((compile P).2 (RunRead x (compile P).1 start))
  rw [(compileSound P).2]

def scan {A : Type} (vs : List A) (src : A → V) (update : A → S → V → S) : List (Op V S) :=
  vs.map (fun a => Op.read (src a) (update a))

theorem trace_scan {A : Type} (vs : List A) (src : A → V) (update : A → S → V → S) :
    Trace (scan vs src update) = vs.map src := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact congrArg (List.cons (src v)) ih

theorem exec_scan {A : Type} (vs : List A) (src : A → V) (update : A → S → V → S)
    (x : V → V) (s : S) :
    Exec x (scan vs src update) s = vs.foldl (fun z a => update a z (x (src a))) s := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih => exact ih _

theorem trace_flat {A : Type} (vs : List A) (f : A → List (Op V S)) :
    Trace (vs.flatMap f) = vs.flatMap (fun v => Trace (f v)) := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons,traceAppend,ih]

theorem exec_flat {A : Type} (vs : List A) (f : A → List (Op V S)) (x : V → V) (s : S) :
    Exec x (vs.flatMap f) s = vs.foldl (fun z a => Exec x (f a) z) s := by
  induction vs generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons,execAppend,ih]

end PEqualNP.Outside.L_lib_3122.Program

namespace PEqualNP.Outside.L_lib_3122.Rank

def RankStatement : Prop := ∀ (K : Type) [Field K] (s : Nat) (d : Nat → Nat),
  let width := fun j => d j + 1
  let X := (i : Fin (s+1)) → Fin (width (2*i.val)) → Fin (width (2*i.val+1))
  let G := (i : Fin s) → Fin (width (2*i.val+1)) → Fin (width (2*(i.val+1)))
  let Y := Fin (width 0) × G × (Fin (width (2*s+1)) → Bool)
  let M : Matrix X Y K := fun x y =>
    let state := (List.finRange s).foldl (fun (a : Nat) i =>
      (y.2.1 i (x i.castSucc (Fin.ofNat _ a))).val) y.1.val
    if y.2.2 (x (Fin.last s) (Fin.ofNat _ state)) then 1 else 0
  Matrix.rank M =
    ∑ t ∈ Finset.range (2*(s+1)+1), ∏ j ∈ Finset.Ico t (2*(s+1)), d j

variable {A : Type} [Fintype A]

def carry {Q : Type} (s : ℕ) (cx gy : ℕ → Q → Q) (init : Q) : Q :=
  (List.finRange s).foldl (fun q i => gy i.val (cx i.val q)) init

theorem fold_values {q : ℕ} [NeZero q] (s : ℕ) (cx gy : ℕ → Fin q → Fin q) (init : Fin q) :
    (List.finRange s).foldl (fun (a : ℕ) i => (gy i.val (cx i.val (Fin.ofNat q a))).val) init.val =
        (carry s cx gy init).val := by
  have generalizeList (l : List (Fin s)) (a : Fin q) :
      l.foldl (fun (v : ℕ) i => (gy i.val (cx i.val (Fin.ofNat q v))).val) a.val =
      (l.foldl (fun v i => gy i.val (cx i.val v)) a).val := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      have eq : Fin.ofNat q a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      rw [eq,ih]
  exact generalizeList _ _

theorem geom_le (a n : ℕ) (ha : 2 ≤ a) :
    (∑ t ∈ Finset.range (n+1), a^(n-t)) < 2*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have e : (∑ i ∈ Finset.range (n+1), a ^ (n+1 - (i+1))) =
        ∑ i ∈ Finset.range (n+1), a^(n-i) := by simp
    rw [e,Nat.sub_zero,pow_succ]
    have ha' : 2*a^n ≤ a^n*a := by simpa [Nat.mul_comm] using (Nat.mul_le_mul_left (a^n) ha)
    omega

theorem diagonal_bound (rankFormula : RankStatement) (s b : ℕ) (hb : 0 < b)
    (cx : A → ℕ → Fin (2^b+1) → Fin (2^b+1))
    (gy : A → ℕ → Fin (2^b+1) → Fin (2^b+1))
    (init : A → Fin (2^b+1)) (acc : A → Fin (2^b+1) → Bool)
    (diag : ∀ x y, acc y (cx x s (carry s (cx x) (gy y) (init y))) = true ↔ x = y) :
    Fintype.card A < 2 * 2^(2*b*(s+1)) := by
  classical
  let a := 2^b
  let Q := Fin (a+1)
  let X := Fin (s+1) → Q → Q
  let Y := Q × (Fin s → Q → Q) × (Q → Bool)
  let M : Matrix X Y ℚ := fun x y =>
    let mid := (List.finRange s).foldl (fun (k : ℕ) i => (y.2.1 i (x i.castSucc (Fin.ofNat _ k))).val) y.1.val
    if y.2.2 (x (Fin.last s) (Fin.ofNat _ mid)) then 1 else 0
  let left : A → X := fun x i => cx x i.val
  let right : A → Y := fun y => (init y,fun i => gy y i.val,acc y)
  have sub : M.submatrix left right = (1 : Matrix A A ℚ) := by
    ext x y
    change (if acc y (cx x s (Fin.ofNat (a+1)
      ((List.finRange s).foldl (fun (k : ℕ) i => (gy y i.val (cx x i.val (Fin.ofNat (a+1) k))).val) (init y).val))) then (1:ℚ) else 0) = _
    rw [fold_values]
    have eq (z : Q) : Fin.ofNat (a+1) z.val = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)
    rw [eq,Matrix.one_apply]
    simp [diag]
  have le := Matrix.rank_submatrix_le M left right
  rw [sub, Matrix.rank_one] at le
  have r : M.rank = ∑ t ∈ Finset.range (2*(s+1)+1), a ^ (2*(s+1)-t) := by
    have rr := rankFormula ℚ s (fun _ => a)
    change M.rank = _ at rr
    simpa using rr
  rw [r] at le
  have hb' : 2 ≤ a := by dsimp [a]; exact Nat.le_self_pow (by omega) 2
  have h := lt_of_le_of_lt le (geom_le a _ hb')
  dsimp [a] at h
  rw [← pow_mul] at h
  convert h using 2 <;> ring

end PEqualNP.Outside.L_lib_3122.Rank

namespace PEqualNP.Outside.L_lib_3122.Routes

variable {V Q : Type}

def exec (step : ℕ → Q → V → Q) (x : V → V) : ℕ → List V → Q → Q
  | _, [], z => z
  | i, v :: vs, z => exec step x (i+1) vs (step i z (x v))

theorem exec_append (step : ℕ → Q → V → Q) (x : V → V) (i : ℕ) (u v : List V) (z : Q) :
    exec step x i (u++v) z = exec step x (i+u.length) v (exec step x i u z) := by
  induction u generalizing i z with
  | nil => simp [exec]
  | cons a u ih =>
    simpa [exec,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (ih (i+1) (step i z (x a)))

theorem exec_congr (step : ℕ → Q → V → Q) {x y : V → V} (i : ℕ) (u : List V) (z : Q)
    (h : ∀ v ∈ u, x v = y v) : exec step x i u z = exec step y i u z := by
  induction u generalizing i z with
  | nil => rfl
  | cons a u ih =>
    simp only [exec,h a List.mem_cons_self]
    exact ih _ _ (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem exec_range (step : ℕ → Q → V → Q) (x : V → V) (get : ℕ → V) (n i : ℕ) (z : Q) :
    exec step x i ((List.range' i n).map get) z =
      (List.range' i n).foldl (fun a j => step j a (x (get j))) z := by
  induction n generalizing i z with
  | zero => simp [exec]
  | succ n ih => simp [List.range'_succ, exec, ih]

theorem exec_posted (step : ℕ → Q → V → Q) (x : V → V) (u : List V) (d : V) (z : Q) :
    exec step x 0 u z = (List.range u.length).foldl (fun a j => step j a (x (u.getD j d))) z := by
  have e : (List.range u.length).map (fun j => u.getD j d) = u := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  have h := exec_range step x (fun j => u.getD j d) u.length 0 z
  rwa [← List.range_eq_range', e] at h

def before (gap inner : ℕ → List V) (j : ℕ) : List V :=
  (List.range j).flatMap (fun k => gap k ++ inner k)

def route (gap inner : ℕ → List V) (j : ℕ) := before gap inner j ++ gap j

theorem route_next (gap inner : ℕ → List V) (j : ℕ) :
    route gap inner (j+1) = (route gap inner j ++ inner j) ++ gap (j+1) := by
  simp [route,before,List.range_succ,List.append_assoc]

def through (cx gy : ℕ → Q → Q) (start : Q) : ℕ → Q
  | 0 => start
  | j+1 => gy j (cx j (through cx gy start j))

theorem split_route (step : ℕ → Q → V → Q) (start : Q) (x center leaf : V → V)
    (gap inner : ℕ → List V) (r : ℕ)
    (g : ∀ j ≤ r, ∀ v ∈ gap j, x v = leaf v)
    (m : ∀ j < r, ∀ v ∈ inner j, x v = center v) :
    let cx := fun j => exec step center (route gap inner j).length (inner j)
    let gy := fun j => exec step leaf ((route gap inner j).length + (inner j).length) (gap (j+1))
    exec step x 0 (route gap inner r) start =
      through cx gy (exec step leaf 0 (gap 0) start) r := by
  dsimp only
  induction r with
  | zero =>
    change exec step x 0 (gap 0) start = _
    exact exec_congr step _ _ _ (g 0 (by omega))
  | succ r ih =>
    rw [route_next,exec_append, exec_append]
    simp only [List.length_append,Nat.zero_add,through]
    rw [exec_congr step (x:=x) (y:=leaf) _ (gap (r+1)) _ (g _ (by omega)),
        exec_congr step (x:=x) (y:=center) _ (inner r) _ (m _ (by omega))]
    rw [ih (fun j hj => g j (by omega)) (fun j hj => m j (by omega))]

end PEqualNP.Outside.L_lib_3122.Routes

namespace PEqualNP.Outside.L_lib_3122

def Reads {V : Type} (d : V) (q : ℕ) (route : List V) (D : (V → V) → Prop) :=
  ∃ (start : Fin q) (step : ℕ → Fin q → V → Fin q) (accept : Fin q → Prop),
    ∀ x, D x ↔ accept ((List.range route.length).foldl
      (fun a j => step j a (x (route.getD j d))) start)

theorem carry_eq {Q : Type} (cx gy : ℕ → Q → Q) (st : Q) (n : ℕ) :
    Rank.carry n cx gy st = Routes.through cx gy st n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Rank.carry, List.finRange_succ_last, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.foldl_map, Fin.val_castSucc, Fin.val_last, Routes.through]
    rw [←ih]
    rfl

theorem lower_generic {V : Type} [Fintype V] [DecidableEq V] (F : Stars.Family V)
    (d : V) (rankFormula : Rank.RankStatement) (b r : ℕ) (hb : 0 < b) (hr : 0 < r)
    (gap inner : ℕ → List V) (g : ∀ j ≤ r, ∀ v ∈ gap j, v ∉ F.C)
    (m : ∀ j < r, ∀ v ∈ inner j, v ∈ F.C)
    (D : (V → V) → Prop) (read : Reads d (2^b+1) (Routes.route gap inner r) D)
    (contains : ∀ x, F.target x → D x) (sound : ∀ x, D x → Function.Injective x) :
    (∑ c ∈ F.C, F.w c) ≤ 2*b*r := by
  classical
  cases r with
  | zero => omega
  | succ s =>
    obtain ⟨start,step,accept,reader⟩ := read
    let cx (x : F.Choice) j := Routes.exec step (F.word x) (Routes.route gap inner j).length (inner j)
    let gy (x : F.Choice) j := Routes.exec step (F.word x)
      ((Routes.route gap inner j).length + (inner j).length) (gap (j+1))
    let init (y : F.Choice) := Routes.exec step (F.word y) 0 (gap 0) start
    let acc (y : F.Choice) q := decide (accept (gy y s q))
    have diag (x y : F.Choice) :
        acc y (cx x s (Rank.carry s (cx x) (gy y) (init y))) = true ↔ x=y := by
      have gxy (j) (hj : j ≤ s+1) (v) (hv : v ∈ gap j) :
          F.splice x y v = F.word y v := if_neg (g j hj v hv)
      have mxy (j) (hj : j < s+1) (v) (hv : v ∈ inner j) :
          F.splice x y v = F.word x v := if_pos (m j hj v hv)
      have split := Routes.split_route step start (F.splice x y) (F.word x) (F.word y)
        gap inner (s+1) gxy mxy
      change Routes.exec step (F.splice x y) 0 _ start =
        gy y s (cx x s (Routes.through (cx x) (gy y) (init y) s)) at split
      simp only [acc,decide_eq_true_eq,carry_eq]
      rw [←split,Routes.exec_posted step _ _ d start,←reader]
      constructor
      · exact fun h => F.splice_injective (sound _ h)
      · rintro rfl
        rw [F.splice_same]
        exact contains _ (F.word_target _)
    have e := Rank.diagonal_bound rankFormula s b hb cx gy init acc diag
    rw [F.choice_card] at e
    by_contra bad
    have high : 2*b*(s+1)+1 ≤ ∑ c ∈ F.C, F.w c := by omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) high
    rw [pow_succ,Nat.mul_comm] at h
    omega

end PEqualNP.Outside.L_lib_3122

namespace PEqualNP.Outside.L_lib_3122.Stream
open Slots

def covers (w : ℕ → ℕ) (i t : ℕ) : Prop := pos w i ≤ t ∧ t < pos w (i+1)

theorem only {w : ℕ → ℕ} {i j t : ℕ} (a : covers w i t) (b : covers w j t) : i = j := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have d := pos_mono w (show i+1 ≤ j by omega); omega
  · have d := pos_mono w (show j+1 ≤ i by omega); omega

theorem pick_index {w : ℕ → ℕ} {t n : ℕ} (ht : t < pos w n) : ∃ i < n, covers w i t := by
  induction n with
  | zero => simp [pos_zero] at ht
  | succ n ih =>
    by_cases h : t < pos w n
    · obtain ⟨i,hi,hd⟩ := ih h
      exact ⟨i,by omega,hd⟩
    · exact ⟨n,by omega,by exact ⟨by omega,ht⟩⟩

noncomputable def data (w : ℕ → ℕ) (n : ℕ) (d : ℕ → ℕ → Bool) (t : ℕ) : Bool := by
  classical
  exact decide (∃ i<n, covers w i t ∧ d i (t-pos w i) = true)

theorem at_index {w : ℕ → ℕ} {i n t : ℕ} (hi : i<n) (ht : covers w i t) (d : ℕ → ℕ → Bool) :
    data w n d t = d i (t-pos w i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [data,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hc,e⟩; rwa [only hc ht] at e
  · exact fun e => ⟨i,hi,ht,e⟩

theorem after_end {w : ℕ → ℕ} {n t : ℕ} (h : pos w n ≤ t) (d : ℕ → ℕ → Bool) :
    data w n d t = false := by
  classical
  apply decide_eq_false
  rintro ⟨i,hi,⟨_,hh⟩,_⟩
  have le := pos_mono w (show i+1 ≤ n by omega)
  omega

theorem eq_iff {w : ℕ → ℕ} {n : ℕ} (a b : ℕ → ℕ → Bool) :
    (∀ t < pos w n, data w n a t = data w n b t) ↔
      ∀ i < n, ∀ j < w i, a i j = b i j := by
  constructor
  · intro h i hi j hj
    let t := pos w i + j
    have hc : covers w i t := by rw [covers,pos_next]; dsimp [t]; omega
    have hn : t < pos w n := lt_of_lt_of_le hc.2 (pos_mono w (by omega))
    have e := h t hn
    rwa [at_index hi hc,at_index hi hc,show t-pos w i=j by dsimp [t];omega] at e
  · intro h t ht
    obtain ⟨i,hi,hc⟩ := pick_index ht
    rw [at_index hi hc,at_index hi hc]
    apply h _ hi
    rcases hc with ⟨hl,hu⟩; rw [pos_next] at hu; omega

theorem inside_chunk {w : ℕ → ℕ} {width j i k : ℕ}
    (lo : upto width j (pos w i) ≤ k) (hi : k < upto width j (pos w (i+1))) :
    covers w i (j*width+k) := by
  unfold upto at lo hi
  exact ⟨by omega,by omega⟩

theorem blocks_iff {w : ℕ → ℕ} {n b r : ℕ} (hb : 0<b) (room : pos w n ≤ r*(2*b))
    (a z : ℕ → ℕ → Bool) :
    (∀ j<r, ∀ k<upto (2*b) j (pos w n),
      data w n a (j*(2*b)+k) = data w n z (j*(2*b)+k)) ↔
      ∀ i<n, ∀ h<w i, a i h = z i h := by
  rw [←eq_iff a z]
  constructor
  · intro h t ht
    let width := 2*b
    have hw : 0<width := by dsimp [width]; omega
    let j := t/width
    let k := t % width
    have hj : j<r := (Nat.div_lt_iff_lt_mul hw).2 (lt_of_lt_of_le ht room)
    have hk : k<width := Nat.mod_lt _ hw
    have eq : j*width+k=t := Nat.div_add_mod' .. 
    have hband : k < upto width j (pos w n) := by unfold upto; omega
    have hh := h j hj k hband
    change data w n a (j*width+k) = data w n z (j*width+k) at hh
    rwa [eq] at hh
  · intro h j _ k hk
    apply h
    unfold upto at hk
    omega

end PEqualNP.Outside.L_lib_3122.Stream

namespace PEqualNP.Outside.L_lib_3122.Stars.Family
open Finset
open PEqualNP.Outside.L_lib_3122
variable {V : Type} [Fintype V] [DecidableEq V] (F : Family V)

def idle (c : F.C) : ↥(F.site c) := ⟨c.val,Finset.mem_insert_self ..⟩

noncomputable def code (c : F.C) : ↥(F.site c) ≃ (Fin (F.w c) → Bool) := by
  classical
  let e : ↥(F.site c) ≃ (Fin (F.w c) → Bool) := Fintype.equivOfCardEq (by simp [F.site_card])
  exact e.trans (Equiv.swap (e (F.idle c)) (fun _ => false))

theorem code_idle (c : F.C) : F.code c (F.idle c) = fun _ => false := by
  classical
  simp [code]

noncomputable def symbol (c : F.C) (v : V) : ↥(F.site c) :=
  if h : v ∈ F.site c then ⟨v,h⟩ else F.idle c

noncomputable def bit (c : F.C) (v : V) (k : ℕ) : Bool :=
  if h : k < F.w c then F.code c (F.symbol c v) ⟨k,h⟩ else false

theorem bit_idle (c : F.C) (k : ℕ) : F.bit c c.val k = false := by
  have eq : F.symbol c c.val = F.idle c := Subtype.ext (by simp [symbol,site,idle])
  simp [bit,eq,F.code_idle]

theorem bit_ext {c : F.C} {u v : V} (hu : u ∈ F.site c) (hv : v ∈ F.site c) :
    (∀ k < F.w c, F.bit c u k = F.bit c v k) ↔ u = v := by
  classical
  constructor
  · intro h
    have eq : F.code c (F.symbol c u) = F.code c (F.symbol c v) := by
      funext k
      simpa [bit,k.isLt] using h k.val k.isLt
    have := congrArg Subtype.val ((F.code c).injective eq)
    simpa [symbol,hu,hv] using this
  · rintro rfl; simp

noncomputable def order : Fin F.C.card ≃ F.C := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
noncomputable def weights (i : ℕ) := if h : i < F.C.card then F.w ((F.order ⟨i,h⟩).val) else 0
noncomputable def index (c : F.C) : ℕ := (F.order.symm c).val

theorem wt (c : F.C) : F.weights (F.index c) = F.w c := by simp [weights,index]

theorem total_weight : Slots.pos F.weights F.C.card = ∑ c ∈ F.C, F.w c := by
  rw [Slots.pos,←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin F.C.card, F.w (F.order i).val := by
      apply Finset.sum_congr rfl
      intro i _; simp [weights,i.isLt]
    _ = ∑ c : F.C, F.w c := F.order.sum_comp (fun c => F.w c.val)
    _ = _ := Finset.sum_attach F.C F.w

noncomputable def digits (select : F.C → V) (i k : ℕ) : Bool :=
  if h : i < F.C.card then F.bit (F.order ⟨i,h⟩) (select (F.order ⟨i,h⟩)) k else false

noncomputable def absolute (select : F.C → V) :=
  Stream.data F.weights F.C.card (F.digits select)

theorem absolute_at {c : F.C} {t : ℕ} (select : F.C → V) (ht : Stream.covers F.weights (F.index c) t) :
    F.absolute select t = F.bit c (select c) (t-Slots.pos F.weights (F.index c)) := by
  unfold absolute
  rw [Stream.at_index (show F.index c < F.C.card from (F.order.symm c).isLt) ht]
  simp [digits,index]

theorem matching_bits (x : V → V) (legal : ∀ c : F.C, x c.val ∈ F.site c) :
    (∀ i < F.C.card, ∀ k < F.weights i, F.digits (fun c => x c.val) i k =
      F.digits (fun c => (F.pick x c).val) i k) ↔
    (∀ c : F.C, x c.val = (F.pick x c).val) := by
  constructor
  · intro h c
    apply (F.bit_ext (legal c) (F.pick x c).property).mp
    intro k hk
    have h' := h (F.index c) (F.order.symm c).isLt k (by simpa [F.wt] using hk)
    have ed (select : F.C → V) : F.digits select (F.index c) k = F.bit c (select c) k := by
      unfold digits
      rw [dif_pos (show F.index c < F.C.card from (F.order.symm c).isLt)]
      change F.bit (F.order (F.order.symm c)) (select (F.order (F.order.symm c))) k = _
      rw [F.order.apply_symm_apply c]
    rw [ed,ed] at h'
    exact h'
  · intro h i hi k _
    simp [digits,hi,h]

end PEqualNP.Outside.L_lib_3122.Stars.Family

namespace PEqualNP.Outside.L_lib_3122
open Register

theorem foldXor {I : Type} [DecidableEq I] {b : ℕ} (vs : List I) (mask : I → Reg b)
    (z : Reg b) (k : Fin b) (nd : vs.Nodup)
    (unique : ∀ u ∈ vs, ∀ v ∈ vs, mask u k = true → mask v k = true → u=v) :
    (vs.foldl (fun a i => LeafScan.plus a (mask i)) z) k = xor (z k) (vs.any (fun i => mask i k)) := by
  induction vs generalizing z with
  | nil => simp
  | cons i vs ih =>
    have uniq (u) (hu : u∈vs) (v) (hv : v∈vs) := unique u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    rw [List.foldl_cons, ih _ nd.tail uniq,List.any_cons]
    by_cases bit : mask i k = true
    · have zt : vs.any (fun a => mask a k) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨v,hv,hb⟩ := List.any_eq_true.mp h
        have e := unique i List.mem_cons_self v (List.mem_cons_of_mem _ hv) bit hb
        exact List.nodup_cons.mp nd |>.1 (e ▸ hv)
      simp [LeafScan.plus,bit,zt]
    · simp_all [LeafScan.plus]

namespace Stars.Family
variable {V : Type} [Fintype V] [DecidableEq V] (F : Stars.Family V)
abbrev Record := (c : F.C) × ↥(F.leaves c.val)

noncomputable def records : List F.Record := (Finset.univ : Finset F.Record).toList

theorem records_length : F.records.length = ∑ c ∈ F.C, (F.leaves c).card := by
  classical
  simp only [records,Finset.length_toList,Finset.card_univ,Fintype.card_sigma,Fintype.card_coe]
  exact Finset.sum_attach F.C (fun c => (F.leaves c).card)

noncomputable def maskBit (s : F.Record) (name : V) (t : ℕ) : Bool := by
  classical
  exact if name = s.1.val ∧ Stream.covers F.weights (F.index s.1) t then
    F.bit s.1 s.2.val (t-Slots.pos F.weights (F.index s.1)) else false

theorem mask_true {s : F.Record} {x : V → V} {t : ℕ} :
    F.maskBit s (x s.2.val) t = true ↔ x s.2.val = s.1.val ∧
      Stream.covers F.weights (F.index s.1) t ∧
      F.bit s.1 s.2.val (t-Slots.pos F.weights (F.index s.1)) = true := by
  classical
  unfold maskBit
  split_ifs <;> aesop

theorem mask_unique {x : V → V} (lg : ∀ c, F.leafGood x c) (t : ℕ) (u v : F.Record)
    (hu : F.maskBit u (x u.2.val) t = true) (hv : F.maskBit v (x v.2.val) t = true) : u=v := by
  obtain ⟨c,lc⟩ := u; obtain ⟨d,ld⟩ := v
  obtain ⟨hcu,hi,_⟩ := F.mask_true.mp hu
  obtain ⟨hdv,hj,_⟩ := F.mask_true.mp hv
  have e : F.index c = F.index d := Stream.only hi hj
  have he : c=d := F.order.symm.injective (Fin.ext e)
  subst d
  have hl : lc = ld := Subtype.ext ((lg c).2 _ lc.property _ ld.property hcu hdv)
  subst ld; rfl

theorem any_mask {x : V → V} (lg : ∀ c, F.leafGood x c) (t : ℕ) :
    F.records.any (fun s => F.maskBit s (x s.2.val) t) =
      F.absolute (fun c => (F.pick x c).val) t := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨c,v⟩,_,hh⟩
    obtain ⟨claim,hc,bit⟩ := F.mask_true.mp hh
    rw [F.absolute_at _ hc, (F.pick_eq (lg c) v.property).2 claim]
    exact bit
  · intro h
    by_cases he : t < Slots.pos F.weights F.C.card
    · obtain ⟨i,hi,hc⟩ := Stream.pick_index he
      let c : F.C := F.order ⟨i,hi⟩
      have idx : F.index c=i := by simp [index,c]
      have co : Stream.covers F.weights (F.index c) t := idx ▸ hc
      rw [F.absolute_at _ co] at h
      rcases Finset.mem_insert.mp (F.pick x c).property with eq | hl
      · rw [eq,F.bit_idle] at h; contradiction
      · let v : ↥(F.leaves c.val) := ⟨(F.pick x c).val,hl⟩
        refine ⟨⟨c,v⟩,by simp [records], F.mask_true.mpr ⟨?_,co,h⟩⟩
        exact (F.pick_eq (lg c) hl).1 rfl
    · have after := Stream.after_end (Nat.le_of_not_gt he) (F.digits (fun c => (F.pick x c).val))
      have bad : true = false := h.symm.trans after
      cases bad

noncomputable def load {b : ℕ} (ts : Fin b → ℕ) : List (Program.Op V (State b)) :=
  Program.scan F.records (fun s => s.2.val)
    (fun s z name => z.map (fun a => LeafScan.plus a (fun k => F.maskBit s name (ts k))))

theorem load_trace {b : ℕ} (ts : Fin b → ℕ) : Program.Trace (F.load ts) = F.records.map (fun s => s.2.val) :=
  Program.trace_scan .. 

theorem load_exec {b : ℕ} (ts : Fin b → ℕ) (x : V → V) (lg : ∀ c, F.leafGood x c) (s : State b) :
    Program.Exec x (F.load ts) s = s.map (fun a => LeafScan.plus a
      (fun k => F.absolute (fun c => (F.pick x c).val) (ts k))) := by
  classical
  let masks (v : F.Record) (k : Fin b) := F.maskBit v (x v.2.val) (ts k)
  rw [load,Program.exec_scan]
  have lift (vs : List F.Record) (z : State b) :
      vs.foldl (fun u v => u.map (fun a => LeafScan.plus a (masks v))) z =
        z.map (fun a => vs.foldl (fun u v => LeafScan.plus u (masks v)) a) := by
    induction vs generalizing z with
    | nil => cases z <;> rfl
    | cons v vs ih => simp [List.foldl_cons,ih,Option.map_map,Function.comp_def]
  change F.records.foldl (fun u v => u.map (fun a => LeafScan.plus a (masks v))) s = _
  rw [lift]
  cases s with
  | none => rfl
  | some a =>
    apply congrArg some
    funext k
    change (F.records.foldl (fun u v => LeafScan.plus u (masks v)) a) k = _
    rw [foldXor F.records masks a k (Finset.nodup_toList _) (fun u _ v _ => F.mask_unique lg (ts k) u v)]
    exact congrArg (xor (a k)) (F.any_mask lg (ts k))

end Stars.Family
end PEqualNP.Outside.L_lib_3122

namespace PEqualNP.Outside.L_lib_3122.Stars.Family
open PEqualNP.Outside.L_lib_3122
open Register Slots
variable {V : Type} [Fintype V] [DecidableEq V] (F : Family V)
open scoped Classical

noncomputable def bound (b j i : ℕ) := upto (2*b) j (pos F.weights i)
noncomputable def seenData (x : V → V) (b j k : ℕ) :=
  F.absolute (fun c => x c.val) (j*(2*b)+k)

def legalAt (x : V → V) (i : ℕ) := ∀ hi : i < F.C.card,
  x (F.order ⟨i,hi⟩).val ∈ F.site (F.order ⟨i,hi⟩)

noncomputable def centerUnit (b j i : ℕ) : List (Program.Op V (State b)) := by
  classical
  exact if h : i<F.C.card then
    let c := F.order ⟨i,h⟩
    [Program.Op.read c.val (fun s name => if name ∈ F.site c then
        process (F.bound b j i) (F.bound b j (i+1))
          (fun k => F.bit c name (j*(2*b)+k-pos F.weights i)) s else none)]
  else []

noncomputable def middle (r b j n : ℕ) :=
  (visits F.weights r (2*b) n j).flatMap (F.centerUnit b j)

def checks (r b j n : ℕ) (x : V → V) : Prop :=
  ∀ i<n, visit F.weights r (2*b) i j → F.legalAt x i

theorem check_next (r b j n : ℕ) (x : V → V) :
    F.checks r b j (n+1) x ↔ F.checks r b j n x ∧
      (visit F.weights r (2*b) n j → F.legalAt x n) := by
  unfold checks
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h _ (by omega)⟩
  · rintro ⟨h,k⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
    · exact h i e
    · exact k

theorem bound_mono (b j : ℕ) : Monotone (F.bound b j) := by
  intro i k h
  exact min_le_min_left _ (Nat.sub_le_sub_right (pos_mono F.weights h) _)

theorem centerUnit_exec {b j i : ℕ} (hi : i<F.C.card) (x : V → V) (s : State b) :
    Program.Exec x (F.centerUnit b j i) s =
      if F.legalAt x i then process (F.bound b j i) (F.bound b j (i+1)) (F.seenData x b j) s else none := by
  classical
  let c := F.order ⟨i,hi⟩
  have e : F.index c=i := by simp [index,c]
  have hl : F.legalAt x i ↔ x c.val ∈ F.site c := ⟨fun h => h hi,fun h _ => h⟩
  unfold centerUnit
  rw [dif_pos hi,Program.execRead]
  change (if x c.val ∈ F.site c then _ else none) = _
  by_cases hx : F.legalAt x i
  · rw [if_pos hx,if_pos (hl.mp hx)]
    apply process_local
    intro k lo up
    have co := Stream.inside_chunk lo up
    change Stream.covers F.weights i (j*(2*b)+k) at co
    unfold seenData
    rw [F.absolute_at _ (show Stream.covers F.weights (F.index c) _ from e ▸ co),e]
  · rw [if_neg hx,if_neg (fun h => hx (hl.mpr h))]

theorem middle_exec (r b j n : ℕ) (hb : 0<b) (hj : j<r) (hn : n ≤ F.C.card)
    (x : V → V) (s : State b) :
    Program.Exec x (F.middle r b j n) s =
      if F.checks r b j n x then process 0 (F.bound b j n) (F.seenData x b j) s else none := by
  classical
  induction n with
  | zero =>
    have h : F.checks r b j 0 x := by intro i hi; omega
    simp [middle,visits,Program.Exec,bound,upto,pos_zero,h,process_nil]
  | succ n ih =>
    have hi : n < F.C.card := by omega
    have lo := F.bound_mono b j (Nat.le_succ n)
    change F.bound b j n ≤ F.bound b j (n+1) at lo
    have recur := ih (by omega)
    have eq : F.middle r b j (n+1) = F.middle r b j n ++
        (if visit F.weights r (2*b) n j then F.centerUnit b j n else []) := by
      by_cases h : visit F.weights r (2*b) n j <;>
        simp [middle,visits,List.range_succ,List.filter_append,List.flatMap_append,h]
    rw [eq,Program.execAppend,recur]
    by_cases v : visit F.weights r (2*b) n j
    · rw [if_pos v, F.centerUnit_exec hi]
      by_cases prev : F.checks r b j n x <;> by_cases ok : F.legalAt x n
      · have next := (F.check_next r b j n x).2 ⟨prev,fun _ => ok⟩
        rw [if_pos ok,if_pos prev,if_pos next,process_join (Nat.zero_le _) lo]
      · have next : ¬F.checks r b j (n+1) x := fun h => ok (((F.check_next r b j n x).1 h).2 v)
        simp [ok,next]
      · have next : ¬F.checks r b j (n+1) x := fun h => prev ((F.check_next r b j n x).1 h).1
        simp [ok,prev,next,process_none]
      · have next : ¬F.checks r b j (n+1) x := fun h => prev ((F.check_next r b j n x).1 h).1
        simp [ok,next]
    · rw [if_neg v]
      have equal : F.bound b j (n+1) = F.bound b j n := by
        by_contra e
        apply v
        apply visit_of_bits F.weights _ _ _ _ (by omega) hj
        change 0 < F.bound b j (n+1) - F.bound b j n
        omega
      have eqcheck : F.checks r b j (n+1) x ↔ F.checks r b j n x := by simp [F.check_next,v]
      simp [Program.Exec,equal,eqcheck]

theorem traceUnit {b j i : ℕ} (hi : i<F.C.card) :
    Program.Trace (F.centerUnit b j i) = [(F.order ⟨i,hi⟩).val] := by
  classical
  simp [centerUnit,hi,Program.Trace]

end PEqualNP.Outside.L_lib_3122.Stars.Family

namespace PEqualNP.Outside.L_lib_3122.Stars.Family
open Finset Program LeafScan Register
variable {V : Type} [Fintype V] [DecidableEq V] (F : Family V)
private noncomputable def pool (j : Option F.C) : Finset V := by
  classical exact F.Cᶜ.filter (fun v => F.owner v=j)
private theorem mem_pool (j : Option F.C) (v : V) : v∈pool F j ↔ v∉F.C ∧ F.owner v=j := by
  classical simp [pool]
private theorem pool_some (c : F.C) : pool F (some c)=F.leaves c.val := by
  ext v
  rw [mem_pool,F.owner_some]
  exact ⟨And.right,fun h => ⟨F.leaf_out h,h⟩⟩
private def classTag (j : Option F.C) (v u : V) : Option Bool :=
  match j with
  | none => if u=v then some false else none
  | some c => tag c.val v u
private def groupOK (j : Option F.C) (x : V→V) := match j with
  | none => ∀ v,F.padding v → x v=v
  | some c => F.leafGood x c
private theorem accept_group (j : Option F.C) (x : V→V) :
    (clean (fun v => classTag F j v (x v)) (pool F j).toList ∧
        (claims (fun v => classTag F j v (x v)) (pool F j).toList).length≤1) ↔ groupOK F j x := by
  classical
  cases j with
  | none =>
    have zero : claims (fun v => classTag F none v (x v)) (pool F none).toList=[] := by
      simp [claims,classTag]
    rw [zero]
    simp only [List.length_nil,Nat.zero_le,and_true,clean,Finset.mem_toList,mem_pool,groupOK,padding,classTag]
    constructor <;> intro h v hv
    · by_contra bad; simpa [bad] using h v hv
    · simp [h v hv]
  | some c =>
    rw [pool_some]
    let tags := fun v => tag c.val v (x v)
    let A := F.leaves c.val
    change (clean tags A.toList ∧ (claims tags A.toList).length≤1) ↔ _
    have eq (v : V) (hv : v∈A) : tags v=some true ↔ x v=c.val :=
      tag_claim _ _ _ (fun e => F.leaf_out hv (e ▸ c.property))
    have same : (claims tags A.toList).toFinset=A.filter (fun v => x v=c.val) := by
      ext v
      simp only [claims,List.mem_toFinset,List.mem_filter,Finset.mem_toList,decide_eq_true_eq,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,(eq v h.1).mp h.2⟩, fun h => ⟨h.1,(eq v h.1).mpr h.2⟩⟩
    have nd : (claims tags A.toList).Nodup := A.nodup_toList.filter _
    rw [←List.toFinset_card_of_nodup nd,same,card_le_one]
    simp only [clean,tags,Finset.mem_toList,tag_ok,mem_filter,groupOK,leafGood,A]
    grind

private def embedScreen {b : Nat} (s : Screen) : State b := s.map (fun a _ => a)
private def decodeScreen {b : Nat} (hb : 0<b) (s : State b) : Screen := s.map (fun a => a ⟨0,hb⟩)
private theorem decode_embed {b : Nat} (hb : 0<b) (a : Screen) : decodeScreen hb (embedScreen a)=a := by cases a <;> rfl
private noncomputable def groupOps {b : Nat} (hb : 0<b) (j : Option F.C) : List (Op V (State b)) :=
  scan (pool F j).toList id (fun v s u => embedScreen (screenStep (decodeScreen hb s) (classTag F j v u)))
    ++ [.changeState (fun s => s.map (fun _ _ => false))]
private theorem trace_group {b} (hb : 0<b) (j : Option F.C) : Trace (groupOps F hb j)=(pool F j).toList := by
  simp [groupOps,traceAppend,trace_scan,traceTick]
private theorem exec_group {b} (hb : 0<b) (j : Option F.C) (x : V→V) (a : Screen) :
    Exec x (groupOps F hb j) (embedScreen a) =
    ((pool F j).toList.foldl (fun s v => screenStep s (classTag F j v (x v))) a).map (fun _ _ => false) := by
  unfold groupOps
  rw [execAppend,exec_scan,execTick]
  have lift (l : List V) (s : Screen) :
      l.foldl (fun z v => embedScreen (screenStep (decodeScreen hb z) (classTag F j v (x (id v))))) (embedScreen s)
       =embedScreen (l.foldl (fun z v => screenStep z (classTag F j v (x v))) s) := by
    induction l generalizing s with
    | nil => rfl
    | cons u l ih => simp only [List.foldl_cons,decode_embed,id_eq]; apply ih
  rw [lift]
  cases (pool F j).toList.foldl (fun z v => screenStep z (classTag F j v (x v))) a <;> rfl

noncomputable def preliminary {b} (hb : 0<b) : List (Op V (State b)) :=
  (univ : Finset (Option F.C)).toList.flatMap (groupOps F hb)

theorem preliminary_exec {b} (hb : 0<b) (x : V→V) :
    Exec x (F.preliminary hb) (some (fun _ => false)) =
    @ite _ ((∀ c,F.leafGood x c) ∧ ∀ v,F.padding v → x v=v) (Classical.propDecidable _)
      (some (fun _ => false)) none := by
  classical
  have dead (j) : Exec x (groupOps F hb j) none=none := by
    change Exec x _ (embedScreen none)=_
    rw [exec_group]
    have h (l : List V) : l.foldl (fun s v => screenStep s (classTag F j v (x v))) none=none := by
      induction l with | nil => rfl | cons u l ih => exact ih
    rw [h];rfl
  have one (j) : Exec x (groupOps F hb j) (some (fun _ => false))=
      (if groupOK F j x then some (fun _ => false) else none) := by
    change Exec x _ (embedScreen (some false))=_
    rw [exec_group,screen_fold]
    by_cases h : groupOK F j x
    · have ok := (accept_group F j x).mpr h; simp [ok.1,ok.2,h]
    · have bad := mt (accept_group F j x).mp h; simp [bad,h]
  have failure (l : List (Option F.C)) : Exec x (l.flatMap (groupOps F hb)) none=none := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons,execAppend,dead,ih]
  have allok (l : List (Option F.C)) : Exec x (l.flatMap (groupOps F hb)) (some (fun _ => false)) =
      (if ∀ j∈l,groupOK F j x then some (fun _ => false) else none) := by
    induction l with
    | nil => simp [Exec]
    | cons j l ih =>
      rw [List.flatMap_cons,execAppend,one]
      by_cases h : groupOK F j x
      · simp [h,ih]
      · simp [h,failure]
  have h : (∀ j∈(univ : Finset (Option F.C)).toList,groupOK F j x) ↔
      ((∀ c,F.leafGood x c) ∧ ∀ v,F.padding v → x v=v) := by
    simp only [Finset.mem_toList,Finset.mem_univ,forall_true_left]
    exact ⟨fun f => ⟨fun c => f (some c),f none⟩,fun ⟨a,b⟩ j => by cases j with | none => exact b | some c => exact a c⟩
  rw [preliminary,allok]
  by_cases ok : (∀ c,F.leafGood x c) ∧ ∀ v,F.padding v → x v=v
  · rw [if_pos (h.mpr ok),if_pos ok]
  · rw [if_neg (fun z => ok (h.mp z)),if_neg ok]

theorem preliminary_trace {b} (hb : 0<b) :
    (∀ v, v∈Trace (F.preliminary hb) ↔ v∉F.C) ∧
    (Trace (F.preliminary hb)).length=Fintype.card V-F.C.card := by
  classical
  unfold preliminary
  rw [trace_flat]
  simp_rw [trace_group]
  constructor
  · intro v
    simp only [List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,mem_pool]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨F.owner v,h,rfl⟩⟩
  · have sz (l : List (Option F.C)) : (l.flatMap (fun j => (pool F j).toList)).length =
        (l.map (fun j => (pool F j).card)).sum := by
      induction l with
      | nil => rfl
      | cons j l ih => simp [ih]
    rw [sz,Finset.sum_map_toList]
    have eq : #F.Cᶜ = ∑ j : Option F.C,(pool F j).card :=
      card_eq_sum_card_fiberwise (f:=F.owner) (s:=F.Cᶜ) (t:=univ) (fun _ _ => mem_univ _)
    rw [←eq,card_compl]
end PEqualNP.Outside.L_lib_3122.Stars.Family

namespace PEqualNP.Outside.L_lib_3122.Stars.Family
open PEqualNP.Outside.L_lib_3122
open Register
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (F : Family V)

def fresh {b : ℕ} : State b := some (fun _ => false)

noncomputable def finish {b : ℕ} (hi : ℕ) (s : State b) : State b :=
  match s with
  | none => none
  | some a => if trim hi a = (fun _ => false) then fresh else none

theorem finish_plus {b hi : ℕ} (ex : ℕ → Bool) (s : State b) :
    finish hi (s.map (fun a => LeafScan.plus a (fun i => ex (b+i.val)))) =
      if post hi ex s then fresh else none := by
  classical
  cases s with
  | none => simp [finish,post]
  | some a =>
    have e : trim hi (LeafScan.plus a (fun i => ex (b+i.val))) = (fun _ => false) ↔
        trim hi a = trim hi (fun i => ex (b+i.val)) := by
      constructor <;> intro h <;> funext i <;> have v := congrFun h i <;>
        by_cases t : b+i.val < hi <;> cases ha : a i <;> cases he : ex (b+i.val) <;>
          simp_all [trim,LeafScan.plus]
    simp [finish,post,e]

noncomputable def expData (x : V → V) (b j k : ℕ) :=
  F.absolute (fun c => (F.pick x c).val) (j*(2*b)+k)

noncomputable def pre (b j : ℕ) : List (Program.Op V (State b)) :=
  F.load (fun i => j*(2*b)+i.val)

noncomputable def postOps (b j : ℕ) : List (Program.Op V (State b)) :=
  F.load (fun i => j*(2*b)+(b+i.val)) ++ [Program.Op.changeState (finish (F.bound b j F.C.card))]

noncomputable def oneRound (r b j : ℕ) : List (Program.Op V (State b)) :=
  F.pre b j ++ (F.middle r b j F.C.card ++ F.postOps b j)

def blockOK (r b j : ℕ) (x : V → V) : Prop :=
  F.checks r b j F.C.card x ∧
  ∀ k < F.bound b j F.C.card, F.seenData x b j k = F.expData x b j k

theorem post_exec (b j : ℕ) (x : V → V) (lg : ∀ c,F.leafGood x c) (s : State b) :
    Program.Exec x (F.postOps b j) s =
      if post (F.bound b j F.C.card) (F.expData x b j) s then fresh else none := by
  unfold postOps
  rw [Program.execAppend,F.load_exec _ x lg,Program.execTick]
  exact finish_plus (F.expData x b j) s

theorem round_exec (b r j : ℕ) (hb : 0<b) (hj : j<r)
    (x : V → V) (lg : ∀ c,F.leafGood x c) :
    Program.Exec x (F.oneRound r b j) fresh = if F.blockOK r b j x then fresh else none := by
  classical
  unfold oneRound pre
  rw [Program.execAppend,F.load_exec _ x lg,Program.execAppend,F.middle_exec r b j _ hb hj le_rfl,
      F.post_exec _ _ x lg]
  change (if post _ (F.expData x b j) (if F.checks r b j F.C.card x then process 0 _ _
    (some (LeafScan.plus (fun _ => false) (fun i : Fin b => F.expData x b j i.val))) else none)
    then fresh else none) = _
  rw [LeafScan.load_fresh]
  by_cases h : F.checks r b j F.C.card x
  · rw [if_pos h,checkBlock b (F.bound b j F.C.card) (min_le_left ..) (F.expData x b j) (F.seenData x b j)]
    simp [blockOK,h]
  · simp [h,post,blockOK]

theorem load_dead {b : ℕ} (ts : Fin b → ℕ) (x : V → V) : Program.Exec x (F.load ts) none = none := by
  rw [load,Program.exec_scan]
  generalize F.records = rs
  induction rs with
  | nil => rfl
  | cons s rs ih => exact ih

theorem round_dead (b r j : ℕ) (hb : 0<b) (hj : j<r)
    (x : V → V) : Program.Exec x (F.oneRound r b j) none = none := by
  classical
  unfold oneRound pre postOps
  rw [Program.execAppend,F.load_dead,Program.execAppend,F.middle_exec r b j _ hb hj le_rfl]
  simp only [process_none,ite_self]
  rw [Program.execAppend,F.load_dead,Program.execTick]
  rfl

theorem all_blocks (r b : ℕ) (hb : 0<b) (hr : 0<r) (room : Slots.pos F.weights F.C.card ≤ r*(2*b))
    (x : V → V) :
    (∀ j<r,F.blockOK r b j x) ↔ ∀ c : F.C, x c.val = (F.pick x c).val := by
  constructor
  · intro h
    have leg (c : F.C) : x c.val ∈ F.site c := by
      let i := F.index c
      have hi : i < F.C.card := (F.order.symm c).isLt
      obtain ⟨j,hj,vis⟩ := Slots.coverage F.weights (width:=2*b) hr hi
      have vv : Slots.visit F.weights r (2*b) i j := by simpa [Slots.visits,hi] using vis
      have yes := (h j hj).1 i hi vv hi
      change x (F.order (F.order.symm c)).val ∈ F.site (F.order (F.order.symm c)) at yes
      rwa [F.order.apply_symm_apply] at yes
    apply (F.matching_bits x leg).1
    exact (Stream.blocks_iff hb room _ _).1 (fun j hj => (h j hj).2)
  · intro h j hj
    have leg (c : F.C) : x c.val ∈ F.site c := h c ▸ (F.pick x c).property
    constructor
    · exact fun i _ _ hi => leg (F.order ⟨i,hi⟩)
    · exact (Stream.blocks_iff hb room _ _).2 ((F.matching_bits x leg).2 h) j hj

end PEqualNP.Outside.L_lib_3122.Stars.Family

namespace PEqualNP.Outside.L_lib_3122.Stars.Family
open PEqualNP.Outside.L_lib_3122
open Register Slots
variable {V : Type} [Fintype V] [DecidableEq V] (F : Family V)

theorem trace_member (r b j : ℕ) (v : V) :
    v ∈ Program.Trace (F.middle r b j F.C.card) ↔
      ∃ i : Fin F.C.card, i.val ∈ visits F.weights r (2*b) F.C.card j ∧ v = (F.order i).val := by
  classical
  rw [middle,Program.trace_flat,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hv⟩
    have lt : i < F.C.card := List.mem_range.mp (List.mem_filter.mp hi).1
    refine ⟨⟨i,lt⟩,hi,?_⟩
    simpa [F.traceUnit lt] using hv
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.val,hi,by simp [F.traceUnit i.isLt]⟩

theorem trace_length (r b j : ℕ) :
    (Program.Trace (F.middle r b j F.C.card)).length =
      (visits F.weights r (2*b) F.C.card j).length := by
  classical
  rw [middle,Program.trace_flat]
  generalize he : visits F.weights r (2*b) F.C.card j = vs
  have bound : ∀ i∈vs,i<F.C.card := by
    intro i hi; rw [←he] at hi; exact List.mem_range.mp (List.mem_filter.mp hi).1
  clear he
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    have lt := bound i List.mem_cons_self
    simp [List.flatMap_cons,F.traceUnit lt,ih (fun j hj => bound _ (List.mem_cons_of_mem _ hj))]

theorem middle_coverage (r b : ℕ) (hr : 0<r) {v : V} (hc : v ∈ F.C) :
    v ∈ (List.range r).flatMap (fun j => Program.Trace (F.middle r b j F.C.card)) := by
  let c : F.C := ⟨v,hc⟩
  let i := F.order.symm c
  obtain ⟨j,hj,hit⟩ := coverage F.weights (width:=2*b) hr i.isLt
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_range.mpr hj,(F.trace_member _ _ _ _).2
    ⟨i,hit,by change c.val = (F.order (F.order.symm c)).val; rw [F.order.apply_symm_apply]⟩⟩

theorem load_out {b : ℕ} (ts : Fin b → ℕ) (v : V) (hv : v ∈ Program.Trace (F.load ts)) : v ∉ F.C := by
  rw [F.load_trace] at hv
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
  exact F.leaf_out s.2.property

theorem load_length {b : ℕ} (ts : Fin b → ℕ) :
    (Program.Trace (F.load ts)).length = ∑ c ∈ F.C, (F.leaves c).card := by
  rw [F.load_trace,List.length_map,F.records_length]

end PEqualNP.Outside.L_lib_3122.Stars.Family

namespace PEqualNP.Outside.L_lib_3122.Layout

def gap {A : Type} (r : ℕ) (init : List A) (lo hi : ℕ→List A) : ℕ→List A
  | 0 => init ++ (if 0<r then lo 0 else [])
  | i+1 => hi i ++ (if i+1<r then lo (i+1) else [])

theorem weave {A : Type} (r : ℕ) (init : List A) (lo mid hi : ℕ→List A) (j : ℕ) (hj : j≤r) :
    Routes.route (gap r init lo hi) mid j = init ++
      ((List.range j).flatMap (fun k => lo k ++ (mid k ++ hi k)) ++ (if j<r then lo j else [])) := by
  induction j with
  | zero => simp [Routes.route,Routes.before,gap]
  | succ j ih =>
    have lt : j<r := by omega
    rw [Routes.route_next,ih (by omega),if_pos lt]
    simp [gap,List.range_succ,List.flatMap_append,List.append_assoc]

theorem list_sum (v : ℕ→ℕ) (r : ℕ) :
    ((List.range r).map v).sum = ∑ i ∈ Finset.range r, v i := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem flat_length {A : Type} (v : ℕ→List A) (r : ℕ) :
    ((List.range r).flatMap v).length = ∑ i ∈ Finset.range r, (v i).length := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ,Finset.sum_range_succ,ih]

end PEqualNP.Outside.L_lib_3122.Layout

namespace PEqualNP.Outside.L_lib_3122.Stars.Family
open PEqualNP.Outside.L_lib_3122
open Register Program
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (F : Family V)

noncomputable def rounds (r b n : ℕ) := (List.range n).flatMap (F.oneRound r b)

theorem rounds_dead (r b n : ℕ) (hb : 0<b) (hn : n≤r) (x : V→V) :
    Exec x (F.rounds r b n) none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : F.rounds r b (n+1) = F.rounds r b n ++ F.oneRound r b n := by
      simp [rounds,List.range_succ]
    rw [e,execAppend,ih (by omega),F.round_dead b r n hb (by omega)]

theorem rounds_live (r b n : ℕ) (hb : 0<b) (hn : n≤r) (x : V→V) (lg : ∀ c,F.leafGood x c) :
    Exec x (F.rounds r b n) fresh = if (∀ j<n,F.blockOK r b j x) then fresh else none := by
  classical
  induction n with
  | zero => simp [rounds,Exec]
  | succ n ih =>
    have e : F.rounds r b (n+1) = F.rounds r b n ++ F.oneRound r b n := by simp [rounds,List.range_succ]
    rw [e,execAppend,ih (by omega)]
    have inc : (∀ j<n+1,F.blockOK r b j x) ↔ (∀ j<n,F.blockOK r b j x) ∧ F.blockOK r b n x := by
      constructor
      · exact fun h => ⟨fun j hj => h j (by omega),h n (by omega)⟩
      · rintro ⟨h,f⟩ j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
        · exact h j h'
        · exact f
    by_cases p : ∀ j<n,F.blockOK r b j x
    · rw [if_pos p,F.round_exec b r n hb (by omega) x lg]
      by_cases ok : F.blockOK r b n x
      · rw [if_pos ok,if_pos (inc.mpr ⟨p,ok⟩)]
      · rw [if_neg ok,if_neg (fun z => ok (inc.mp z).2)]
    · rw [if_neg p,F.round_dead b r n hb (by omega)]
      rw [if_neg (fun z => p (inc.mp z).1)]

noncomputable def allOps (r b : ℕ) (hb : 0<b) := F.preliminary hb ++ F.rounds r b r

theorem all_reads (d : V) (r b : ℕ) (hr : 0<r) (hb : 0<b)
    (room : (∑ c∈F.C,F.w c) ≤ 2*b*r) :
    Reads d (2^b+1) (Trace (F.allOps r b hb)) F.target := by
  classical
  have room' : Slots.pos F.weights F.C.card ≤ r*(2*b) := by rwa [F.total_weight,Nat.mul_comm r]
  let eqv := Fintype.equivFinOfCardEq (state_card b)
  have reader := Program.reads (F.allOps r b hb) fresh (fun s => s ≠ none) eqv d
  obtain ⟨start,st,acc,reads⟩ := reader
  refine ⟨start,st,acc,fun x => Iff.trans ?_ (reads x)⟩
  unfold allOps
  rw [execAppend,F.target_iff x]
  change _ ↔ Exec x _ (Exec x (F.preliminary hb) (some (fun _ => false))) ≠ none
  rw [F.preliminary_exec hb x]
  by_cases valid : (∀ c,F.leafGood x c) ∧ ∀ v,F.padding v → x v=v
  · rw [if_pos valid]
    change _ ↔ Exec x (F.rounds r b r) fresh ≠ none
    rw [F.rounds_live r b r hb le_rfl x valid.1]
    have all := F.all_blocks r b hb hr room' x
    by_cases matchAll : ∀ c : F.C,x c.val = (F.pick x c).val
    · rw [if_pos (all.mpr matchAll)]
      exact ⟨fun _ => by simp [fresh],fun _ => ⟨valid.1,valid.2,matchAll⟩⟩
    · rw [if_neg (fun h => matchAll (all.mp h))]
      exact ⟨fun h => (matchAll h.2.2).elim,fun h => (h rfl).elim⟩
  · rw [if_neg valid, F.rounds_dead r b r hb le_rfl]
    exact ⟨fun h => (valid ⟨h.1,h.2.1⟩).elim,fun h => (h rfl).elim⟩

noncomputable def postedGaps (r b : ℕ) (hb : 0<b) : ℕ→List V :=
  Layout.gap r (Trace (F.preliminary hb)) (fun j => Trace (F.pre b j)) (fun j => Trace (F.postOps b j))

noncomputable def postedInner (r b : ℕ) (j : ℕ) : List V := Trace (F.middle r b j F.C.card)

theorem posted_route (r b : ℕ) (hb : 0<b) :
    Routes.route (F.postedGaps r b hb) (F.postedInner r b) r = Trace (F.allOps r b hb) := by
  unfold postedGaps postedInner allOps rounds
  rw [Layout.weave _ _ _ _ _ _ le_rfl,traceAppend,trace_flat]
  simp [oneRound,traceAppend]

theorem upper (d : V) (r b : ℕ) (hr : 0<r) (hb : 0<b) (room : (∑ c∈F.C,F.w c) ≤ 2*b*r) :
    ∃ gap inner : ℕ→List V,
      ((∀ j≤r,∀ v∈gap j,v∉F.C) ∧ (∀ j<r,∀ v∈inner j,v∈F.C)) ∧
      Reads d (2^b+1) (Routes.route gap inner r) F.target ∧
      (∀ v∈F.C,v∈(List.range r).flatMap inner) ∧
      ((List.range r).flatMap inner).length ≤ F.C.card+(r-1) ∧
      (Routes.route gap inner r).length ≤ Fintype.card V+2*r*(∑ c∈F.C,(F.leaves c).card)+(r-1) := by
  classical
  let L := ∑ c∈F.C,(F.leaves c).card
  have po (j v) (hv : v∈Trace (F.postOps b j)) : v∉F.C := by
    apply F.load_out (fun i : Fin b => j*(2*b)+(b+i.val)) v
    simpa [postOps,traceAppend,traceTick] using hv
  have pe (j v) (hv : v∈Trace (F.pre b j)) : v∉F.C := F.load_out _ v hv
  have sl := Slots.total_visits F.weights (width:=2*b) hr F.C.card
  have midLen : ((List.range r).flatMap (F.postedInner r b)).length ≤ F.C.card+(r-1) := by
    simpa only [Layout.flat_length,postedInner,F.trace_length] using sl
  refine ⟨F.postedGaps r b hb,F.postedInner r b,⟨?_,?_⟩,?_,?_,midLen,?_⟩
  · intro j hj v hv
    cases j with
    | zero =>
      simp [postedGaps,Layout.gap,hr] at hv
      exact hv.elim ((F.preliminary_trace hb).1 v).mp (pe 0 v)
    | succ j =>
      by_cases lt : j+1<r
      · simp [postedGaps,Layout.gap,lt] at hv
        exact hv.elim (po j v) (pe _ v)
      · exact po j v (by simpa [postedGaps,Layout.gap,lt] using hv)
  · intro j _ v hv
    obtain ⟨i,_,he⟩ := (F.trace_member r b j v).mp hv
    exact he ▸ (F.order i).property
  · rw [F.posted_route]
    exact F.all_reads d r b hr hb room
  · exact fun _ hv => F.middle_coverage r b hr hv
  · rw [F.posted_route,allOps,traceAppend,List.length_append, (F.preliminary_trace hb).2,
      rounds,trace_flat,Layout.flat_length]
    have length (j : ℕ) : (Trace (F.oneRound r b j)).length =
        L+(Slots.visits F.weights r (2*b) F.C.card j).length + L := by
      simp [oneRound,pre,postOps,traceAppend,traceTick,F.load_length,F.trace_length,L,Nat.add_assoc]
    simp_rw [length]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
    have bound : F.C.card ≤ Fintype.card V := Finset.card_le_univ _
    change Fintype.card V-F.C.card+(r*L+_+r*L) ≤ Fintype.card V+2*r*L+(r-1)
    rw [show 2*r*L=r*L+r*L by ring]
    omega

end PEqualNP.Outside.L_lib_3122.Stars.Family

namespace PEqualNP.Outside.L_lib_3122
theorem finish_with_upper (rankFormula : Rank.RankStatement) (upperProof : ∀ {V : Type} [Fintype V] [DecidableEq V] (F : Stars.Family V) (d : V) (r b : ℕ) (hr : 0<r) (hb : 0<b) (room : (∑ c∈F.C,F.w c) ≤ 2*b*r),
    ∃ gap inner : ℕ→List V,
      ((∀ j≤r,∀ v∈gap j,v∉F.C) ∧ (∀ j<r,∀ v∈inner j,v∈F.C)) ∧
      Reads d (2^b+1) (Routes.route gap inner r) F.target ∧
      (∀ v∈F.C,v∈(List.range r).flatMap inner) ∧
      ((List.range r).flatMap inner).length ≤ F.C.card+(r-1) ∧
      (Routes.route gap inner r).length ≤ Fintype.card V+2*r*(∑ c∈F.C,(F.leaves c).card)+(r-1)) : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reads := fun (q : Nat) (route : List V) (D : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, D x ↔ reject ((List.range route.length).foldl
        (fun a j => stepAt j a (x (route.getD j 0))) start)
  ∀ (C : Finset V) (leaves : V → Finset V) (w : V → Nat),
    (∀ v ∈ C, Disjoint C (leaves v) ∧ (leaves v).card + 1 = 2^(w v)) →
    (∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u)) →
    let E := fun i j : V => (i ∈ C ∧ j ∈ leaves i) ∨ (j ∈ C ∧ i ∈ leaves j)
    let target := fun (x : Word) => ∀ i : V, x (x i) = i ∧ (x i = i ∨ E i (x i))
    let works := fun (q : Nat) (seq : List V) (exact : Bool) =>
      if exact then reads q seq target
      else ∃ D : Word → Prop, reads q seq D ∧ (∀ x, target x → D x) ∧ (∀ x, D x → ¬ F x)
    ∀ b r : Nat, 1 ≤ b → 1 ≤ r →
      let allowed := fun (gaps inside : Nat → List V) =>
        (∀ j ≤ r, ∀ v ∈ gaps j, v ∉ C) ∧ (∀ j < r, ∀ v ∈ inside j, v ∈ C)
      let centers := fun (inside : Nat → List V) => (List.range r).flatMap inside
      let schedule := fun (gaps inside : Nat → List V) =>
        ((List.range r).flatMap (fun j => gaps j ++ inside j)) ++ gaps r
      let L := ∑ v ∈ C, (leaves v).card
      ∀ exact limited : Bool,
        (∃ gaps inside : Nat → List V, allowed gaps inside ∧
          works (2^b+1) (schedule gaps inside) exact ∧
          (limited = true → (∀ v ∈ C, v ∈ centers inside) ∧
            (centers inside).length ≤ C.card+(r-1) ∧
            (schedule gaps inside).length ≤ p+2*r*L+(r-1))) ↔
        (∑ v ∈ C, w v) ≤ 2*b*r) := by
  classical
  intro k n p m V h bottom fits F Word reads C leaves w clear apart E target works b r hb hr allowed centers schedule L exactFlag limited
  let star : Stars.Family V := ⟨C,leaves,w,fun v hv => (clear v hv).1,apart,fun v hv => (clear v hv).2⟩
  have fit (x : Word) : F x ↔ ¬Function.Injective x := by
    change Winding.PostedFits (n:=k+1) x ↔ _
    rw [Winding.postedFitEq]
    exact Winding.wordFitsIff (by omega) x
  have inj {x : Word} (ok : target x) : Function.Injective x :=
    fun i j e => (ok i).1.symm.trans ((congrArg x e).trans (ok j).1)
  constructor
  · rintro ⟨g,t,al,accept,_⟩
    have low := lower_generic star (0 : V) rankFormula b r hb hr g t al.1 al.2
    cases exactFlag with
    | false =>
      simp only [works,Bool.false_eq_true,if_false] at accept
      obtain ⟨D,reader,contains,sound⟩ := accept
      exact low D reader contains (fun x hx => Classical.byContradiction (fun bad => sound x hx ((fit x).mpr bad)))
    | true =>
      simp only [works,if_true] at accept
      exact low target accept (fun _ a => a) (fun _ a => inj a)
  · intro room
    obtain ⟨g,t,al,reader,cov,lenc,lena⟩ := upperProof star (0 : V) r b hr hb room
    refine ⟨g,t,al,?_,fun _ => ⟨cov,lenc,?_⟩⟩
    · cases exactFlag with
      | false =>
        simp only [works,Bool.false_eq_true,if_false]
        exact ⟨target,reader,fun _ a => a,fun x a f => ((fit x).mp f) (inj a)⟩
      | true =>
        simp only [works,if_true]
        exact reader
    · change (Routes.route g t r).length ≤ p +2*r*(∑ c∈C,(leaves c).card)+(r-1)
      change (Routes.route g t r).length ≤ Fintype.card (Fin p)+2*r*(∑ c∈C,(leaves c).card)+(r-1) at lena
      rwa [Fintype.card_fin] at lena
end PEqualNP.Outside.L_lib_3122

theorem PEqualNP.Outside.L_lib_3122 : (
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reads := fun (q : Nat) (route : List V) (D : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, D x ↔ reject ((List.range route.length).foldl
        (fun a j => stepAt j a (x (route.getD j 0))) start)
  ∀ (C : Finset V) (leaves : V → Finset V) (w : V → Nat),
    (∀ v ∈ C, Disjoint C (leaves v) ∧ (leaves v).card + 1 = 2^(w v)) →
    (∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u)) →
    let E := fun i j : V => (i ∈ C ∧ j ∈ leaves i) ∨ (j ∈ C ∧ i ∈ leaves j)
    let target := fun (x : Word) => ∀ i : V, x (x i) = i ∧ (x i = i ∨ E i (x i))
    let works := fun (q : Nat) (seq : List V) (exact : Bool) =>
      if exact then reads q seq target
      else ∃ D : Word → Prop, reads q seq D ∧ (∀ x, target x → D x) ∧ (∀ x, D x → ¬ F x)
    ∀ b r : Nat, 1 ≤ b → 1 ≤ r →
      let allowed := fun (gaps inside : Nat → List V) =>
        (∀ j ≤ r, ∀ v ∈ gaps j, v ∉ C) ∧ (∀ j < r, ∀ v ∈ inside j, v ∈ C)
      let centers := fun (inside : Nat → List V) => (List.range r).flatMap inside
      let schedule := fun (gaps inside : Nat → List V) =>
        ((List.range r).flatMap (fun j => gaps j ++ inside j)) ++ gaps r
      let L := ∑ v ∈ C, (leaves v).card
      ∀ exact limited : Bool,
        (∃ gaps inside : Nat → List V, allowed gaps inside ∧
          works (2^b+1) (schedule gaps inside) exact ∧
          (limited = true → (∀ v ∈ C, v ∈ centers inside) ∧
            (centers inside).length ≤ C.card+(r-1) ∧
            (schedule gaps inside).length ≤ p+2*r*L+(r-1))) ↔
        (∑ v ∈ C, w v) ≤ 2*b*r
) :=
  PEqualNP.Outside.L_lib_3122.finish_with_upper PEqualNP.Outside.L_lib_3122.Alternating PEqualNP.Outside.L_lib_3122.Stars.Family.upper

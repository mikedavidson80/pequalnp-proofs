import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_2766
-- The upper bound is adapted from the proof of L-lib-2767.



private def comb (b : Bool) (x y : Int) : Int := if b then max x y else min x y

private lemma comb_one (b : Bool) (x y : Int) : comb b x y = x ∨ comb b x y = y := by
  by_cases h : x ≤ y <;> cases b <;> simp [comb, max_def, min_def, h]

private lemma comb_aff (b : Bool) (a c x y : Int) (ha : 0 ≤ a) :
    comb b (a*x+c) (a*y+c) = a*comb b x y+c := by
  by_cases h : x ≤ y
  · have h' : a*x+c ≤ a*y+c := by have t := Int.mul_le_mul_of_nonneg_left h ha; omega
    cases b <;> simp [comb, min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h']
  · have hy : y ≤ x := by omega
    have hy' : a*y+c ≤ a*x+c := by have t := Int.mul_le_mul_of_nonneg_left hy ha; omega
    cases b <;> simp [comb, min_eq_right hy, max_eq_left hy, min_eq_right hy', max_eq_left hy']

private lemma comb_mod (b : Bool) (x y : Int) (h : x%2 = y%2) : (comb b x y)%2 = x%2 := by
  rcases comb_one b x y with hh|hh <;> rw [hh] <;> omega

private lemma comb_mono (b : Bool) {x y X Y : Int} (h : x ≤ X) (hh : y ≤ Y) : comb b x y ≤ comb b X Y := by
  cases b
  · exact min_le_min h hh
  · exact max_le_max h hh

private lemma comb_bounds (b : Bool) (x y X Y : Int) :
    min (X-x) (Y-y) ≤ comb b X Y - comb b x y ∧ comb b X Y - comb b x y ≤ max (X-x) (Y-y) := by
  let lo := min (X-x) (Y-y)
  let hi := max (X-x) (Y-y)
  have ll : lo ≤ X-x := min_le_left _ _
  have lr : lo ≤ Y-y := min_le_right _ _
  have ul : X-x ≤ hi := le_max_left _ _
  have ur : Y-y ≤ hi := le_max_right _ _
  have q := comb_mono b (show 1*x+lo ≤ X by omega) (show 1*y+lo ≤ Y by omega)
  have t := comb_mono b (show X ≤ 1*x+hi by omega) (show Y ≤ 1*y+hi by omega)
  rw [comb_aff b 1 lo x y (by decide), one_mul] at q
  rw [comb_aff b 1 hi x y (by decide), one_mul] at t
  change lo ≤ _ ∧ _ ≤ hi
  omega

private lemma walk_bound {I : Type} {G : SimpleGraph I} (H : I → Int) (edge : ∀ a b, G.Adj a b → |H a - H b| = 1)
    {a b : I} (p : G.Walk a b) : |H a - H b| ≤ (p.length : Int) := by
  induction p with
  | nil => simp
  | @cons a b c h w ih =>
    have he := edge a b h
    have ht := abs_add_le (H a-H b) (H b-H c)
    have hh : H a-H b + (H b-H c) = H a-H c := by omega
    rw [hh,he] at ht
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma node_par {I : Type} {G : SimpleGraph I} (conn : G.Connected) (s : I) (H J : I → Int)
    (he : ∀ a b, G.Adj a b → |H a-H b| = 1) (je : ∀ a b, G.Adj a b → |J a-J b| = 1)
    (base : H s = J s) (v : I) : H v % 2 = J v % 2 := by
  obtain ⟨p⟩ := conn s v
  have aux {a b : I} (w : G.Walk a b) : H a%2 = J a%2 → H b%2 = J b%2 := by
    induction w with
    | nil => exact id
    | @cons a b c h w ih =>
      intro h0
      apply ih
      have h1 := he _ _ h
      have h2 := je _ _ h
      rw [abs_eq (by decide : (0:Int) ≤ 1)] at h1 h2
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
  exact aux p (by rw [base])




private def med (a b c : Int) := max (min a b) (min (max a b) c)

private lemma med_left (a x : Int) : med a a x = a := by simp [med]
private lemma med_mid (a x : Int) : med a x a = a := by simp [med, min_comm, max_comm]
private lemma med_right (a x : Int) : med x a a = a := by simp [med, min_comm, max_comm]

private lemma pairs_fill {I : Type} [DecidableEq I] (F : (I → Int) → Prop)
    (hm : ∀ a b c, F a → F b → F c → F (fun i => med (a i) (b i) (c i))) (x : I → Int) (S : Finset I)
    (localF : ∀ U ⊆ S, U.card ≤ 2 → ∃ z, F z ∧ ∀ i ∈ U, z i = x i) :
    ∃ z, F z ∧ ∀ i ∈ S, z i = x i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 2
    · exact localF S Finset.Subset.rfl h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
    have pick (i : I) (hi : i ∈ S) := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun U hu => localF U (hu.trans (Finset.erase_subset i S)))
    obtain ⟨A,FA,Ae⟩ := pick a ha
    obtain ⟨B,FB,Be⟩ := pick b hb
    obtain ⟨C,FC,Ce⟩ := pick c hc
    refine ⟨_,hm A B C FA FB FC,?_⟩
    intro i hi
    by_cases ia : i = a
    · subst i
      rw [Be _ (Finset.mem_erase.mpr ⟨hab,hi⟩),Ce _ (Finset.mem_erase.mpr ⟨hac,hi⟩)]
      exact med_right _ _
    by_cases ib : i = b
    · subst i
      rw [Ae _ (Finset.mem_erase.mpr ⟨ia,hi⟩),Ce _ (Finset.mem_erase.mpr ⟨hbc,hi⟩)]
      exact med_mid _ _
    rw [Ae _ (Finset.mem_erase.mpr ⟨ia,hi⟩),Be _ (Finset.mem_erase.mpr ⟨ib,hi⟩)]
    exact med_left _ _

private lemma branches {I : Type} [DecidableEq I] (r : Nat) (F : (Fin r → Bool) → (I → Int) → Prop)
    (hm : ∀ g a b c, F g a → F g b → F g c → F g (fun i => med (a i) (b i) (c i)))
    (x : I → Int) (S : Finset I) :
    (∃ g z, F g z ∧ ∀ i ∈ S, z i = x i) ↔
    ∀ U ⊆ S, U.card ≤ 2*2^r → ∃ g z, F g z ∧ ∀ i ∈ U, z i = x i := by
  classical
  constructor
  · rintro ⟨g,z,h,m⟩ U hs _
    exact ⟨g,z,h,fun i hi => m i (hs hi)⟩
  · intro H
    by_contra hh
    have fail (g : Fin r → Bool) : ∃ U ⊆ S, U.card ≤ 2 ∧ ¬∃ z, F g z ∧ ∀ i ∈ U, z i = x i := by
      by_contra! no
      obtain ⟨z,h,m⟩ := pairs_fill (F g) (hm g) x S (by simpa using no)
      exact hh ⟨g,z,h,m⟩
    choose bad sub sz unfill using fail
    let U := Finset.univ.biUnion bad
    have su : U ⊆ S := by intro i hi; obtain ⟨g,_,h⟩ := Finset.mem_biUnion.mp hi; exact sub g h
    have cu : U.card ≤ 2*2^r := calc
      U.card ≤ ∑ g : Fin r → Bool, (bad g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g : Fin r → Bool, 2 := Finset.sum_le_sum (fun g _ => sz g)
      _ = _ := by simp [Nat.mul_comm]
    obtain ⟨g,z,h,m⟩ := H U su cu
    exact unfill g ⟨z,h,fun i hi => m i (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hi⟩)⟩


private theorem upper2767 : ∀ n p q k r : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (port : T → P) (bit : T → Bool)
      (seed : Fin r → P),
    G.Connected → (∀ a c, G.Adj a c → side a ≠ side c) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ A e) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    let canFill := fun (S : Finset T) (x : T → Int) =>
      ∃ (g : Fin r → Bool) (z : T → Int), trace g z ∧ ∀ a ∈ S, z a = x a
    ∀ (S : Finset T) (x : T → Int), canFill S x ↔
      ∀ U ⊆ S, U.card ≤ 2 * 2^r → canFill U x := by
  intro n p q k r P T G side tip u v A port bit seed connected _ _ _ convex link reach trace canFill S x
  have closed (b : Bool) (g : Fin r → Bool) (z w : T → Int) (hz : trace g z)
      (hw : trace g w) : trace g (fun i => comb b (z i) (w i)) := by
    obtain ⟨h,H,f,mid,h0,hf,he,ht,hp,hs,hm⟩ := hz
    obtain ⟨j,J,f',mid',j0,jf,je,jt,jp,js,jm⟩ := hw
    have step {i l : P} (edge : link i l) (par : h i % 2 = j i % 2) :
        h l % 2 = j l % 2 := by
      rcases edge with near | ⟨e,ends,one⟩
      · obtain ⟨walk,len⟩ := connected.exists_walk_length_eq_dist (tip i) (tip l)
        have dh := walk_bound H he walk
        have dj := walk_bound J je walk
        rw [len,ht,ht,abs_le] at dh
        rw [len,jt,jt,abs_le] at dj
        omega
      · have hd := one _ (hm e).2.2 _ (jm e).2.2
        rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    have path {i l : P} (hpath : Relation.ReflTransGen link i l)
        (par : h i % 2 = j i % 2) : h l % 2 = j l % 2 := by
      induction hpath with
      | refl => exact par
      | tail _ edge ih => exact step edge ih
    have pinpar (i : P) : h i % 2 = j i % 2 := by
      rcases reach i with ⟨a,ha⟩ | ⟨a,ha⟩
      · apply path ha
        rw [hp,jp]
        omega
      · exact path ha ((hs a).trans (js a).symm)
    have base : H (tip (port 0)) = J (tip (port 0)) := by rw [ht,jt,h0,j0]
    have pH := node_par connected (tip (port 0)) H J he je base
    let K := fun a => comb b (H a) (J a)
    let d := fun i => comb b (h i) (j i)
    have dtip (i : P) : K (tip i) = 6*d i := by
      simpa [K,d,ht,jt] using comb_aff b 6 0 (h i) (j i) (by decide)
    let F := fun a : Fin n => (⟨(K a % 3).toNat, by omega⟩ : Fin 3)
    have color (a : Fin n) : K a % 3 = ((F a).val : Int) := by dsimp [F]; omega
    have zero (i : P) : F (tip i) = 0 := by
      apply Fin.ext
      have hh := color (tip i)
      rw [dtip] at hh
      change (F (tip i)).val = 0
      omega
    refine ⟨d,K,F,(fun _ => 1),?_,color,?_,dtip,?_,?_,?_⟩
    · dsimp [d]; rw [h0,j0]; cases b <;> simp [comb]
    · intro a c e
      have hh := he a c e
      have jj := je a c e
      rw [abs_eq (by decide : (0 : Int) ≤ 1)] at hh jj ⊢
      have bound := comb_bounds b (H c) (J c) (H a) (J a)
      have pa := comb_mod b (H a) (J a) (pH a)
      have pc := comb_mod b (H c) (J c) (pH c)
      dsimp [K]
      rcases hh with hh|hh <;> rcases jj with jj|jj <;> rw [hh,jj] at bound <;>
        (try simp only [min_self,max_self] at bound) <;> omega
    · intro a
      dsimp [d]
      rw [hp,jp]
      exact comb_aff b 2 _ _ _ (by decide)
    · intro t
      exact (comb_mod b _ _ (pinpar _)).trans (hs t)
    · intro e
      refine ⟨by rw [zero]; exact (by decide : (1 : Fin 3) ≠ 0),
        by rw [zero]; exact (by decide : (1 : Fin 3) ≠ 0),?_⟩
      have bound := comb_bounds b (h (u e)) (j (u e)) (h (v e)) (j (v e))
      have uv := comb_mod b (h (u e)) (j (u e)) (pinpar _)
      have vv := comb_mod b (h (v e)) (j (v e)) (pinpar _)
      have pu := pinpar (u e)
      have pv := pinpar (v e)
      have hd := (hm e).2.2
      have jd := (jm e).2.2
      dsimp [d]
      rcases le_total (h (v e)-h (u e)) (j (v e)-j (u e)) with lo|lo
      · rw [min_eq_left lo,max_eq_right lo] at bound
        exact convex e _ _ _ hd jd (by omega) (by omega) bound.1 bound.2
      · rw [min_eq_right lo,max_eq_left lo] at bound
        exact convex e _ _ _ jd hd (by omega) (by omega) bound.1 bound.2
  apply branches r trace _ x S
  intro g a b c ha hb hc
  exact closed true g _ _ (closed false g a b ha hb)
    (closed false g _ c (closed true g a b ha hb) hc)

-- The switch construction is adapted from King-ty's L-lib-2768 (Apache-2.0).

namespace K2768

abbrev Word (r : ℕ) := Fin r → Bool
abbrev Terminal (r : ℕ) := Word r × Bool
inductive Node (r : ℕ)
  | s | one
  | hub (j : Fin r) (flip : Bool)
  | line (w : Word r) (i : Fin (r+1))
  | mid (w : Word r) (j : Fin r)
  | last (w : Word r)
  deriving DecidableEq, Fintype
inductive Edge (r : ℕ)
  | anchor
  | axes (j : Fin r)
  | lineWire (w : Word r) (i : Fin (r+1))
  | midWire (w : Word r) (j : Fin r)
  | left (w : Word r) (j : Fin r)
  | right (w : Word r) (j : Fin r)
  | lastWire (w : Word r)
  deriving DecidableEq, Fintype
variable {r : ℕ}
def ends : Edge r → Node r × Node r
  | .anchor => (.s,.one)
  | .axes j => (.hub j false,.hub j true)
  | .lineWire w i => (.one,.line w i)
  | .midWire w j => (.hub j (!(w j)),.mid w j)
  | .left w j => (.line w j.castSucc,.mid w j)
  | .right w j => (.mid w j,.line w j.succ)
  | .lastWire w => (.line w (Fin.last r),.last w)
def code : Edge r → Fin 4
  | .anchor => 2
  | .axes _ | .lineWire _ _ | .midWire _ _ => 1
  | .left _ _ | .right _ _ => 0
  | .lastWire _ => 3
def group : Node r → Fin (r+1)
  | .hub j _ | .mid _ j => j.succ
  | _ => 0
def port (i : Terminal r) : Node r :=
  if i.2 then .last i.1 else .line i.1 0
def seed (j : Fin r) : Node r := .hub j false
def Bit (b : Bool) : ℤ := if b then 1 else 0
def VBit (b : Bool) : ℤ := if b then 2 else 0
def EdgeOK (h : Node r → ℤ) (e : Edge r) : Prop :=
  let d := h (ends e).2 - h (ends e).1
  if code e = 0 then d.natAbs ≤ 1 else if code e = 1 then d.natAbs = 1
  else if code e = 2 then d = 1 else d = 0
def Core (g : Word r) (x : Terminal r → Bool) : Prop :=
  ∃ h : Node r → ℤ, h .s = 0 ∧ (∀ a, h a = 0 ∨ h a = 1 ∨ h a = 2) ∧
    (∀ i, h (port i) = VBit (x i)) ∧
    (∀ j, h (seed j) % 2 = Bit (g j)) ∧ ∀ e, EdgeOK h e
end K2768

namespace K2768
variable {r : ℕ}
def Link (a b : Node r) : Prop :=
  ∃ e : Edge r, code e ≠ 0 ∧
    ((ends e).1=a ∧ (ends e).2=b ∨ (ends e).1=b ∧ (ends e).2=a)
abbrev Reach (a b : Node r) := Relation.ReflTransGen Link a b
theorem link_symm {a b : Node r} (h : Link a b) : Link b a := by
  obtain ⟨e,hc,h⟩ := h
  exact ⟨e,hc,h.symm⟩
theorem reach_symm {a b : Node r} (h : Reach a b) : Reach b a := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact .head (link_symm ht) ih
theorem hardBack (e : Edge r) (hc : code e ≠ 0) : Reach (ends e).2 (ends e).1 :=
  .single ⟨e,hc,Or.inr ⟨rfl,rfl⟩⟩
def root (i : Fin (r+1)) : Node r := Fin.cases .s (fun j => .hub j false) i
theorem hubReach (j : Fin r) (p : Bool) : Reach (.hub j p) (.hub j false) := by
  cases p
  · exact .refl
  · exact hardBack (.axes j) (by norm_num [code])
theorem lineReach (w : Word r) (i : Fin (r+1)) : Reach (.line w i) .s :=
  (hardBack (.lineWire w i) (by norm_num [code])).trans (hardBack .anchor (by norm_num [code]))
theorem toRoot (a : Node r) : Reach a (root (group a)) := by
  cases a with
  | s => exact .refl
  | one => exact hardBack .anchor (by norm_num [code])
  | hub j p => simpa only [ends,group,root,Fin.cases_succ] using hubReach j p
  | line w i => exact lineReach w i
  | mid w j =>
    simpa only [ends,group,root,Fin.cases_succ] using
      (hardBack (.midWire w j) (by norm_num [code])).trans (hubReach j (!(w j)))
  | last w => exact (hardBack (.lastWire w) (by norm_num [code])).trans (lineReach w _)

theorem reach_iff_group (a b : Node r) : Reach a b ↔ group a = group b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ he ih =>
      apply ih.trans
      obtain ⟨e,hc,hf|hb⟩ := he
      · obtain ⟨rfl,rfl⟩ := hf
        cases e <;> simp [code,ends,group] at *
      · obtain ⟨rfl,rfl⟩ := hb
        cases e <;> simp [code,ends,group] at *
  · intro h
    have ha := toRoot a
    rw [h] at ha
    exact ha.trans (reach_symm (toRoot b))

theorem ports_inj : Function.Injective (@port r) := by
  rintro ⟨w,f⟩ ⟨z,g⟩ he
  cases f <;> cases g <;> simp_all [port]
theorem port_ne (i : Terminal r) : port i ≠ .s := by
  rcases i with ⟨w,b⟩; cases b <;> simp [port]
theorem port_group (i : Terminal r) : group (port i) = 0 := by
  rcases i with ⟨w,b⟩; cases b <;> rfl


noncomputable def lev (g w : Word r) (x : Terminal r → Bool) (i : Fin (r+1)) : ℤ := by
  classical
  exact if ∃ j : Fin r, j.val < i.val ∧ g j ≠ w j then VBit (x (w,true)) else VBit (x (w,false))
noncomputable def heights (g : Word r) (x : Terminal r → Bool) : Node r → ℤ
  | .s => 0
  | .one => 1
  | .hub j flip => Bit (if flip then !(g j) else g j)
  | .line w i => lev g w x i
  | .mid w j => if g j = w j then lev g w x j.castSucc else 1
  | .last w => VBit (x (w,true))

theorem lev_values (g w : Word r) (x : Terminal r → Bool) (i : Fin (r+1)) :
    lev g w x i = 0 ∨ lev g w x i = 2 := by
  unfold lev VBit
  split <;> split <;> simp
theorem lev_unchanged {g w : Word r} (x : Terminal r → Bool) (j : Fin r)
    (h : g j = w j) : lev g w x j.succ = lev g w x j.castSucc := by
  classical
  unfold lev
  have hiff : (∃ k : Fin r, k.val < j.succ.val ∧ g k ≠ w k) ↔
      ∃ k : Fin r, k.val < j.castSucc.val ∧ g k ≠ w k := by
    constructor
    · rintro ⟨k,hk,hd⟩
      refine ⟨k,?_,hd⟩
      have hne : k.val ≠ j.val := fun he => hd ((Fin.ext he) ▸ h)
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      omega
    · rintro ⟨k,hk,hd⟩
      exact ⟨k, by simpa using Nat.lt_succ_of_lt hk, hd⟩
  simp only [hiff]

theorem lev_last (g w : Word r) (x : Terminal r → Bool) (hx : x (g,false)=x (g,true)) :
    lev g w x (Fin.last r) = VBit (x (w,true)) := by
  classical
  by_cases h : g=w
  · subst w
    simp [lev,hx]
  · have hd : ∃ j, g j ≠ w j := by simpa only [Function.ne_iff] using h
    obtain ⟨j,hj⟩ := hd
    exact if_pos ⟨j,j.isLt,hj⟩

theorem core_build (g : Word r) (x : Terminal r → Bool) (hx : x (g,false)=x (g,true)) :
    Core g x := by
  classical
  refine ⟨heights g x,rfl,?_,?_,?_,?_⟩
  · intro a
    cases a with
    | s => exact Or.inl rfl
    | one => exact Or.inr (Or.inl rfl)
    | hub j f => cases f <;> cases h : g j <;> simp [heights,Bit,h]
    | line w i => exact (lev_values g w x i).imp_right Or.inr
    | mid w j => simp only [heights]; split
                 · exact (lev_values g w x j.castSucc).imp_right Or.inr
                 · simp
    | last w => cases h : x (w,true) <;> simp [heights,VBit,h]
  · rintro ⟨w,b⟩
    cases b <;> simp [port,heights,lev]
  · intro j
    cases h : g j <;> simp [seed,heights,Bit,h]
  · intro e
    cases e with
    | anchor => simp [EdgeOK,code,ends,heights]
    | axes j => cases h : g j <;> simp [EdgeOK,code,ends,heights,Bit,h]
    | lineWire w i =>
      rcases lev_values g w x i with h|h <;> simp [EdgeOK,code,ends,heights,h]
    | midWire w j =>
      rcases lev_values g w x j.castSucc with h|h <;> cases h1 : g j <;> cases h2 : w j <;>
        simp [EdgeOK,code,ends,heights,Bit,h,h1,h2]
    | left w j =>
      rcases lev_values g w x j.castSucc with h|h <;> by_cases h1 : g j = w j <;>
        simp [EdgeOK,code,ends,heights,h,h1]
    | right w j =>
      by_cases h1 : g j = w j
      · simp [EdgeOK,code,ends,heights,h1,lev_unchanged x j h1]
      · rcases lev_values g w x j.succ with h|h <;> simp [EdgeOK,code,ends,heights,h1,h]
    | lastWire w => simp [EdgeOK,code,ends,heights,lev_last g w x hx]

theorem core_forced {g : Word r} {x : Terminal r → Bool} (h : Node r → ℤ)
    (hs : h .s = 0) (hp : ∀ i, h (port i) = VBit (x i))
    (hg : ∀ j, h (seed j) % 2 = Bit (g j)) (he : ∀ e, EdgeOK h e) :
    x (g,false)=x (g,true) := by
  have h1 : h .one = 1 := by
    have h' := he .anchor
    simp [EdgeOK,code,ends,hs] at h'
    exact h'
  have ev (i : Fin (r+1)) : h (.line g i)=0 ∨ h (.line g i)=2 := by
    have h' := he (.lineWire g i)
    simp [EdgeOK,code,ends,h1] at h'
    omega
  have midev (j : Fin r) : h (.mid g j) % 2 = 0 := by
    have hA := he (.axes j)
    have hM := he (.midWire g j)
    have hp' := hg j
    cases hgj : g j <;> simp [EdgeOK,code,ends,seed,Bit,hgj] at hA hM hp' <;> omega
  have consec (j : Fin r) : h (.line g j.succ) = h (.line g j.castSucc) := by
    have hL := he (.left g j)
    have hR := he (.right g j)
    simp [EdgeOK,code,ends] at hL hR
    have mid := midev j
    rcases ev j.succ with hs|hs <;> rcases ev j.castSucc with hc|hc <;> omega
  have same (i : Fin (r+1)) : h (.line g i)=h (.line g 0) :=
    Fin.induction rfl (fun j ih => (consec j).trans ih) i
  have ht := he (.lastWire g)
  have hstart := hp (g,false)
  have hend := hp (g,true)
  simp [EdgeOK,code,ends] at ht
  simp [port] at hstart hend
  have ha := same (Fin.last r)
  cases e : x (g,false) <;> cases f : x (g,true) <;> simp [e,f,VBit] at * <;> omega

theorem reach_map {A B : Type} {L : A → A → Prop} {R : B → B → Prop}
    (f : A→B) (h : ∀ {a b}, L a b → R (f a) (f b)) {a b : A}
    (p : Relation.ReflTransGen L a b) : Relation.ReflTransGen R (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (h hs)

end K2768
namespace K2768

private def menu (c : Fin 4) : Finset Int :=
  if c = 0 then {-1,0,1} else if c = 1 then {-1,1} else if c = 2 then {1} else {0}

private theorem menu_spec (c : Fin 4) (x : Int) :
    x ∈ menu c ↔ (if c = 0 then x.natAbs ≤ 1 else if c = 1 then x.natAbs = 1
      else if c = 2 then x = 1 else x = 0) := by
  fin_cases c <;> simp [menu] <;> omega

private theorem menu_uniform (c : Fin 4) (hc : c ≠ 0) :
    ∀ x ∈ menu c, ∀ y ∈ menu c, x % 2 = y % 2 := by
  fin_cases c <;> simp [menu] at *

private theorem menu_convex (c : Fin 4) : ∀ x y z, x ∈ menu c → z ∈ menu c →
    x % 2 = y % 2 → y % 2 = z % 2 → x ≤ y → y ≤ z → y ∈ menu c := by
  fin_cases c <;> simp [menu] <;> intros <;> omega

private theorem reach_base {r : Nat} (a : Node r) :
    Reach (.s) a ∨ ∃ j, Reach (seed j) a := by
  have h := reach_symm (toRoot a)
  let goal (i : Fin (r+1)) := Reach (root i) a → Reach (.s) a ∨ ∃ j, Reach (seed j) a
  have all : ∀ i, goal i := Fin.cases (fun hs => Or.inl hs) (fun j hj => Or.inr ⟨j,hj⟩)
  exact all _ h

end K2768


private def blockHeight (v : Fin 3) (i : Nat) : Int :=
  let d := min i (24-i)
  if d ≤ 6*v.val then (d : Int) else ((6*v.val+d % 2 : Nat) : Int)

private lemma blockCenter : ∀ v : Fin 3, blockHeight v 12 = 6*(v.val : Int) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma blockStep : ∀ (i : Fin 24) (a b : Fin 3), (i.val = 23 ∨ a = b) →
    |blockHeight a i.val - blockHeight b ((i.val+1) % 24)| = 1 := by decide

private theorem realize2766 (N : Nat) (hp : 0 < N) : ∃ m, ∃ (G : SimpleGraph (Fin m))
    (side : Fin m → Bool) (tip : Fin N → Fin m), G.Connected ∧
    (∀ a c, G.Adj a c → side a ≠ side c) ∧ (∀ i, side (tip i) = false) ∧
    ∀ h : Fin N → Int, (∀ i, 0 ≤ h i ∧ h i ≤ 2) → ∃ (H : Fin m → Int) (f : Fin m → Fin 3),
    (∀ i, H (tip i) = 6*h i) ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
    ∀ a c, G.Adj a c → |H a-H c|=1 := by
  let tip : Fin N → Fin (24*N+1) := fun i => ⟨24*i.val+12,by have := i.isLt; omega⟩
  refine ⟨24*N+1,SimpleGraph.pathGraph _,fun a => decide (a.val % 2 = 1),tip,
    SimpleGraph.connected_pathGraph_add_one _,?_,?_,?_⟩
  · intro a c adj
    rcases SimpleGraph.pathGraph_adj.mp adj with h|h <;> by_cases ha : a.val % 2 = 1 <;>
      by_cases hc : c.val % 2 = 1 <;> simp_all <;> omega
  · intro i
    change decide ((24*i.val+12) % 2=1) = false
    simp <;> omega
  · intro h hh
    let addr : Nat → Fin N := fun j => ⟨j % N,Nat.mod_lt _ hp⟩
    let code : Nat → Fin 3 := fun j => ⟨(h (addr j)).toNat,by have := hh (addr j); omega⟩
    let g : Nat → Int := fun j => blockHeight (code (j/24)) (j % 24)
    let H : Fin (24*N+1) → Int := fun a => g a.val
    let f : Fin (24*N+1) → Fin 3 := fun a => ⟨(H a % 3).toNat,by omega⟩
    refine ⟨H,f,?_,?_,?_⟩
    · intro i
      change blockHeight (code ((24*i.val+12)/24)) ((24*i.val+12) % 24) = 6*h i
      have h1 : (24*i.val+12)/24 = i.val := by omega
      have h2 : (24*i.val+12) % 24 = 12 := by omega
      have h3 : addr i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [h1,h2,blockCenter]; change 6*((h (addr i.val)).toNat : Int) = _
      rw [h3,Int.toNat_of_nonneg (hh i).1]
    · intro a; change H a % 3 = ((H a % 3).toNat : Int); omega
    · have step (j : Nat) : |g j - g (j+1)|=1 := by
        have hs := blockStep ⟨j % 24, Nat.mod_lt _ (by decide)⟩ (code (j/24)) (code ((j+1)/24))
        have hg : j % 24 = 23 ∨ code (j/24) = code ((j+1)/24) := by
          by_cases hc : j % 24=23
          · exact Or.inl hc
          · exact Or.inr (congrArg code (show j/24 = (j+1)/24 by omega))
        have hm : (j % 24+1) % 24 = (j+1) % 24 := by omega
        simpa only [g,hm] using hs hg
      intro a c adj
      change |g a.val-g c.val|=1
      rcases SimpleGraph.pathGraph_adj.mp adj with hac|hca
      · rw [← hac]; exact step _
      · rw [← hca,abs_sub_comm]; exact step _

end PEqualNP.Outside.L_lib_2766

open PEqualNP.Outside.L_lib_2766 PEqualNP.Outside.L_lib_2766.K2768 in
theorem PEqualNP.Outside.L_lib_2766 : ∀ r B : Nat,
  (∀ n p q k : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (port : T → P) (bit : T → Bool)
      (seed : Fin r → P),
    G.Connected → (∀ a c, G.Adj a c → side a ≠ side c) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ A e) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    let canFill := fun (S : Finset T) (x : T → Int) =>
      ∃ (g : Fin r → Bool) (z : T → Int), trace g z ∧ ∀ i ∈ S, z i = x i
    ∀ (S : Finset T) (x : T → Int), 0 ∉ S → x 0 = 0 → ¬ canFill S x →
      ∃ U : Finset T, U ⊆ S ∧ U.card ≤ B ∧ ¬ canFill U x) ↔ 2*2^r ≤ B := by
  classical
  intro r B
  constructor
  · intro hyp
    let k := Fintype.card (Terminal r)
    let p := Fintype.card (Node r) - 1
    let q := Fintype.card (Edge r)
    have sz : Fintype.card (Node r) = p+1 := by
      have hp := Fintype.card_pos_iff.mpr (show Nonempty (Node r) from ⟨.s⟩)
      dsimp [p]; omega
    let ns : Node r ≃ Fin (p+1) := Fintype.equivFinOfCardEq sz
    let ts : Terminal r ≃ Fin k := Fintype.equivFin _
    let es : Edge r ≃ Fin q := Fintype.equivFin _
    let named : Fin (k+1) → Fin (p+1) := Fin.cases (ns .s) (fun i => ns (port (ts.symm i)))
    let se := fun j : Fin r => ns (seed j)
    let u := fun e : Fin q => ns (ends (es.symm e)).1
    let v := fun e : Fin q => ns (ends (es.symm e)).2
    let A := fun e : Fin q => menu (code (es.symm e))
    obtain ⟨m,G,side,tip,hG,hside,htip,hreal⟩ := realize2766 (p+1) (by omega)
    let link := fun i j : Fin (p+1) =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    have castLink {a b : Node r} (h : Link a b) : link (ns a) (ns b) := by
      obtain ⟨e,hc,he⟩ := h
      right
      refine ⟨es e,?_,?_⟩
      · simpa [u,v] using he
      · simpa [A] using menu_uniform (code e) hc
    have explored (i : Fin (p+1)) : (∃ a, Relation.ReflTransGen link (named a) i) ∨
        (∃ j, Relation.ReflTransGen link (se j) i) := by
      obtain ⟨a,rfl⟩ := ns.surjective i
      obtain h|⟨j,h⟩ := reach_base a
      · exact Or.inl ⟨0,reach_map ns castLink h⟩
      · exact Or.inr ⟨j,reach_map ns castLink h⟩
    let test : Fin (k+1) → Int := Fin.cases 0 (fun i => Bit (ts.symm i).2)
    let S : Finset (Fin (k+1)) := Finset.univ.erase 0
    let Can := fun (U : Finset (Fin (k+1))) => ∃ (g : Word r) (z : Fin (k+1) → Int),
      (∃ (h : Fin (p+1) → Int) (H : Fin m → Int) (f : Fin m → Fin 3) (mid : Fin q → Fin 3),
        h (named 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
          (∀ a c, G.Adj a c → |H a-H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
          (∀ a, h (named a) = 2*z a+0) ∧ (∀ j, h (se j) % 2 = Bit (g j)) ∧
          ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e) ∧
      ∀ a ∈ U, z a = test a
    have hbad : ¬ Can S := by
      rintro ⟨g,z,⟨h,H,f,mid,hs,_,_,_,hp,hg,he⟩,hz⟩
      have forced := core_forced (g := g) (x := fun i => i.2) (fun a => h (ns a)) hs
      have hp' (i : Terminal r) : h (ns (port i)) = VBit i.2 := by
        have e := hp (ts i).succ
        have he := hz (ts i).succ (by simp [S])
        simp only [named,Fin.cases_succ,Equiv.symm_apply_apply] at e
        simp only [test,Fin.cases_succ,Equiv.symm_apply_apply] at he
        rw [he] at e
        cases hi : i.2 <;> simp [hi,Bit,VBit] at e ⊢ <;> exact e
      have he' (e : Edge r) : EdgeOK (fun a => h (ns a)) e := by
        have hv := (he (es e)).2.2
        simp only [A,u,v,es.symm_apply_apply] at hv
        exact (menu_spec _ _).mp hv
      exact Bool.false_ne_true (forced hp' hg he')
    have samples := hyp m p q k G side tip u v A named (fun _ => false) se hG hside htip rfl
      (fun e => menu_convex _) explored S test (by simp [S]) rfl hbad
    obtain ⟨U,hUS,hUB,impossible⟩ := samples
    have hK : k = 2*2^r := by simp [k,Word,Nat.mul_comm]
    have hSc : S.card = k := by simp [S]
    by_contra! small
    have hlt : U.card < S.card := by omega
    obtain ⟨i,hi,hiU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq.mpr hi0
    obtain ⟨w,rfl⟩ := ts.surjective a
    let reply (v : Terminal r) := if v = w then !w.2 else v.2
    have hmatch : reply (w.1,false) = reply (w.1,true) := by
      rcases w with ⟨w,b⟩; cases b <;> simp [reply]
    obtain ⟨h,hs,hr,hp,hg,he⟩ := core_build w.1 reply hmatch
    let h' := fun i => h (ns.symm i)
    have hr' (i : Fin (p+1)) : 0 ≤ h' i ∧ h' i ≤ 2 := by
      rcases hr (ns.symm i) with hh|hh|hh <;> dsimp [h'] <;> omega
    obtain ⟨H,f,hHt,hHf,hHe⟩ := hreal h' hr'
    have zero (i : Fin (p+1)) : f (tip i) = 0 := by
      apply Fin.ext
      have h0 := hHf (tip i)
      rw [hHt] at h0
      change (f (tip i)).val = 0
      omega
    let z : Fin (k+1) → Int := Fin.cases 0 (fun i => Bit (reply (ts.symm i)))
    apply impossible
    change Can U
    refine ⟨w.1,z,⟨h',H,f,fun _ => 1,?_,hHf,hHe,hHt,?_,?_,?_⟩,?_⟩
    · simpa [h',named] using hs
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [named,z,h'] using hs
      · simp only [named,z,h',Fin.cases_succ,Equiv.symm_apply_apply,hp]
        cases hh : reply (ts.symm j) <;> simp [VBit,Bit]
    · intro i
      simpa [h',se] using hg i
    · intro e
      refine ⟨by rw [zero]; exact (by decide : (1 : Fin 3) ≠ 0),
        by rw [zero]; exact (by decide : (1 : Fin 3) ≠ 0),?_⟩
      simpa [A,h',u,v,menu_spec,EdgeOK] using he (es.symm e)
    · intro i hi
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp (hUS hi)).1
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi0
      have hne : ts.symm j ≠ w := by
        intro eq
        have hj : j = ts w := by simpa using congrArg ts eq
        exact hiU (hj ▸ hi)
      simp [test,z,reply,hne]
  · intro lim n p q k P T G side tip u v A port bit seed hc hbi htip h0 hmenu link hcov
      trace canFill S x _ _ bad
    have upper := @upper2767 n p q k r G side tip u v A port bit seed hc hbi htip h0 hmenu hcov S x
    by_contra! no
    apply bad
    exact upper.mpr (fun U hU hcard => no U hU (hcard.trans lim))

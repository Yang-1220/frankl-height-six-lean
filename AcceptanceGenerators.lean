import Std

/-! Finite generators and strict chain length in a partial closure system.
    No ambient finiteness assumption and no lattice top are required.
    All prefix closures are taken below an existing closed target. -/
namespace FranklGenerators
universe u
variable {α : Type u}
abbrev Region (α : Type u) := α → Prop

def Incl (A B : Region α) : Prop := ∀ x, A x → B x
def Proper (A B : Region α) : Prop := Incl A B ∧ A ≠ B
def add (A : Region α) (x : α) : Region α := fun y => A y ∨ y = x
def withLabels (A : Region α) (L : List α) : Region α := fun y => A y ∨ y ∈ L

variable (F : Region α → Prop)
def Good (A : Region α) : Prop := ∃ B, F B ∧ Incl A B
def cl (A : Region α) : Region α := fun x => ∀ B, F B → Incl A B → B x
def ClosedWhenGood : Prop := ∀ A, Good F A → F (cl F A)

theorem incl_refl (A : Region α) : Incl A A := fun _ h => h
theorem incl_trans {A B C : Region α} (h : Incl A B) (k : Incl B C) :
    Incl A C := fun x hx => k x (h x hx)
theorem incl_antisymm {A B : Region α} (h : Incl A B) (k : Incl B A) :
    A = B := funext (fun x => propext ⟨h x, k x⟩)
theorem extensive (A : Region α) : Incl A (cl F A) :=
  fun x hx _ _ h => h x hx
theorem cl_le_iff {S B : Region α} (hB : F B) :
    Incl (cl F S) B ↔ Incl S B :=
  ⟨fun h => incl_trans (extensive F S) h, fun h _ hx => hx B hB h⟩
theorem cl_id {B : Region α} (hB : F B) : cl F B = B :=
  incl_antisymm ((cl_le_iff F hB).mpr (incl_refl B)) (extensive F B)

def step (A : Region α) (x : α) := cl F (add A x)
def grow (A : Region α) (L : List α) := L.foldl (step F) A

theorem grow_append (A : Region α) (L R : List α) :
    grow F A (L ++ R) = grow F (grow F A L) R := by
  simp only [grow, List.foldl_append]

theorem step_incl (A : Region α) (x : α) : Incl A (step F A x) :=
  fun y hy => extensive F (add A x) y (Or.inl hy)

theorem grow_incl (A : Region α) (L : List α) : Incl A (grow F A L) := by
  induction L generalizing A with
  | nil => exact incl_refl A
  | cons x L ih => exact incl_trans (step_incl F A x) (ih (step F A x))

theorem grow_le_iff {B : Region α} (hB : F B) (A : Region α) (L : List α) :
    Incl (grow F A L) B ↔ Incl (withLabels A L) B := by
  induction L generalizing A with
  | nil => simp [grow, Incl, withLabels]
  | cons x L ih =>
    change Incl (grow F (step F A x) L) B ↔ _
    rw [ih]
    constructor
    · intro h y hy
      rcases hy with ha | hl
      · exact h y (Or.inl (step_incl F A x y ha))
      rcases List.mem_cons.mp hl with rfl | hm
      · exact h _ (Or.inl (extensive F (add A _) _ (Or.inr rfl)))
      · exact h y (Or.inr hm)
    · intro h y hy
      rcases hy with hs | hm
      · apply (cl_le_iff F (S := add A x) hB).mpr _ y hs
        intro z hz
        rcases hz with ha | he
        · exact h z (Or.inl ha)
        · exact h z (Or.inr (List.mem_cons.mpr (Or.inl he)))
      · exact h y (Or.inr (List.mem_cons.mpr (Or.inr hm)))

theorem grow_closed (hc : ClosedWhenGood F) {A M : Region α}
    (hA : F A) (hM : F M) (L : List α) (hle : Incl (grow F A L) M) :
    F (grow F A L) := by
  induction L generalizing A with
  | nil => exact hA
  | cons x L ih =>
    have hs : Incl (step F A x) M :=
      incl_trans (grow_incl F (step F A x) L) hle
    exact ih (hc _ ⟨M, hM, (cl_le_iff F hM).mp hs⟩) hle

theorem grow_eq_cl (hc : ClosedWhenGood F) {A M : Region α}
    (hA : F A) (hM : F M) (L : List α) (hle : Incl (withLabels A L) M) :
    grow F A L = cl F (withLabels A L) := by
  have h₁ := hc _ ⟨M, hM, hle⟩
  have h₂ := grow_closed F hc hA hM L ((grow_le_iff F hM A L).mpr hle)
  exact incl_antisymm ((grow_le_iff F h₁ A L).mpr (extensive F _))
    ((cl_le_iff F h₂).mpr ((grow_le_iff F h₂ A L).mp (incl_refl _)))

def Minimum (A M : Region α) (L : List α) : Prop :=
  grow F A L = M ∧ ∀ K : List α, grow F A K = M → L.length ≤ K.length

theorem exists_minimum {A M : Region α} (L : List α) (h : grow F A L = M) :
    ∃ K, Minimum F A M K := by
  suffices aux : ∀ n : Nat, ∀ R : List α, R.length = n → grow F A R = M →
      ∃ K, Minimum F A M K from aux L.length L rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R hlen he
    by_cases hm : ∀ K : List α, grow F A K = M → R.length ≤ K.length
    · exact ⟨R, he, hm⟩
    apply Classical.byContradiction
    intro none
    apply hm
    intro K hK
    apply Classical.byContradiction
    intro hlt
    exact none (ih K.length (by omega) K rfl hK)

theorem prefix_strict {A M : Region α} (P : List α) (x : α) (R : List α)
    (hm : Minimum F A M (P ++ x :: R)) :
    Proper (grow F A P) (step F (grow F A P) x) := by
  refine ⟨step_incl F _ _, ?_⟩
  intro heq
  have h := hm.1
  rw [grow_append] at h
  change grow F (step F (grow F A P) x) R = M at h
  rw [← heq] at h
  have hk := hm.2 (P ++ R) ((grow_append F A P R).trans h)
  simp only [List.length_append, List.length_cons] at hk
  omega

theorem tail_minimum {A M : Region α} {x : α} {R : List α}
    (hm : Minimum F A M (x :: R)) :
    Minimum F (step F A x) M R := by
  refine ⟨hm.1, ?_⟩
  intro K hK
  have hk := hm.2 (x :: K) hK
  exact Nat.le_of_succ_le_succ hk

inductive Depth : Region α → Nat → Prop where
  | base {A} : F A → Depth A 0
  | next {A B n} : Depth A n → F B → Proper A B → Depth B (n+1)

theorem depth_closed {A : Region α} {r : Nat} (h : Depth F A r) : F A := by
  cases h with
  | base ha => exact ha
  | next _ hb _ => exact hb

theorem depth_of_minimum (hc : ClosedWhenGood F)
    {A M : Region α} {L : List α} {r : Nat}
    (hr : Depth F A r) (hM : F M) (hm : Minimum F A M L) :
    Depth F M (r + L.length) := by
  induction L generalizing A r with
  | nil =>
    have he : A = M := hm.1
    rw [← he]
    exact hr
  | cons x L ih =>
    have hs : Incl (step F A x) M := by
      rw [← hm.1]
      exact grow_incl F (step F A x) L
    have hclosed : F (step F A x) :=
      hc _ ⟨M, hM, (cl_le_iff F hM).mp hs⟩
    have hproper : Proper A (step F A x) := prefix_strict F [] x L hm
    have hnew := ih (Depth.next hr hclosed hproper) (tail_minimum F hm)
    have he : r + (x :: L).length = r + 1 + L.length := by simp; omega
    rw [he]
    exact hnew

def Cap (n : Nat) : Prop := ∀ D r, Depth F D r → r ≤ n

theorem cost_bound (hc : ClosedWhenGood F) (hh : Cap F 5)
    {A M : Region α} {L : List α} {r : Nat}
    (hr : Depth F A r) (hM : F M) (hm : Minimum F A M L) :
    r + L.length ≤ 5 :=
  hh M _ (depth_of_minimum F hc hr hM hm)

theorem at_most_three (hc : ClosedWhenGood F) (hh : Cap F 5)
    {A M : Region α} {L : List α} {r : Nat} (hr : Depth F A r)
    (hr2 : 2 ≤ r) (hM : F M) (hm : Minimum F A M L) : L.length ≤ 3 := by
  have := cost_bound F hc hh hr hM hm
  omega

theorem at_most_two (hc : ClosedWhenGood F) (hh : Cap F 5)
    {A M : Region α} {L : List α} {r : Nat} (hr : Depth F A r)
    (hr3 : 3 ≤ r) (hM : F M) (hm : Minimum F A M L) : L.length ≤ 2 := by
  have := cost_bound F hc hh hr hM hm
  omega

def NoSeven : Prop :=
  ∀ A B C D E H K, F A → F B → F C → F D → F E → F H → F K →
    Proper A B → Proper B C → Proper C D → Proper D E →
    Proper E H → Proper H K → False

theorem cap_of_noSeven (hh : NoSeven F) : Cap F 5 := by
  intro K r hk
  apply Classical.byContradiction
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ r by omega)
  rw [Nat.add_comm] at hk
  cases hk with
  | next hH hK hHK =>
    cases hH with
    | next hE hH hEH =>
      cases hE with
      | next hD hE hDE =>
        cases hD with
        | next hC hD hCD =>
          cases hC with
          | next hB hC hBC =>
            cases hB with
            | next hA hB hAB =>
              exact hh _ _ _ _ _ _ _ (depth_closed F hA) hB hC hD hE hH hK
                hAB hBC hCD hDE hEH hHK

theorem noSeven_of_cap (hc : Cap F 5) : NoSeven F := by
  intro A B C D E H K hA hB hC hD hE hH hK hAB hBC hCD hDE hEH hHK
  have h := Depth.base (F := F) hA
  have h1 := Depth.next h hB hAB
  have h2 := Depth.next h1 hC hBC
  have h3 := Depth.next h2 hD hCD
  have h4 := Depth.next h3 hE hDE
  have h5 := Depth.next h4 hH hEH
  have h6 := Depth.next h5 hK hHK
  have := hc _ _ h6
  omega

theorem step_of_mem {A : Region α} {x : α} (hA : F A) (hx : A x) :
    step F A x = A := by
  apply incl_antisymm _ (step_incl F A x)
  apply (cl_le_iff F hA).mpr
  intro y hy
  exact hy.elim id (fun e => e.symm ▸ hx)

theorem minimum_outside (hc : ClosedWhenGood F) {A M : Region α} {L : List α}
    (hA : F A) (hM : F M) (hm : Minimum F A M L) :
    ∀ x ∈ L, ¬ A x := by
  induction L generalizing A with
  | nil => simp
  | cons y L ih =>
    intro x hx hAx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (prefix_strict F [] _ L hm).2 (step_of_mem F hA hAx).symm
    · have hs : Incl (step F A y) M :=
        hm.1 ▸ (show Incl (step F A y) (grow F A (y :: L)) from
          grow_incl F (step F A y) L)
      have hclosed : F (step F A y) := hc _ ⟨M, hM, (cl_le_iff F hM).mp hs⟩
      exact ih hclosed (tail_minimum F hm) x hx' (step_incl F A y x hAx)

theorem minimum_nodup (hc : ClosedWhenGood F) {A M : Region α} {L : List α}
    (hM : F M) (hm : Minimum F A M L) : L.Nodup := by
  induction L generalizing A with
  | nil => simp
  | cons y L ih =>
    have hs : Incl (step F A y) M := by
      rw [← hm.1]
      exact grow_incl F (step F A y) L
    have hclosed : F (step F A y) := hc _ ⟨M, hM, (cl_le_iff F hM).mp hs⟩
    have ht := tail_minimum F hm
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht⟩
    intro hy
    exact minimum_outside F hc hclosed hM ht y hy
      (extensive F (add A y) y (Or.inr rfl))

theorem minimum_in_target {A M : Region α} {L : List α}
    (hM : F M) (hm : Minimum F A M L) :
    ∀ x ∈ L, M x := by
  have hi : Incl (grow F A L) M := by rw [hm.1]; exact incl_refl M
  exact fun x hx => (grow_le_iff F hM A L).mp hi x (Or.inr hx)

theorem finite_minimum (hc : ClosedWhenGood F) {A M : Region α}
    (hA : F A) (hM : F M) (ha : Incl A M)
    (L : List α) (hen : ∀ x, M x ↔ x ∈ L) :
    ∃ K, Minimum F A M K := by
  have h : withLabels A L = M := by
    funext x
    exact propext ⟨fun h => h.elim (ha x) (hen x).mpr, fun h => Or.inr ((hen x).mp h)⟩
  have hle : Incl (withLabels A L) M := by rw [h]; exact incl_refl M
  apply exists_minimum F L
  rw [grow_eq_cl F hc hA hM L hle, h, cl_id F hM]

def InterClosed : Prop :=
  ∀ A B, F A → F B → F (fun x => A x ∧ B x)

theorem finite_meet_aux (hi : InterClosed F) (S B : Region α) (hb : F B)
    (hs : Incl S B) (L : List (Region α)) :
    ∃ D, F D ∧ Incl S D ∧ ∀ E ∈ L, F E → Incl S E → Incl D E := by
  induction L with
  | nil => exact ⟨B, hb, hs, by simp⟩
  | cons A L ih =>
    obtain ⟨D, hd, hsd, hle⟩ := ih
    by_cases h : F A ∧ Incl S A
    · refine ⟨fun x => A x ∧ D x, hi _ _ h.1 hd, fun x hx => ⟨h.2 x hx, hsd x hx⟩, ?_⟩
      intro E he hE hse x hx
      rcases List.mem_cons.mp he with rfl | hm
      · exact hx.1
      · exact hle E hm hE hse x hx.2
    · refine ⟨D, hd, hsd, ?_⟩
      intro E he hE hse
      rcases List.mem_cons.mp he with rfl | hm
      · exact False.elim (h ⟨hE, hse⟩)
      · exact hle E hm hE hse

theorem closed_of_finite_meets (hi : InterClosed F)
    (L : List (Region α)) (hen : ∀ D, F D → D ∈ L) :
    ClosedWhenGood F := by
  intro S hg
  obtain ⟨B, hb, hs⟩ := hg
  obtain ⟨D, hd, hsd, hle⟩ := finite_meet_aux F hi S B hb hs L
  have he : cl F S = D := incl_antisymm ((cl_le_iff F hd).mpr hsd)
    (fun x hx E he hse => hle E (hen E he) he hse x hx)
  rw [he]
  exact hd

theorem finite_cost_three (hi : InterClosed F)
    (rows : List (Region α)) (hen : ∀ D, F D → D ∈ rows) (hh : NoSeven F)
    {A M : Region α} (hr : Depth F A 2) (hM : F M) (ha : Incl A M)
    (T : List α) (ht : ∀ x, M x ↔ x ∈ T) :
    ∃ K, Minimum F A M K ∧ K.Nodup ∧ K.length ≤ 3 ∧
      (∀ x ∈ K, M x) ∧ (∀ x ∈ K, ¬ A x) ∧ cl F (withLabels A K) = M := by
  have hc := closed_of_finite_meets F hi rows hen
  have hA := depth_closed F hr
  obtain ⟨K, hm⟩ := finite_minimum F hc hA hM ha T ht
  have hle : Incl (grow F A K) M := by rw [hm.1]; exact incl_refl M
  have hle' := (grow_le_iff F hM A K).mp hle
  exact ⟨K, hm, minimum_nodup F hc hM hm, at_most_three F hc
    (cap_of_noSeven F hh) hr (Nat.le_refl _) hM hm,
    minimum_in_target F hM hm, minimum_outside F hc hA hM hm,
    (grow_eq_cl F hc hA hM K hle').symm.trans hm.1⟩

def labels (L : List α) : Region α := fun x => x ∈ L

/-- At a fixed base, a label closure determines its target uniquely. -/
theorem paid_injective {A M N : Region α} {L K : List α}
    (hM : F M) (hN : F N) (hL : grow F A L = M) (hK : grow F A K = N)
    (heq : cl F (labels L) = cl F (labels K)) : M = N := by
  have hm : Incl (withLabels A L) M := (grow_le_iff F hM A L).mp
    (by rw [hL]; exact incl_refl M)
  have hn : Incl (withLabels A K) N := (grow_le_iff F hN A K).mp
    (by rw [hK]; exact incl_refl N)
  have h₁ : Incl (cl F (labels L)) M :=
    (cl_le_iff F hM).mpr (fun x hx => hm x (Or.inr hx))
  have h₂ : Incl (cl F (labels K)) N :=
    (cl_le_iff F hN).mpr (fun x hx => hn x (Or.inr hx))
  rw [heq] at h₁
  rw [← heq] at h₂
  apply incl_antisymm
  · rw [← hL]
    apply (grow_le_iff F hN A L).mpr
    intro x hx
    exact hx.elim (fun ha => hn x (Or.inl ha)) ((cl_le_iff F hN).mp h₂ x)
  · rw [← hK]
    apply (grow_le_iff F hM A K).mpr
    intro x hx
    exact hx.elim (fun ha => hm x (Or.inl ha)) ((cl_le_iff F hM).mp h₁ x)

#print axioms paid_injective
#print axioms closed_of_finite_meets
#print axioms finite_cost_three
#print axioms grow_eq_cl
#print axioms finite_minimum
#print axioms prefix_strict
#print axioms minimum_nodup
#print axioms minimum_outside
#print axioms minimum_in_target
#print axioms cap_of_noSeven
#print axioms noSeven_of_cap
#print axioms depth_of_minimum
#print axioms at_most_three
#print axioms at_most_two

end FranklGenerators

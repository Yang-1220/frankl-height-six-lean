import FranklRankThreeCore

namespace FranklAcceptancePair
open FranklRankThreeCore
variable {V : Type}

def freq (A : List V) (p : V → Bool) : Nat :=
  count A (fun a => if p a then 1 else 0)

def joint (p q : V → Bool) : V → Bool := fun a => p a && q a

def neither (p q : V → Bool) : V → Bool := fun a => !p a && !q a

theorem freq_cons (a : V) (A : List V) (p : V → Bool) :
    freq (a :: A) p = (if p a then 1 else 0) + freq A p := rfl

private theorem entry_count (x y : Bool) :
  (if x then 1 else 0) + (if y then 1 else 0) + (if !x && !y then 1 else 0) =
    1 + (if x && y then 1 else 0) := by
  cases x <;> cases y <;> decide

theorem joint_identity (A : List V) (p q : V → Bool) :
    freq A p + freq A q + freq A (neither p q) =
      A.length + freq A (joint p q) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have he := entry_count (p a) (q a)
    change ((if p a then 1 else 0) + freq A p) +
      ((if q a then 1 else 0) + freq A q) +
      ((if (!p a && !q a) then 1 else 0) + freq A (neither p q)) =
      (A.length + 1) + ((if p a && q a then 1 else 0) + freq A (joint p q))
    have hcombine :
      (((if p a then 1 else 0) + freq A p) +
      ((if q a then 1 else 0) + freq A q) +
      ((if (!p a && !q a) then 1 else 0) + freq A (neither p q))) =
      ((if p a then 1 else 0) + (if q a then 1 else 0) +
        (if (!p a && !q a) then 1 else 0)) +
      (freq A p + freq A q + freq A (neither p q)) := by
      ac_rfl
    rw [hcombine, he, ih]
    ac_rfl

/-- The original-family both-present count is at most its both-absent count
    if the two occurrence counts do not exceed half. -/
theorem pair_balance (A : List V) (p q : V → Bool)
    (hp : 2 * freq A p ≤ A.length)
    (hq : 2 * freq A q ≤ A.length) :
    freq A (joint p q) ≤ freq A (neither p q) := by
  have h := joint_identity A p q
  omega

theorem freq_zero (A : List V) (p : V → Bool)
    (h : ∀ a ∈ A, p a = false) : freq A p = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ha := h a (by simp)
    rw [freq_cons, ih (fun x hx => h x (by simp [hx])), ha]
    rfl

theorem freq_pos (A : List V) (p : V → Bool)
    (h : ∃ a ∈ A, p a = true) : 0 < freq A p := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    obtain ⟨x,hx,ht⟩ := h
    rw [freq_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [ht] <;> omega
    · have hh := ih ⟨x,hx,ht⟩
      omega

/-- Abstract two-point transversal case, when a member containing both
    exists (in a finite nonempty union-closed family its top supplies it). -/
theorem two_point_transversal (A : List V) (p q : V → Bool)
    (hCover : ∀ a ∈ A, p a = true ∨ q a = true)
    (hTop : ∃ a ∈ A, p a = true ∧ q a = true) :
    A.length < 2 * freq A p ∨ A.length < 2 * freq A q := by
  have hz : freq A (neither p q) = 0 := by
    apply freq_zero
    intro a ha
    rcases hCover a ha with e | e <;> simp [neither, e]
  have hP : 0 < freq A (joint p q) := by
    apply freq_pos
    obtain ⟨a,ha,hp,hq⟩ := hTop
    exact ⟨a,ha,by simp [joint,hp,hq]⟩
  have hh := joint_identity A p q
  omega

end FranklAcceptancePair
#print axioms FranklAcceptancePair.pair_balance
#print axioms FranklAcceptancePair.two_point_transversal

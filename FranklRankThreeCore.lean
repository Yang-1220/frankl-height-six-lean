import Lean.Elab.Tactic.Omega
import Init.Data.List.Lemmas

namespace FranklRankThreeCore
variable {V W : Type}

def count (xs : List V) (f : V → Nat) : Nat := (xs.map f).sum

theorem count_add (xs : List V) (f g : V → Nat) :
    count xs (fun x => f x + g x) = count xs f + count xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [count, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem count_swap (xs : List V) (ys : List W) (e : V → W → Nat) :
    count xs (fun x => count ys (e x)) = count ys (fun y => count xs (fun x => e x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [count] using ih
  | cons x xs ih =>
    have hh : (fun y => count (x :: xs) (fun z => e z y)) =
        (fun y => e x y + count xs (fun z => e z y)) := by
      funext y
      rfl
    rw [hh, count_add, ← ih]
    rfl

theorem count_le (xs : List V) (f g : V → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : count xs f ≤ count xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [count, List.map_cons, List.sum_cons] at hr ⊢
    omega

theorem count_lt (xs : List V) (f g : V → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) (hs : ∃ x ∈ xs, f x < g x) :
    count xs f < count xs g := by
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    have hw := h x (by simp)
    have ht : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (by simp [hy])
    obtain ⟨a, ha, hlt⟩ := hs
    rcases List.mem_cons.mp ha with rfl | ha
    · have hr := count_le xs f g ht
      simp only [count, List.map_cons, List.sum_cons] at hr ⊢
      omega
    · have hr := ih ht ⟨a, ha, hlt⟩
      simp only [count, List.map_cons, List.sum_cons] at hr ⊢
      omega

def incoming (xs : List V) (e : V → V → Nat) (a : V) : Nat :=
  count xs (fun b => e b a)

def outgoing (xs : List V) (e : V → V → Nat) (a : V) : Nat :=
  count xs (e a)

/-- Finite directed numerical transfer; antisymmetry of the total in/out sums
    requires no finiteness premise on the ambient type. Distinctness of
    listed vertices is supplied by the separate geometry adapter. -/
theorem no_balance
    (xs : List V) (e : V → V → Nat) (n : Nat)
    (size defect labels paid low up : V → Nat)
    (hsize : ∀ a ∈ xs, defect a ≤ size a)
    (hstrict : ∃ a ∈ xs, defect a < size a)
    (hlabels : ∀ a ∈ xs, labels a + size a ≤ n)
    (hlow : ∀ a ∈ xs, n + 1 + paid a + incoming xs e a ≤ low a + defect a)
    (hbal : ∀ a ∈ xs, low a ≤ up a)
    (hup : ∀ a ∈ xs, up a ≤ 1 + labels a + paid a + outgoing xs e a) :
    False := by
  have hlocal : ∀ a ∈ xs, size a + incoming xs e a ≤ defect a + outgoing xs e a := by
    intro a ha
    have h₁ := hlabels a ha
    have h₂ := hlow a ha
    have h₃ := hbal a ha
    have h₄ := hup a ha
    omega
  have hweak : ∀ a ∈ xs, incoming xs e a ≤ outgoing xs e a := by
    intro a ha
    have h₁ := hlocal a ha
    have h₂ := hsize a ha
    omega
  have hstrong : ∃ a ∈ xs, incoming xs e a < outgoing xs e a := by
    obtain ⟨a, ha, hlt⟩ := hstrict
    refine ⟨a, ha, ?_⟩
    have h₁ := hlocal a ha
    omega
  have hlt := count_lt xs (incoming xs e) (outgoing xs e) hweak hstrong
  have hEq : count xs (incoming xs e) = count xs (outgoing xs e) :=
    count_swap xs xs (fun a b => e b a)
  omega

end FranklRankThreeCore
#print axioms FranklRankThreeCore.no_balance

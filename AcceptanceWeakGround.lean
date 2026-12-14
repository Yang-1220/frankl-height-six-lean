import AcceptanceProfiles

/-! Minimum number of active columns. No fixed ground size or row order.
The row list represents a family extensionally via FranklProfile.valid. -/
namespace FranklWeakGround
open FranklProfile Classical
noncomputable section

abbrev Row := List Word
abbrev Rows := List Row

def Ground (T : Rows) (U : Row) : Prop :=
  U.Nodup ∧ ∀ x, x ∈ U ↔ x ∈ T.flatten

def Bad (T : Rows) : Prop :=
  valid readWord T ∧ ∀ x, 2 * occ readWord T x ≤ T.length

def Minimal (T : Rows) (U : Row) : Prop :=
  Bad T ∧ Ground T U ∧ ∀ S V, Bad S → Ground S V → U.length ≤ V.length

theorem ground_exists (T : Rows) : ∃ U, Ground T U := by
  unfold Ground
  generalize T.flatten = A
  induction A with
  | nil => exact ⟨[], by simp⟩
  | cons a A ih =>
    obtain ⟨U, hu, h⟩ := ih
    by_cases ha : a ∈ U
    · refine ⟨U, hu, ?_⟩
      intro x
      rw [List.mem_cons, ← h]
      exact ⟨Or.inr, fun t => t.elim (fun e => e.symm ▸ ha) id⟩
    · exact ⟨a :: U, List.nodup_cons.mpr ⟨ha, hu⟩, fun x => by simp only [List.mem_cons, h]⟩

theorem exists_minimal {T : Rows} (h : Bad T) : ∃ S V, Minimal S V := by
  obtain ⟨U, hu⟩ := ground_exists T
  suffices ∀ n : Nat, ∀ A B, Bad A → Ground A B → B.length = n →
      ∃ S V, Minimal S V from this U.length T U h hu rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A B ha hb he
    by_cases hm : ∀ S V, Bad S → Ground S V → B.length ≤ V.length
    · exact ⟨A, B, ha, hb, hm⟩
    · apply Classical.byContradiction
      intro hn
      apply hm
      intro S V hs hv
      exact Nat.le_of_not_gt (fun hlt => hn (ih V.length (he ▸ hlt) S V hs hv rfl))

def cut (s : Word) (r : Row) : Row := r.filter (fun x => decide (x ≠ s))
def project (s : Word) (T : Rows) : Rows := T.map (cut s)
def Faithful (s : Word) (T : Rows) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, (∀ x, x ∈ cut s a ↔ x ∈ cut s b) → a = b

theorem cut_mem {x s : Word} {a : Row} :
    x ∈ cut s a ↔ x ∈ a ∧ x ≠ s := by simp [cut]
theorem ground_cut {T : Rows} {U : Row} (s : Word) (h : Ground T U) :
    Ground (project s T) (cut s U) := by
  refine ⟨h.1.sublist List.filter_sublist, ?_⟩
  intro x
  rw [cut_mem, h.2 x, List.mem_flatten, List.mem_flatten]
  constructor
  · rintro ⟨⟨a, ha, hx⟩, hne⟩
    exact ⟨cut s a, List.mem_map.mpr ⟨a, ha, rfl⟩, cut_mem.mpr ⟨hx, hne⟩⟩
  · rintro ⟨b, hb, hx⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨⟨a, ha, (cut_mem.mp hx).1⟩, (cut_mem.mp hx).2⟩

theorem ground_lt {s : Word} {U : Row} (hs : s ∈ U) :
    (cut s U).length < U.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨s, hs, by simp⟩

theorem occ_keep (T : Rows) {x s : Word} (hne : x ≠ s) :
    occ readWord (project s T) x = occ readWord T x := by
  unfold occ project
  rw [List.countP_map]
  apply List.countP_congr
  intro a _
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact ⟨fun t => (cut_mem.mp t).1, fun t => cut_mem.mpr ⟨t, hne⟩⟩

theorem occ_drop (T : Rows) (s : Word) :
    occ readWord (project s T) s = 0 := by
  unfold occ project
  rw [List.countP_map]
  apply List.countP_eq_zero.mpr
  intro a _
  simp [readWord, cut_mem]

theorem union_cut {a b c : Row} (s : Word) (h : unionRow readWord a b c) :
    unionRow readWord (cut s a) (cut s b) (cut s c) := by
  intro x
  unfold readWord at *
  simp only [cut_mem, h x, or_and_right]

theorem sub_cut {T : Rows} {s : Word} (h : valid readWord T) (hi : Faithful s T)
    {a b : Row} (ha : a ∈ T) (hb : b ∈ T) :
    sub readWord (cut s a) (cut s b) ↔ sub readWord a b := by
  constructor
  · intro hs
    obtain ⟨c, hc, hu⟩ := h.2.2.2.2.1 a ha b hb
    have he : c = b := by
      apply hi c hc b hb
      intro x
      rw [show x ∈ cut s c ↔ x ∈ cut s a ∨ x ∈ cut s b from union_cut s hu x]
      exact ⟨fun t => t.elim (hs x) id, Or.inr⟩
    subst c
    exact fun x hx => (hu x).mpr (Or.inl hx)
  · intro hs x hx
    exact cut_mem.mpr ⟨hs x (cut_mem.mp hx).1, (cut_mem.mp hx).2⟩

theorem strict_cut {T : Rows} {s : Word} (h : valid readWord T) (hi : Faithful s T)
    {a b : Row} (ha : a ∈ T) (hb : b ∈ T) :
    strict readWord (cut s a) (cut s b) ↔ strict readWord a b := by
  unfold strict
  rw [sub_cut h hi ha hb, sub_cut h hi hb ha]

theorem nonempty_cut {T : Rows} {s : Word} (h : Bad T) (hi : Faithful s T)
    {a : Row} (ha : a ∈ T) : ∃ x, x ∈ cut s a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x, hx⟩ := h.1.2.2.1 a ha
  have he : occ readWord T x = T.length := by
    apply List.countP_eq_length.mpr
    intro b hb
    have hs : sub readWord (cut s a) (cut s b) := fun y hy => False.elim (hn ⟨y, hy⟩)
    exact decide_eq_true ((sub_cut h.1 hi ha hb).mp hs x hx)
  have hu := h.2 x
  have ht := List.length_pos_iff.mpr h.1.1
  omega

theorem bad_cut {T : Rows} {s : Word} (h : Bad T) (hi : Faithful s T) :
    Bad (project s T) := by
  obtain ⟨hn, hd, _, _, hu, h7⟩ := h.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [project] using hn
  · exact nodup_map_on T (cut s) hd (fun a ha b hb e => hi a ha b hb (fun x => by rw [e]))
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact nonempty_cut h hi ha
  · intro r hr t ht he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact congrArg (cut s) (hi a ha b hb he)
  · intro r hr t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c, hc, hj⟩ := hu a ha b hb
    exact ⟨cut s c, List.mem_map.mpr ⟨c, hc, rfl⟩, union_cut s hj⟩
  · intro r hr t ht u hu' v hv w hw y hy z hz h1 h2 h3 h4 h5 h6
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu'
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
    exact h7 a ha b hb c hc d hd' e he f hf g hg
      ((strict_cut h.1 hi ha hb).mp h1) ((strict_cut h.1 hi hb hc).mp h2)
      ((strict_cut h.1 hi hc hd').mp h3) ((strict_cut h.1 hi hd' he).mp h4)
      ((strict_cut h.1 hi he hf).mp h5) ((strict_cut h.1 hi hf hg).mp h6)
  · intro x
    have hl : (project s T).length = T.length := by simp [project]
    rw [hl]
    by_cases hx : x = s
    · subst x
      rw [occ_drop]
      simp
    · rw [occ_keep T hx]
      exact h.2 x

theorem not_faithful {T : Rows} {U : Row} (hm : Minimal T U) {s : Word}
    (hs : s ∈ T.flatten) : ¬ Faithful s T := by
  intro hi
  have le := hm.2.2 _ _ (bad_cut hm.1 hi) (ground_cut s hm.2.1)
  exact Nat.not_le_of_gt (ground_lt ((hm.2.1.2 s).mpr hs)) le

theorem twin_faithful {T : Rows} (h : valid readWord T) {s t : Word}
    (hne : s ≠ t) (ht : ∀ r ∈ T, s ∈ r ↔ t ∈ r) : Faithful s T := by
  intro a ha b hb he
  apply h.2.2.2.1 a ha b hb
  have away : ∀ x, x ≠ s → (x ∈ a ↔ x ∈ b) := by
    intro x hx
    simpa [cut_mem, hx] using he x
  intro x
  by_cases hx : x = s
  · subst x
    exact (ht a ha).trans ((away t (Ne.symm hne)).trans (ht b hb).symm)
  · exact away x hx

theorem separated {T : Rows} {U : Row} (hm : Minimal T U) :
    ∀ x ∈ T.flatten, ∀ y ∈ T.flatten, (∀ r ∈ T, x ∈ r ↔ y ∈ r) → x = y := by
  intro x hx y _ ht
  exact Classical.byContradiction (fun hn =>
    not_faithful hm hx (twin_faithful hm.1.1 hn ht))

theorem minimal_collision {T : Rows} {U : Row} (hm : Minimal T U) {s : Word}
    (hs : s ∈ T.flatten) :
    ∃ a ∈ T, ∃ b ∈ T, s ∉ a ∧ s ∈ b ∧ ∀ x, x ∈ b ↔ x ∈ a ∨ x = s := by
  apply Classical.byContradiction
  intro hn
  apply not_faithful hm hs
  intro a ha b hb he
  have away : ∀ x, x ≠ s → (x ∈ a ↔ x ∈ b) := by
    intro x hx
    simpa [cut_mem, hx] using he x
  apply hm.1.1.2.2.2.1 a ha b hb
  intro x
  by_cases hx : x = s
  · subst x
    constructor
    · intro hsa
      apply Classical.byContradiction
      intro hsb
      apply hn
      refine ⟨b, hb, a, ha, hsb, hsa, ?_⟩
      intro y
      by_cases hy : y = s
      · subst y; simpa [readWord] using hsa
      · simpa only [hy, or_false] using away y hy
    · intro hsb
      apply Classical.byContradiction
      intro hsa
      apply hn
      refine ⟨a, ha, b, hb, hsa, hsb, ?_⟩
      intro y
      by_cases hy : y = s
      · subst y; simpa [readWord] using hsb
      · simpa only [hy, or_false] using (away y hy).symm
  · exact away x hx

theorem minimal_collision_away {T : Rows} {U : Row} (hm : Minimal T U) :
    ∀ s ∈ T.flatten, ∃ a ∈ T, ∃ b ∈ T, s ∉ a ∧ s ∈ b ∧ ∀ x, x ≠ s → (x ∈ a ↔ x ∈ b) := by
  intro s hs
  obtain ⟨a, ha, b, hb, hna, hyb, he⟩ := minimal_collision hm hs
  refine ⟨a, ha, b, hb, hna, hyb, ?_⟩
  intro x hx
  simpa only [hx, or_false] using (he x).symm

universe u v
theorem reduce_to_minimal {α : Type u} {β : Type v} (I : α → β → Prop) (A : List β)
    (h : valid I A) (step : ∀ T U, Minimal T U → False) :
    ∃ x, A.length < 2 * occ I A x := by
  apply (majority_iff I A).mp
  apply Classical.byContradiction
  intro hn
  have hb : Bad (image I A) := ⟨valid_image I A h, fun x =>
    Nat.le_of_not_gt (fun hx => hn ⟨x, hx⟩)⟩
  obtain ⟨T, U, hm⟩ := exists_minimal hb
  exact step T U hm

#print axioms exists_minimal
#print axioms ground_cut
#print axioms ground_lt
#print axioms occ_keep
#print axioms occ_drop
#print axioms union_cut
#print axioms strict_cut
#print axioms nonempty_cut
#print axioms bad_cut
#print axioms separated
#print axioms minimal_collision
#print axioms minimal_collision_away
#print axioms reduce_to_minimal

end
end FranklWeakGround

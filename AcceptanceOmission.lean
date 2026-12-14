import AcceptanceGenerators
import AcceptanceProfiles

namespace FApprovalR03
open FranklProfile FranklGenerators Classical
noncomputable section
def omission (T : List (List Word)) (r : List Word) : Region Word :=
  fun w => w ∈ T.flatten ∧ w ∉ r
def family (T : List (List Word)) (D : Region Word) : Prop :=
  ∃ r ∈ T, D = omission T r
variable {T : List (List Word)}
theorem anti {a b : List Word} (_ha : a ∈ T) (hb : b ∈ T) :
    Incl (omission T a) (omission T b) ↔ sub readWord b a := by
  constructor
  · intro h w hw
    apply Classical.byContradiction
    intro hn
    exact (h w ⟨List.mem_flatten.mpr ⟨b,hb,hw⟩, hn⟩).2 hw
  · intro h w hw
    exact ⟨hw.1, fun hm => hw.2 (h w hm)⟩

theorem strict_anti {a b : List Word} (ha : a ∈ T) (hb : b ∈ T)
    (h : Proper (omission T a) (omission T b)) : strict readWord b a := by
  refine ⟨(anti ha hb).mp h.1, ?_⟩
  intro bad
  exact h.2 (incl_antisymm h.1 ((anti hb ha).mpr bad))

theorem noSeven (ht : valid readWord T) : NoSeven (family T) := by
  rintro A B C D E H K ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
    ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ hab hbc hcd hde hef hfg
  exact ht.2.2.2.2.2 g hg f hf e he d hd c hc b hb a ha
    (strict_anti hf hg hfg) (strict_anti he hf hef) (strict_anti hd he hde)
    (strict_anti hc hd hcd) (strict_anti hb hc hbc) (strict_anti ha hb hab)

theorem inter (ht : valid readWord T) : InterClosed (family T) := by
  rintro A B ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  obtain ⟨c,hc,h⟩ := ht.2.2.2.2.1 a ha b hb
  refine ⟨c,hc,?_⟩
  funext w
  apply propext
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁.1, fun hw => ((h w).mp hw).elim h₁.2 h₂.2⟩
  · intro hw
    exact ⟨⟨hw.1, fun h₁ => hw.2 ((h w).mpr (Or.inl h₁))⟩,
           ⟨hw.1, fun h₂ => hw.2 ((h w).mpr (Or.inr h₂))⟩⟩

theorem cost_three (ht : valid readWord T)
    {A M : Region Word} (hr : Depth (family T) A 2) (hM : family T M)
    (ha : Incl A M) :
    ∃ K, Minimum (family T) A M K ∧ K.Nodup ∧ K.length ≤ 3 ∧
      (∀ x ∈ K, M x) ∧ (∀ x ∈ K, ¬ A x) ∧ cl (family T) (withLabels A K) = M := by
  apply finite_cost_three (family T) (inter ht) (T.map (omission T)) _ (noSeven ht)
    hr hM ha (T.flatten.filter (fun w => decide (M w)))
  · intro x
    rw [List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      obtain ⟨r,_,he⟩ := hM
      refine ⟨?_,hx⟩
      rw [he] at hx
      exact hx.1
    · exact And.right
  · rintro D ⟨r,hr',rfl⟩
    exact List.mem_map.mpr ⟨r, hr', rfl⟩

/-- Direct closure-cost connector from arbitrary incidence data. -/
theorem profile_cost_three {α : Type _} {β : Type _}
    (I : α → β → Prop) (L : List β) (h : valid I L)
    {A M : Region Word} (hr : Depth (family (image I L)) A 2)
    (hM : family (image I L) M) (ha : Incl A M) :
    ∃ K, Minimum (family (image I L)) A M K ∧ K.Nodup ∧ K.length ≤ 3 ∧
      (∀ x ∈ K, M x) ∧ (∀ x ∈ K, ¬ A x) ∧ cl (family (image I L)) (withLabels A K) = M :=
  cost_three (valid_image I L h) hr hM ha
/-- Specialization to actual predicates: row separation is extensional equality,
    not any assumption of point separation. The finite conclusion stays pending. -/
theorem reduce_predicates {α : Type _}
    (finite_step : ∀ T : List (List Word), valid readWord T → bounded T →
      ∃ w, T.length < 2 * occ readWord T w)
    (L : List (α → Prop)) (hne : L ≠ []) (hd : L.Nodup)
    (hset : ∀ a ∈ L, ∃ x, a x)
    (hunion : ∀ a ∈ L, ∀ b ∈ L, (fun x => a x ∨ b x) ∈ L)
    (hheight : NoSeven (fun r => r ∈ L)) :
    ∃ x, L.length < 2 * occ (fun y a => a y) L x := by
  apply reduce_to_words (fun y a => a y) L finite_step
  refine ⟨hne, hd, hset, ?_, ?_, ?_⟩
  · intro a ha b hb h
    exact funext (fun x => propext (h x))
  · intro a ha b hb
    exact ⟨_, hunion a ha b hb, fun _ => Iff.rfl⟩
  · have hs : ∀ a b : α → Prop, strict (fun y r => r y) a b → Proper a b := by
      intro a b h
      refine ⟨h.1, ?_⟩
      intro e
      subst b
      exact h.2 (fun _ hx => hx)
    intro a ha b hb c hc d hd' e he f hf g hg h₁ h₂ h₃ h₄ h₅ h₆
    exact hheight a b c d e f g ha hb hc hd' he hf hg
      (hs a b h₁) (hs b c h₂) (hs c d h₃) (hs d e h₄) (hs e f h₅) (hs f g h₆)

end
end FApprovalR03
#print axioms FApprovalR03.cost_three

#print axioms FApprovalR03.profile_cost_three

#print axioms FApprovalR03.reduce_predicates

import Std

/-! A finite incidence reduction over an arbitrary ambient type. No Mathlib.
Rows can be arbitrary objects; only their incidence relation is used.
Distinct points with the same incidence column collapse to a single word.
The transformed family has actual list-valued rows on a finite ground. -/

namespace FranklProfile
open Classical
noncomputable section
universe u v
variable {α : Type u} {β : Type v}

abbrev Word := List Bool

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

theorem words_mem (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    cases b <;> simp [words, ih]

theorem words_len (n : Nat) : (words n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem nodup_map_on {X : Type u} {Y : Type v} (L : List X) (f : X → Y)
    (hd : L.Nodup)
    (hi : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hba := hi b (by simp [hb]) a (by simp) he
      exact ha (hba ▸ hb)
    · exact ih ht (fun b hb c hc => hi b (by simp [hb]) c (by simp [hc]))

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply List.nodup_append.mpr
    constructor
    · exact nodup_map_on _ _ ih (by intro a _ b _ h; exact (List.cons.inj h).2)
    constructor
    · exact nodup_map_on _ _ ih (by intro a _ b _ h; exact (List.cons.inj h).2)
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simp

def code (I : α → β → Prop) (L : List β) (x : α) : Word :=
  L.map (fun a => decide (I x a))

def hit (I : α → β → Prop) (L : List β) (w : Word) (a : β) : Prop :=
  ∃ x, code I L x = w ∧ I x a

def row (I : α → β → Prop) (L : List β) (a : β) : List Word :=
  (words L.length).filter (fun w => decide (hit I L w a))

def image (I : α → β → Prop) (L : List β) : List (List Word) :=
  L.map (row I L)

def occ (I : α → β → Prop) (L : List β) (x : α) : Nat :=
  L.countP (fun a => decide (I x a))

def readWord (w : Word) (r : List Word) : Prop := w ∈ r

def sub (I : α → β → Prop) (a b : β) : Prop := ∀ x, I x a → I x b
def strict (I : α → β → Prop) (a b : β) : Prop := sub I a b ∧ ¬ sub I b a
def unionRow (I : α → β → Prop) (a b c : β) : Prop :=
  ∀ x, I x c ↔ I x a ∨ I x b

variable (I : α → β → Prop) (L : List β)

theorem row_nodup (a : β) : (row I L a).Nodup :=
  (words_nodup L.length).sublist (List.filter_sublist)

theorem row_mem (a : β) (w : Word) :
    w ∈ row I L a ↔ ∃ x, code I L x = w ∧ I x a := by
  simp only [row, List.mem_filter]
  constructor
  · exact fun h => of_decide_eq_true h.2
  · rintro ⟨x, rfl, hx⟩
    have hw := words_mem (code I L x)
    have hlen : (code I L x).length = L.length := by simp [code]
    rw [hlen] at hw
    exact ⟨hw, decide_eq_true (show hit I L (code I L x) a from ⟨x, rfl, hx⟩)⟩

theorem recover (x : α) {a : β} (ha : a ∈ L) :
    code I L x ∈ row I L a ↔ I x a := by
  rw [row_mem]
  constructor
  · rintro ⟨y, he, hy⟩
    unfold code at he
    have e := List.map_inj_left.mp he a ha
    exact of_decide_eq_true (e ▸ (decide_eq_true hy))
  · exact fun h => ⟨x, rfl, h⟩

theorem nonempty_iff (a : β) :
    (∃ w, w ∈ row I L a) ↔ ∃ x, I x a := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, _, hx⟩ := (row_mem I L a w).mp hw
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨code I L x, (row_mem I L a _).mpr ⟨x, rfl, hx⟩⟩

theorem sub_iff {a b : β} (ha : a ∈ L) (hb : b ∈ L) :
    sub readWord (row I L a) (row I L b) ↔ sub I a b := by
  constructor
  · exact fun h x hx => (recover I L x hb).mp (h _ ((recover I L x ha).mpr hx))
  · intro h w hw
    obtain ⟨x, he, hx⟩ := (row_mem I L a w).mp hw
    exact (row_mem I L b w).mpr ⟨x, he, h x hx⟩

theorem strict_iff {a b : β} (ha : a ∈ L) (hb : b ∈ L) :
    strict readWord (row I L a) (row I L b) ↔ strict I a b := by
  unfold strict
  rw [sub_iff I L ha hb, sub_iff I L hb ha]

theorem union_iff {a b c : β} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    unionRow readWord (row I L a) (row I L b) (row I L c) ↔ unionRow I a b c := by
  constructor
  · intro h x
    have h' := h (code I L x)
    unfold readWord at h'
    rwa [recover I L x hc, recover I L x ha, recover I L x hb] at h'
  · intro h w
    unfold readWord
    rw [row_mem, row_mem, row_mem]
    constructor
    · rintro ⟨x, he, hx⟩
      rcases (h x).mp hx with h1 | h2
      · exact Or.inl ⟨x, he, h1⟩
      · exact Or.inr ⟨x, he, h2⟩
    · rintro (⟨x, he, hx⟩ | ⟨x, he, hx⟩)
      · exact ⟨x, he, (h x).mpr (Or.inl hx)⟩
      · exact ⟨x, he, (h x).mpr (Or.inr hx)⟩

theorem occ_eq (x : α) :
    occ readWord (image I L) (code I L x) = occ I L x := by
  unfold occ image
  rw [List.countP_map]
  apply List.countP_congr
  intro a ha
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact recover I L x ha

theorem occ_pos_lifts {w : Word} (h : 0 < occ readWord (image I L) w) :
    ∃ x, code I L x = w ∧ occ I L x = occ readWord (image I L) w := by
  obtain ⟨r, hr, hw⟩ := List.countP_pos_iff.mp h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  have hmem : readWord w (row I L a) := of_decide_eq_true hw
  obtain ⟨x, he, _⟩ := (row_mem I L a w).mp hmem
  subst w
  exact ⟨x, rfl, (occ_eq I L x).symm⟩

theorem image_nodup (hd : L.Nodup)
    (hext : ∀ a ∈ L, ∀ b ∈ L, (∀ x, I x a ↔ I x b) → a = b) :
    (image I L).Nodup := by
  refine nodup_map_on L (row I L) hd ?_
  intro a ha b hb hab
  apply hext a ha b hb
  intro x
  rw [← recover I L x ha, ← recover I L x hb, hab]

theorem majority_iff :
    (∃ w, (image I L).length < 2 * occ readWord (image I L) w) ↔
      ∃ x, L.length < 2 * occ I L x := by
  have hlen : (image I L).length = L.length := by simp [image]
  constructor
  · rintro ⟨w, hw⟩
    have hp : 0 < occ readWord (image I L) w := by omega
    obtain ⟨x, _, he⟩ := occ_pos_lifts I L hp
    exact ⟨x, by omega⟩
  · rintro ⟨x, hx⟩
    exact ⟨code I L x, by rw [hlen, occ_eq]; exact hx⟩

def valid (J : α → β → Prop) (T : List β) : Prop :=
  T ≠ [] ∧ T.Nodup ∧
  (∀ a ∈ T, ∃ x, J x a) ∧
  (∀ a ∈ T, ∀ b ∈ T, (∀ x, J x a ↔ J x b) → a = b) ∧
  (∀ a ∈ T, ∀ b ∈ T, ∃ c ∈ T, unionRow J a b c) ∧
  (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, ∀ e ∈ T, ∀ f ∈ T, ∀ g ∈ T,
    strict J a b → strict J b c → strict J c d → strict J d e →
      strict J e f → strict J f g → False)

theorem valid_image (h : valid I L) : valid readWord (image I L) := by
  obtain ⟨hn, hd, hne, hext, hu, h7⟩ := h
  refine ⟨?_, image_nodup I L hd hext, ?_, ?_, ?_, ?_⟩
  · cases L with
    | nil => exact False.elim (hn rfl)
    | cons a T => simp [image]
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (nonempty_iff I L a).mpr (hne a ha)
  · intro r hr s hs he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    have hab : a = b := by
      apply hext a ha b hb
      intro x
      rw [← recover I L x ha, ← recover I L x hb]
      exact he (code I L x)
    rw [hab]
  · intro r hr s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c, hc, hjoin⟩ := hu a ha b hb
    exact ⟨row I L c, List.mem_map.mpr ⟨c, hc, rfl⟩,
      (union_iff I L ha hb hc).mpr hjoin⟩
  · intro r hr s hs t ht m hm n hn' p hp q hq h1 h2 h3 h4 h5 h6
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
    exact h7 a ha b hb c hc d hd' e he f hf g hg
      ((strict_iff I L ha hb).mp h1) ((strict_iff I L hb hc).mp h2)
      ((strict_iff I L hc hd').mp h3) ((strict_iff I L hd' he).mp h4)
      ((strict_iff I L he hf).mp h5) ((strict_iff I L hf hg).mp h6)

def bounded (T : List (List Word)) : Prop :=
  ∀ r ∈ T, r.Nodup ∧ ∀ w ∈ r, w ∈ words T.length

theorem bounded_image : bounded (image I L) := by
  intro r hr
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨row_nodup I L a, ?_⟩
  intro w hw
  have hh := (List.mem_filter.mp hw).1
  have hlen : (image I L).length = L.length := by simp [image]
  rw [hlen]
  exact hh

/-- Conditional transfer from finite Boolean incidence families, not a proof of
    the finite geometric case. The latter is an explicit theorem parameter. -/
theorem reduce_to_words
    (finite_step : ∀ T : List (List Word), valid readWord T → bounded T →
      ∃ w, T.length < 2 * occ readWord T w) (h : valid I L) :
    ∃ x, L.length < 2 * occ I L x :=
  (majority_iff I L).mp (finite_step _ (valid_image I L h) (bounded_image I L))

#print axioms words_len
#print axioms words_nodup
#print axioms nonempty_iff
#print axioms sub_iff
#print axioms strict_iff
#print axioms union_iff
#print axioms occ_eq
#print axioms majority_iff
#print axioms valid_image
#print axioms bounded_image
#print axioms reduce_to_words

end
end FranklProfile

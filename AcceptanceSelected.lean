import AcceptanceSingle

/-! Section 4, selected single-hit options at a common target line and join.
    The global preference order and its minimization are explicit inputs.
    No counting or rank-four spare construction is used here. -/
namespace FranklSelected
open FranklGenerators FranklDouble FranklSingle
universe u
variable {α : Type u} {F : Region α → Prop}
variable {A M R T B U : Region α} {g q u v w p x y z : α}

abbrev Preference (α : Type u) := Region α → Region α → Prop
variable {lt : Preference α}

/-- Only comparisons between supported rank-four closures are required. -/
structure Order4 (F : Region α → Prop) (lt : Preference α) : Prop where
  irref : ∀ X, Exact F X 4 → ¬ lt X X
  total : ∀ X Y, Exact F X 4 → Exact F Y 4 → X ≠ Y → lt X Y ∨ lt Y X
  trans : ∀ X Y Z, Exact F X 4 → Exact F Y 4 → Exact F Z 4 →
    lt X Y → lt Y Z → lt X Z

/-- Minimal among all single-hit choices at the same source, in either orientation. -/
def Least (F : Region α → Prop) (lt : Preference α) (A M R : Region α) (g q : α) :=
  ∀ T, Source F A M T g q ∨ Source F A M T q g → ¬ lt T R

/-- A selected cyclic option. It is enough that each occurrence admit
    its own generator; a common generator per R is not needed here. -/
def AtLine (F : Region α → Prop) (lt : Preference α) (B M R : Region α) (u q : α) :=
  ∃ A g v w, Source F A M R g q ∧ Least F lt A M R g q ∧
    tri F u v w = R ∧ span2 F u q = B

/-- A group has two distinct outside endpoints at this same line and join. -/
def Noisy (F : Region α → Prop) (lt : Preference α) (B M R : Region α) :=
  ∃ u q x p, AtLine F lt B M R u q ∧ AtLine F lt B M R x p ∧ q ≠ p

def Active (F : Region α → Prop) (lt : Preference α) (B M R : Region α) :=
  ∃ u q, AtLine F lt B M R u q

private theorem tri_pts (h : tri F u v w = R) : R u ∧ R v ∧ R w := by
  rw [← h]
  exact ⟨extensive F (labels [u,v,w]) _ (by simp [labels]),
    extensive F (labels [u,v,w]) _ (by simp [labels]),
    extensive F (labels [u,v,w]) _ (by simp [labels])⟩

/-- A cost-three source can replace its global rank-four closure by any
    triple-generated rank-four subclosure of M missing q. Priority forces g. -/
theorem alternative (s : Source F A M R g q)
    (ht : Exact F T 4) (hi : Incl T M) (hn : ¬ T q)
    (he : tri F x y z = T) : Source F A M T g q := by
  have hq := s.endpoints.2
  have hmq := s.base_le q hq
  have hsub : Incl (add T q) M := fun i h => h.elim (hi i) (fun e => e.symm ▸ hmq)
  have hc := s.hc _ ⟨M,s.target,hsub⟩
  have hproper : Proper T (step F T q) := by
    refine ⟨step_incl F _ _, ?_⟩
    intro eq
    exact hn (eq.symm ▸ (show step F T q q from extensive F _ _ (Or.inr rfl)))
  have h5 := Depth.next ht.1 hc hproper
  have heq : step F T q = M := by
    apply Classical.byContradiction
    intro bad
    have h6 := Depth.next h5 s.target ⟨(cl_le_iff F s.target).mpr hsub,bad⟩
    have := s.cap M _ h6
    omega
  have he' : cl F (labels [x,y,z]) = T := he
  have hl : Incl (labels [x,y,z]) M := by
    apply (cl_le_iff F s.target).mp
    rw [he']
    exact hi
  have hg := s.reaches hl (by
    intro D hD had hlD
    have htd := (cl_le_iff F hD).mpr hlD
    rw [he'] at htd
    have hmd : Incl M D := by
      rw [← heq]
      apply (cl_le_iff F hD).mpr
      intro i h
      exact h.elim (htd i) (fun e => e.symm ▸ had q hq)
    exact incl_trans s.sub hmd)
  obtain ⟨_,_,_,hm,_⟩ := s.witness
  have hmin : Minimum F A M [x,y,z] := ⟨hg,hm.2⟩
  have hpay := s.priority _ hmin
  rw [he'] at hpay
  exact ⟨s.hc,s.cap,s.hp,s.neq,s.line,s.base,s.target,⟨x,y,z,hmin,he⟩,
    hpay.resolve_right hn,hn,s.priority⟩

namespace AtLine
variable (r : AtLine F lt B M R u q)
include r

theorem rank : Exact F R 4 := by
  obtain ⟨_,_,_,_,s,_⟩ := r
  exact s.rank_four

theorem meet : B u ∧ R u ∧ B q ∧ ¬ R q ∧ ∀ t, B t → R t → t = u := by
  obtain ⟨_,_,_,_,s,_,h,e⟩ := r
  rw [← e]
  exact ⟨span2_left F _ _,(tri_pts h).1,span2_right F _ _,s.miss,(s.cyclic h).meet⟩

theorem intersection_unique (r' : AtLine F lt B M R v p) : u = v :=
  r'.meet.2.2.2.2 _ r.meet.1 r.meet.2.1

theorem later_endpoint (t : AtLine F lt B M T v p) (hr : lt R T) : p = u := by
  apply Classical.byContradiction
  intro hpu
  have hnp : ¬ R p := fun h => hpu (r.meet.2.2.2.2 p t.meet.2.2.1 h)
  obtain ⟨_,_,_,_,s,_,he,_⟩ := r
  obtain ⟨_,_,_,_,s',hl,_,_⟩ := t
  exact hl R (Or.inl (alternative s' s.rank_four s.sub hnp he)) hr

theorem different_meet (ord : Order4 F lt) (t : AtLine F lt B M T v p)
    (hne : R ≠ T) : u ≠ v := by
  intro eq
  rcases ord.total R T r.rank t.rank hne with h | h
  · have hpv := (r.later_endpoint t h).trans eq
    exact t.meet.2.2.2.1 (hpv.symm ▸ t.meet.2.1)
  · have hqu := (t.later_endpoint r h).trans eq.symm
    exact r.meet.2.2.2.1 (hqu.symm ▸ r.meet.2.1)

end AtLine

namespace Active
variable (r : Active F lt B M R)
include r

theorem rank : Exact F R 4 := by
  obtain ⟨_,_,h⟩ := r
  exact h.rank

theorem no_three_ordered (ord : Order4 F lt) (t : Active F lt B M T)
    (z : Active F lt B M U) (hrt : lt R T) (htu : lt T U) : False := by
  have hru := ord.trans R T U r.rank t.rank z.rank hrt htu
  have hne : R ≠ T := by
    intro h
    subst T
    exact ord.irref R r.rank hrt
  obtain ⟨_,_,hr⟩ := r
  obtain ⟨_,_,ht⟩ := t
  obtain ⟨_,_,hu⟩ := z
  exact hr.different_meet ord ht hne
    ((hr.later_endpoint hu hru).symm.trans (ht.later_endpoint hu htu))

/-- Pairwise different active closures at one recipient and join cannot form a triple. -/
theorem at_most_two (ord : Order4 F lt) (t : Active F lt B M T)
    (z : Active F lt B M U) : R = T ∨ R = U ∨ T = U := by
  by_cases hrt : R = T
  · exact Or.inl hrt
  by_cases hru : R = U
  · exact Or.inr (Or.inl hru)
  by_cases htu : T = U
  · exact Or.inr (Or.inr htu)
  apply False.elim
  have h1 := ord.total R T r.rank t.rank hrt
  have h2 := ord.total R U r.rank z.rank hru
  have h3 := ord.total T U t.rank z.rank htu
  rcases h1 with a|a
  · rcases h3 with b|b
    · exact r.no_three_ordered ord t z a b
    · rcases h2 with c|c
      · exact r.no_three_ordered ord z t c b
      · exact z.no_three_ordered ord r t c a
  · rcases h2 with b|b
    · exact t.no_three_ordered ord r z a b
    · rcases h3 with c|c
      · exact t.no_three_ordered ord z r c b
      · exact z.no_three_ordered ord t r c a

end Active

namespace Noisy
variable (h : Noisy F lt B M R)
include h

theorem active : Active F lt B M R := by
  obtain ⟨u,q,_,_,hr,_⟩ := h
  exact ⟨u,q,hr⟩

theorem no_predecessor (t : Active F lt B M T) : ¬ lt T R := by
  intro htr
  obtain ⟨_,_,_,_,h₁,h₂,hne⟩ := h
  obtain ⟨_,_,ht⟩ := t
  exact hne ((ht.later_endpoint h₁ htr).trans (ht.later_endpoint h₂ htr).symm)

theorem earliest (ord : Order4 F lt) (t : Active F lt B M T)
    (hne : R ≠ T) : lt R T :=
  (ord.total R T h.active.rank t.rank hne).resolve_right (h.no_predecessor t)

theorem unique (ord : Order4 F lt) (t : Noisy F lt B M T) : R = T := by
  apply Classical.byContradiction
  intro hne
  exact t.no_predecessor h.active (h.earliest ord t.active hne)

end Noisy

theorem clean_endpoint (hn : ¬ Noisy F lt B M R)
    (r : AtLine F lt B M R u q) (s : AtLine F lt B M R v p) : q = p :=
  Classical.byContradiction (fun h => hn ⟨u,q,v,p,r,s,h⟩)

/-- Clean incidence identifies the actual source line, not just a choice of labels. -/
theorem clean_source {A' : Region α} {g' : α}
    (hn : ¬ Noisy F lt B M R)
    (r : AtLine F lt B M R u q) (s : AtLine F lt B M R v p)
    (hr : Source F A M R g q) (hs : Source F A' M R g' p) : A = A' := by
  have he := clean_endpoint hn r s
  subst p
  exact (same_source hr hs).1.symm

/-- For any three clean incidences at B,M, two source lines coincide. -/
theorem clean_at_most_two {A' A'' : Region α} {g' g'' r : α}
    (ord : Order4 F lt)
    (hr : AtLine F lt B M R u q) (ht : AtLine F lt B M T v p)
    (hu : AtLine F lt B M U w r)
    (cr : ¬ Noisy F lt B M R) (ct : ¬ Noisy F lt B M T)
    (sr : Source F A M R g q) (st : Source F A' M T g' p)
    (su : Source F A'' M U g'' r) : A = A' ∨ A = A'' ∨ A' = A'' := by
  have har : Active F lt B M R := ⟨u,q,hr⟩
  have hat : Active F lt B M T := ⟨v,p,ht⟩
  have hau : Active F lt B M U := ⟨w,r,hu⟩
  rcases har.at_most_two ord hat hau with he|he|he
  · subst T
    exact Or.inl (clean_source cr hr ht sr st)
  · subst U
    exact Or.inr (Or.inl (clean_source cr hr hu sr su))
  · subst U
    exact Or.inr (Or.inr (clean_source ct ht hu st su))

/-- A schedule can use any subset of admissible incidences, e.g. a
    single fixed global generator for each rank-four closure. Noise must be
    measured in that subset, not inferred from hypothetical choices. -/
abbrev Schedule (α : Type u) := Region α → Region α → Region α → α → α → Prop
variable {J : Schedule α}
def Sound (F : Region α → Prop) (lt : Preference α) (J : Schedule α) : Prop :=
  ∀ B M R u q, J B M R u q → AtLine F lt B M R u q
def Busy (J : Schedule α) (B M R : Region α) : Prop :=
  ∃ u q v p, J B M R u q ∧ J B M R v p ∧ q ≠ p

theorem Busy.to_noisy (h : Busy J B M R) (hs : Sound F lt J) : Noisy F lt B M R := by
  obtain ⟨u,q,v,p,hr,ht,hne⟩ := h
  exact ⟨u,q,v,p,hs _ _ _ _ _ hr,hs _ _ _ _ _ ht,hne⟩

theorem Busy.unique (h : Busy J B M R) (hs : Sound F lt J) (ord : Order4 F lt)
    (h' : Busy J B M T) : R = T := (h.to_noisy hs).unique ord (h'.to_noisy hs)

theorem scheduled_clean_source {A' : Region α} {g' : α}
    (hn : ¬ Busy J B M R)
    (r : J B M R u q) (s : J B M R v p)
    (hr : Source F A M R g q) (hs : Source F A' M R g' p) : A = A' := by
  have he : q = p := Classical.byContradiction (fun h => hn ⟨u,q,v,p,r,s,h⟩)
  subst p
  exact (same_source hr hs).1.symm

theorem scheduled_clean_at_most_two {A' A'' : Region α} {g' g'' r : α}
    (ord : Order4 F lt) (hs : Sound F lt J)
    (hr : J B M R u q) (ht : J B M T v p) (hu : J B M U w r)
    (cr : ¬ Busy J B M R) (ct : ¬ Busy J B M T)
    (sr : Source F A M R g q) (st : Source F A' M T g' p)
    (su : Source F A'' M U g'' r) : A = A' ∨ A = A'' ∨ A' = A'' := by
  have har : Active F lt B M R := ⟨u,q,hs _ _ _ _ _ hr⟩
  have hat : Active F lt B M T := ⟨v,p,hs _ _ _ _ _ ht⟩
  have hau : Active F lt B M U := ⟨w,r,hs _ _ _ _ _ hu⟩
  rcases har.at_most_two ord hat hau with he|he|he
  · subst T
    exact Or.inl (scheduled_clean_source cr hr ht sr st)
  · subst U
    exact Or.inr (Or.inl (scheduled_clean_source cr hr hu sr su))
  · subst U
    exact Or.inr (Or.inr (scheduled_clean_source ct ht hu st su))

#print axioms Busy.unique
#print axioms scheduled_clean_at_most_two
#print axioms alternative
#print axioms AtLine.intersection_unique
#print axioms AtLine.later_endpoint
#print axioms AtLine.different_meet
#print axioms Active.at_most_two
#print axioms Noisy.earliest
#print axioms Noisy.unique
#print axioms clean_endpoint
#print axioms clean_source
#print axioms clean_at_most_two
end FranklSelected

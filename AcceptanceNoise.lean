import AcceptanceSingle

/-! Noisy single-hit groups: for k outside endpoints, construct k+1 distinct
rank-four join witnesses, then retain at least k-1 avoiding the fixed base.
This module does not assume or prove the global ordering of the groups. -/
namespace FranklNoise
open FranklGenerators FranklSingle FranklDouble
universe u
variable {α : Type u} {F : Region α → Prop}
variable {A A' M R B D : Region α} {g g' i j u v w t : α}

private theorem triple_le (h : F D) (hx : D t) (hy : D v) (hz : D w) :
    Incl (tri F t v w) D := by
  apply (cl_le_iff F h).mpr
  intro a ha
  simp [labels] at ha
  rcases ha with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

private theorem line_eq (hp : UniformPairs F) (hb : Exact F B 2)
    (hi : B i) (hj : B j) (hne : i ≠ j) : span2 F i j = B := by
  have hB := depth_closed F hb.1
  have hle := span2_le F hB hi hj
  have hd := hp _ _ hne ⟨B, hB, (cl_le_iff F hB).mp hle⟩
  apply Classical.byContradiction
  intro hn
  have := hb.2 _ (Depth.next hd.1 hB ⟨hle,hn⟩)
  omega

/-- Replacing u by j yields another local single-hit witness at i.
    It does not have to be the globally selected witness at i. -/
theorem switched
    (si : Source F A M R g i) (sj : Source F A' M R g' j)
    (he : tri F u v w = R) (hi : span2 F u i = B)
    (hj : span2 F u j = B) (hne : i ≠ j) :
    Source F A M (tri F j v w) g i ∧ span2 F j i = B := by
  have hb : Exact F B 2 := hi ▸ (si.cyclic he).line
  have hbi : B i := hi ▸ span2_right F u i
  have hbj : B j := hj ▸ span2_right F u j
  have hbu : B u := hi ▸ span2_left F u i
  have hji := line_eq si.hp hb hbj hbi hne.symm
  have hget : ∀ D, F D → D i → D j → D u := by
    intro T ht hti htj
    have h := span2_le F ht htj hti
    rw [hji] at h
    exact h u hbu
  have hv : M v := minimum_in_target F si.target (si.stable he) v (by simp)
  have hw : M w := minimum_in_target F si.target (si.stable he) w (by simp)
  have hmj := sj.base_le _ sj.endpoints.2
  have hmin : Minimum F A M [j,v,w] := by
    refine ⟨si.reaches ?_ ?_, (si.stable he).2⟩
    · intro z hz
      simp [labels] at hz
      rcases hz with rfl | rfl | rfl
      · exact hmj
      · exact hv
      · exact hw
    · intro T ht ha hl
      rw [← he]
      exact triple_le ht (hget T ht (ha i si.endpoints.2) (hl j (by simp [labels])))
        (hl v (by simp [labels])) (hl w (by simp [labels]))
  have hmiss : ¬ tri F j v w i := by
    intro h
    apply sj.no_two hv hw
    intro T ht ha htv htw
    have htj := ha j sj.endpoints.2
    have hti := triple_le ht htj htv htw i h
    rw [← he]
    exact triple_le ht (hget T ht hti htj) htv htw
  have hhit := (si.priority _ hmin).resolve_right hmiss
  exact ⟨⟨si.hc, si.cap, si.hp, si.neq, si.line, si.base, si.target,
    ⟨j,v,w,hmin,rfl⟩, hhit, hmiss, si.priority⟩, hji⟩

structure Witness (F : Region α → Prop) (M B D : Region α) (t v w : α) : Prop where
  rank : Exact F D 4
  point : B t ∧ D t
  meet : ∀ z, B z → D z → z = t
  join : cl F (merge B D) = M
  cost : Minimum F B M [v,w]

theorem witness_of_source (s : Source F A M R g i)
    (he : tri F u v w = R) (hb : span2 F u i = B) :
    Witness F M B R u v w := by
  subst B
  have c := s.cyclic he
  have hbm : Incl (span2 F u i) M := by
    rw [← c.cost.1]
    exact grow_incl F _ _
  have hle : Incl (merge (span2 F u i) R) M :=
    fun z hz => hz.elim (hbm z) (s.sub z)
  have hd := s.hc _ ⟨M,s.target,hle⟩
  have hx := extensive F (merge (span2 F u i) R)
  have hjoin := incl_antisymm ((cl_le_iff F s.target).mpr hle)
    (s.join_R hd (fun z hz => hx z (Or.inr hz)) (hx i (Or.inl (span2_right F u i))))
  have hu : R u := by rw [← he]; exact extensive F (labels [u,v,w]) _ (by simp [labels])
  exact ⟨s.rank_four, ⟨span2_left F u i, hu⟩, c.meet, hjoin, c.cost⟩

theorem switched_witness
    (si : Source F A M R g i) (sj : Source F A' M R g' j)
    (he : tri F u v w = R) (hi : span2 F u i = B)
    (hj : span2 F u j = B) (hne : i ≠ j) :
    Witness F M B (tri F j v w) j v w := by
  obtain ⟨s, eq⟩ := switched si sj he hi hj hne
  exact witness_of_source s rfl eq

theorem Witness.unpaid (h : Witness F M B D t v w) (hp : UniformPairs F)
    (hc : ClosedWhenGood F) (hM : F M) {N : Region α} {K : List α}
    (hn : F N) (hk : Minimum F B N K) (hlen : 2 ≤ K.length) :
    cl F (labels K) ≠ D := by
  intro he
  have hbn : Incl B N := by rw [← hk.1]; exact grow_incl F _ _
  have hdn : Incl D N := by
    rw [← he]
    exact (cl_le_iff F hn).mpr (minimum_in_target F hn hk)
  have hmn : Incl M N := by
    rw [← h.join]
    exact (cl_le_iff F hn).mpr (fun z hz => hz.elim (hbn z) (hdn z))
  have hdm : Incl D M := by
    rw [← h.join]
    exact fun z hz => extensive F _ z (Or.inr hz)
  have hbm : Incl B M := by rw [← h.cost.1]; exact grow_incl F _ _
  have hnm : Incl N M := by
    rw [← hk.1]
    apply (grow_le_iff F hM B K).mpr
    have hkd : Incl (labels K) D := by rw [← he]; exact extensive F _
    exact fun z hz => hz.elim (hbm z) (incl_trans hkd hdm z)
  have hmin := hk.2 [v,w] (h.cost.1.trans (incl_antisymm hmn hnm))
  change K.length ≤ 2 at hmin
  have hnod := minimum_nodup F hc hn hk
  cases K with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      have hy : ys = [] := by simpa using hmin
      subst ys
      have hxy : x ≠ y := by simpa using hnod
      have h2 := hp x y hxy ⟨N,hn,minimum_in_target F hn hk⟩
      rw [he] at h2
      have := h2.2 _ h.rank.1
      omega

def Group (F : Region α → Prop) (M R B : Region α) (u : α) (Q : List α) : Prop :=
  ∀ j ∈ Q, ∃ A g, Source F A M R g j ∧ span2 F u j = B

private theorem other_index {Q : List α} (hd : Q.Nodup) (hk : 2 ≤ Q.length)
    (j : α) : ∃ i ∈ Q, i ≠ j := by
  cases Q with
  | nil => simp at hk
  | cons x xs =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      have hxy : x ≠ y := fun e => (List.nodup_cons.mp hd).1 (by simp [e])
      by_cases hx : x = j
      · exact ⟨y, by simp, fun e => hxy (hx.trans e.symm)⟩
      · exact ⟨x, by simp, hx⟩

theorem all_witnesses {Q : List α} (grp : Group F M R B u Q)
    (he : tri F u v w = R) (hd : Q.Nodup) (hk : 2 ≤ Q.length) :
    (u :: Q).Nodup ∧
    ∀ t ∈ u :: Q, Witness F M B (tri F t v w) t v w := by
  have hu : R u := by rw [← he]; exact extensive F (labels [u,v,w]) _ (by simp [labels])
  constructor
  · refine List.nodup_cons.mpr ⟨?_,hd⟩
    intro h
    obtain ⟨_, _, s, _⟩ := grp u h
    exact s.miss hu
  intro t ht
  rcases List.mem_cons.mp ht with h | h
  · subst t
    obtain ⟨i, hi, _⟩ := other_index hd hk u
    obtain ⟨_, _, s, hb⟩ := grp i hi
    rw [he]
    exact witness_of_source s he hb
  · obtain ⟨i, hi, hne⟩ := other_index hd hk t
    obtain ⟨_, _, si, hbi⟩ := grp i hi
    obtain ⟨_, _, sj, hbj⟩ := grp t h
    exact switched_witness si sj he hbi hbj hne

private theorem map_nodup {β : Type u} (L : List α) (f : α → β)
    (hd : L.Nodup)
    (hi : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      have hyx := hi y (by simp [hy]) x (by simp) he
      exact hx (hyx ▸ hy)
    · exact ih ht (fun y hy z hz => hi y (by simp [hy]) z (by simp [hz]))

/-- The pool is an actual list of distinct rank-four flats. A pool element
    is disjoint from the two chosen endpoints, not from the entire line. -/
theorem noisy_pool {Q : List α} (grp : Group F M R B u Q)
    (he : tri F u v w = R) (hd : Q.Nodup) (hk : 2 ≤ Q.length)
    {a b : α} (ha : B a) (hb : B b) :
    ∃ P : List (Region α), P.Nodup ∧ Q.length - 1 ≤ P.length ∧
      Q.length ≤ 2 * P.length ∧
      ∀ D ∈ P, (∃ t ∈ u :: Q, Witness F M B D t v w) ∧ ¬ D a ∧ ¬ D b ∧
        (∀ N K, F N → Minimum F B N K → 2 ≤ K.length → cl F (labels K) ≠ D) := by
  classical
  obtain ⟨hnd, hw⟩ := all_witnesses grp he hd hk
  let L := (u :: Q).erase a
  let K := L.erase b
  have hl : L.Nodup := List.Nodup.erase a hnd
  have hkn : K.Nodup := List.Nodup.erase b hl
  have hlen : Q.length - 1 ≤ K.length := by
    have h1 : Q.length ≤ L.length := by
      unfold L
      rw [List.length_erase]
      simp
      split <;> omega
    unfold K
    rw [List.length_erase]
    split <;> omega
  have hsub : ∀ t ∈ K, t ∈ u :: Q :=
    fun _ ht => List.mem_of_mem_erase (List.mem_of_mem_erase ht)
  let f : α → Region α := fun t => tri F t v w
  have hinj : ∀ x ∈ K, ∀ y ∈ K, f x = f y → x = y := by
    intro x hx y hy heq
    have hx' := hw x (hsub x hx)
    have hy' := hw y (hsub y hy)
    have hxy : f y x := heq ▸ (show f x x from hx'.point.2)
    exact hy'.meet x hx'.point.1 hxy
  refine ⟨K.map f, map_nodup _ _ hkn hinj, by rw [List.length_map]; exact hlen,
    by rw [List.length_map]; omega, ?_⟩
  intro D hD
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hD
  have h := hw t (hsub t ht)
  obtain ⟨i, hi, _⟩ := other_index hd hk u
  obtain ⟨_, _, s, _⟩ := grp i hi
  refine ⟨⟨t, hsub t ht, h⟩, ?_, ?_, fun _ _ hn hmin hsize =>
    h.unpaid s.hp s.hc s.target hn hmin hsize⟩
  · intro hda
    have hat := h.meet a ha hda
    have htL : t ∈ L := List.mem_of_mem_erase ht
    exact hnd.not_mem_erase (show a ∈ L from hat.symm ▸ htL)
  · intro hdb
    have hbt := h.meet b hb hdb
    exact hl.not_mem_erase (show b ∈ K from hbt.symm ▸ ht)

theorem Witness.recovers_target {M' : Region α} {t' v' w' : α}
    (h : Witness F M B D t v w) (h' : Witness F M' B D t' v' w') : M = M' :=
  h.join.symm.trans h'.join

theorem Witness.excludes_plane (h : Witness F M B D t v w)
    (h3 : Exact F D 3) : False := by
  have := h3.2 _ h.rank.1
  omega

theorem all_distinct {Q : List α} (grp : Group F M R B u Q)
    (he : tri F u v w = R) (hd : Q.Nodup) (hk : 2 ≤ Q.length) :
    ((u :: Q).map (fun x => tri F x v w)).Nodup := by
  obtain ⟨hnd, hw⟩ := all_witnesses grp he hd hk
  apply map_nodup _ _ hnd
  intro x hx y hy heq
  have hx' := hw x hx
  have hy' := hw y hy
  change tri F x v w = tri F y v w at heq
  exact hy'.meet x hx'.point.1 (heq ▸ hx'.point.2)

#print axioms Witness.recovers_target
#print axioms Witness.excludes_plane
#print axioms all_distinct
#print axioms switched
#print axioms switched_witness
#print axioms Witness.unpaid
#print axioms all_witnesses
#print axioms noisy_pool

end FranklNoise

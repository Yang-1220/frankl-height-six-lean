import AcceptanceDouble
import AcceptanceRankTransfer

/- Section 4: local single-hit geometry over an existing closed target. -/
namespace FranklSingle
open FranklGenerators FranklDouble
universe u
variable {α : Type u} {F : Region α → Prop}
variable {A M R S B : Region α} {g q u v w : α}

def tri (F : Region α → Prop) (x y z : α) := cl F (labels [x,y,z])

private theorem equal_depth {k : Nat} (ha : Depth F A k) (hb : Exact F B k)
    (hi : Incl A B) : A = B := by
  apply Classical.byContradiction
  intro hn
  have := hb.2 _ (Depth.next ha (depth_closed F hb.1) ⟨hi,hn⟩)
  omega

private theorem pair_mem (h₁ : A u) (h₂ : A v) : Incl (labels [u,v]) A := by
  intro z hz
  simp [labels] at hz
  rcases hz with rfl | rfl
  · exact h₁
  · exact h₂

private theorem tri_mem (h₁ : A u) (h₂ : A v) (h₃ : A w) :
    Incl (labels [u,v,w]) A := by
  intro z hz
  simp [labels] at hz
  rcases hz with rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃

private theorem tri_points (he : tri F u v w = R) : R u ∧ R v ∧ R w := by
  rw [← he]
  exact ⟨extensive F (labels [u,v,w]) _ (by simp [labels]),
    extensive F (labels [u,v,w]) _ (by simp [labels]),
    extensive F (labels [u,v,w]) _ (by simp [labels])⟩

private theorem tri_le (he : tri F u v w = R) (hb : F B)
    (hu : B u) (hv : B v) (hw : B w) : Incl R B := by
  rw [← he]
  exact (cl_le_iff F hb).mpr (tri_mem hu hv hw)

private theorem pair_exact (hp : UniformPairs F) (hb : F B)
    (hu : B u) (hv : B v) (hne : u ≠ v) : Exact F (span2 F u v) 2 :=
  hp _ _ hne ⟨B,hb,pair_mem hu hv⟩

private theorem pair_eq (hp : UniformPairs F) (hb : Exact F B 2)
    (hu : B u) (hv : B v) (hne : u ≠ v) : span2 F u v = B :=
  equal_depth (pair_exact hp (depth_closed F hb.1) hu hv hne).1 hb
    (span2_le F (depth_closed F hb.1) hu hv)

private theorem point_diff (h : Proper A B) : ∃ x, B x ∧ ¬ A x := by
  apply Classical.byContradiction
  intro hn
  apply h.2
  apply incl_antisymm h.1
  intro x hx
  exact Classical.byContradiction (fun hnot => hn ⟨x,hx,hnot⟩)

/-- A three-step chain inside a rank-three plane provides three generators. -/
theorem plane_generator (hc : ClosedWhenGood F) (hp : UniformPairs F)
    (hs : Exact F S 3) : ∃ x y z, tri F x y z = S := by
  have hS := depth_closed F hs.1
  cases hs.1 with
  | next h2 _ h2S =>
    cases h2 with
    | next h1 hD h12 =>
      cases h1 with
      | next _ _ h01 =>
        obtain ⟨x,hx,_⟩ := point_diff h01
        obtain ⟨y,hy,hny⟩ := point_diff h12
        obtain ⟨z,hz,hnz⟩ := point_diff h2S
        have hxy : x ≠ y := fun e => hny (e ▸ hx)
        have hl := pair_exact hp hD (h12.1 x hx) hy hxy
        have hL := span2_le F hD (h12.1 x hx) hy
        have hxs := h2S.1 x (h12.1 x hx)
        have hys := h2S.1 y hy
        have hT := hc _ ⟨S,hS,tri_mem hxs hys hz⟩
        obtain ⟨htx,hty,htz⟩ := tri_points (F := F) (u := x) (v := y) (w := z) rfl
        have hlt : Proper (span2 F x y) (tri F x y z) :=
          ⟨span2_le F hT htx hty, fun e => hnz (hL z (e.symm ▸ htz))⟩
        exact ⟨x,y,z,equal_depth (Depth.next hl.1 hT hlt) hs
          (tri_le rfl hS hxs hys hz)⟩

structure Source (F : Region α → Prop) (A M R : Region α) (g q : α) : Prop where
  hc : ClosedWhenGood F
  cap : Cap F 5
  hp : UniformPairs F
  neq : g ≠ q
  line : span2 F g q = A
  base : F A
  target : F M
  witness : ∃ x y z, Minimum F A M [x,y,z] ∧ tri F x y z = R
  hit : R g
  miss : ¬ R q
  priority : ∀ L, Minimum F A M L → cl F (labels L) g ∨ cl F (labels L) q

namespace Source
variable (s : Source F A M R g q)
include s

theorem base_le : Incl A M := by
  obtain ⟨_,_,_,hm,_⟩ := s.witness
  rw [← hm.1]
  exact grow_incl F _ _

theorem endpoints : A g ∧ A q := by
  rw [← s.line]
  exact ⟨span2_left F _ _, span2_right F _ _⟩

theorem sub : Incl R M := by
  obtain ⟨_,_,_,hm,he⟩ := s.witness
  rw [← he]
  exact (cl_le_iff F s.target).mpr (minimum_in_target F s.target hm)

theorem inside : F R := by
  obtain ⟨_,_,_,hm,he⟩ := s.witness
  rw [← he]
  exact s.hc _ ⟨M,s.target,minimum_in_target F s.target hm⟩

theorem reaches {K : List α} (hk : Incl (labels K) M)
    (hi : ∀ D, F D → Incl A D → Incl (labels K) D → Incl R D) :
    grow F A K = M := by
  obtain ⟨x,y,z,hm,he⟩ := s.witness
  apply comparison_target F s.hc s.base s.target hm.1 hk
  intro D hd had hkd
  apply (cl_le_iff F hd).mp
  rw [show cl F (labels [x,y,z]) = R from he]
  exact hi D hd had hkd

theorem stable (he : tri F u v w = R) : Minimum F A M [u,v,w] := by
  obtain ⟨x,y,z,hm,_⟩ := s.witness
  refine ⟨s.reaches ?_ ?_,hm.2⟩
  · apply (cl_le_iff F s.target).mp
    rw [show cl F (labels [u,v,w]) = R from he]
    exact s.sub
  · intro D hd _ hl
    rw [← he]
    exact (cl_le_iff F hd).mpr hl

theorem no_two (hu : M u) (hv : M v)
    (hi : ∀ D, F D → Incl A D → D u → D v → Incl R D) : False := by
  obtain ⟨x,y,z,hm,_⟩ := s.witness
  have he := s.reaches (pair_mem hu hv) (fun D hd had hl =>
    hi D hd had (hl u (by simp [labels])) (hl v (by simp [labels])))
  have h := hm.2 [u,v] he
  simp at h

theorem plane_data (he : tri F u v w = R) :
    Exact F (tri F g v w) 3 ∧ Incl (tri F g v w) R ∧
    ¬ tri F g v w u ∧ Exact F R 4 ∧ Exact F M 5 := by
  obtain ⟨hu,hv,hw⟩ := tri_points he
  have hmin := s.stable he
  have hgv : g ≠ v := by
    intro e
    exact minimum_outside F s.hc s.base s.target hmin v (by simp) (e ▸ s.endpoints.1)
  have hvw : v ≠ w := by
    intro e
    have hd := minimum_nodup F s.hc s.target hmin
    exact (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (by simp [e])
  let T := tri F g v w
  have ht : F T := s.hc _ ⟨R,s.inside,tri_mem s.hit hv hw⟩
  have htr : Incl T R := tri_le rfl s.inside s.hit hv hw
  obtain ⟨htg,htv,htw⟩ := tri_points (F := F) (u := g) (v := v) (w := w) rfl
  have hnu : ¬ T u := by
    intro htu
    apply s.no_two (s.sub _ hv) (s.sub _ hw)
    intro D hd had hvd hwd
    have htd : Incl T D := tri_le rfl hd (had g s.endpoints.1) hvd hwd
    exact tri_le he hd (htd _ htu) hvd hwd
  have hng : ¬ span2 F v w g := by
    intro hg
    have hl := pair_exact s.hp s.inside hv hw hvw
    have heq := pair_eq s.hp hl hg (span2_left F v w) hgv
    apply s.no_two (s.sub _ hu) (s.sub _ hv)
    intro D hd had hud hvd
    have hld := span2_le F hd (had _ s.endpoints.1) hvd
    rw [heq] at hld
    exact tri_le he hd hud hvd (hld _ (span2_right F v w))
  have hl := pair_exact s.hp s.inside hv hw hvw
  have hlt : Proper (span2 F v w) T :=
    ⟨span2_le F ht htv htw, fun e => hng (e.symm ▸ htg)⟩
  have htr' : Proper T R := ⟨htr,fun e => hnu (e.symm ▸ hu)⟩
  have hrm : Proper R M :=
    ⟨s.sub,fun e => s.miss (e.symm ▸ s.base_le q s.endpoints.2)⟩
  have h3 := Depth.next hl.1 ht hlt
  have h4 := Depth.next h3 s.inside htr'
  have h5 := Depth.next h4 s.target hrm
  have rc : Exact F R 4 := by
    refine ⟨h4,?_⟩
    intro k hk
    have := s.cap M _ (Depth.next hk s.target hrm)
    omega
  have tc : Exact F T 3 := by
    refine ⟨h3,?_⟩
    intro k hk
    have := rc.2 _ (Depth.next hk s.inside htr')
    omega
  exact ⟨tc,htr,hnu,rc,h5,s.cap M⟩

theorem rank_four : Exact F R 4 := by
  obtain ⟨_,_,_,_,he⟩ := s.witness
  exact (s.plane_data he).2.2.2.1

theorem apex (hs : Exact F S 3) (hi : Incl S R) : S g := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,y,z,he⟩ := plane_generator s.hc s.hp hs
  have hstep : step F S g = R := by
    have hl : Incl (add S g) R :=
      fun t ht => ht.elim (hi t) (fun e => e.symm ▸ s.hit)
    have hc := s.hc _ ⟨R,s.inside,hl⟩
    have hp : Proper S (step F S g) :=
      ⟨step_incl F _ _,fun e => hn (e.symm ▸
        (show step F S g g from extensive F _ g (Or.inr rfl)))⟩
    exact equal_depth (Depth.next hs.1 hc hp) s.rank_four ((cl_le_iff F s.inside).mpr hl)
  have he' : cl F (labels [x,y,z]) = S := he
  have hl : Incl (labels [x,y,z]) M := by
    apply (cl_le_iff F s.target).mp
    rw [he']
    exact incl_trans hi s.sub
  have hgen := s.reaches hl (by
    intro D hd had hld
    have hsd := (cl_le_iff F hd).mpr hld
    rw [he'] at hsd
    rw [← hstep]
    apply (cl_le_iff F hd).mpr
    intro t ht
    exact ht.elim (hsd t) (fun e => e.symm ▸ had g s.endpoints.1))
  obtain ⟨_,_,_,hm,_⟩ := s.witness
  have hpay := s.priority [x,y,z] ⟨hgen,hm.2⟩
  rw [he'] at hpay
  exact hpay.elim hn (fun hq => s.miss (hi q hq))

theorem apex_unique {p : α}
    (ha : ∀ D, Exact F D 3 → Incl D R → D p) : p = g := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨x,y,z,_,he⟩ := s.witness
  have he' : tri F y x z = R := by
    have hl : labels [y,x,z] = labels [x,y,z] := by
      funext t
      simp [labels, or_left_comm]
    unfold tri; rw [hl]; exact he
  have he'' : tri F z x y = R := by
    have hl : labels [z,x,y] = labels [x,y,z] := by
      funext t
      simp [labels, or_left_comm, or_comm]
    unfold tri; rw [hl]; exact he
  obtain ⟨hp1,hi1,hx,_⟩ := s.plane_data he
  obtain ⟨hp2,hi2,hy,_⟩ := s.plane_data he'
  obtain ⟨hp3,hi3,_,_⟩ := s.plane_data he''
  have hg1 := s.apex hp1 hi1
  have hg2 := s.apex hp2 hi2
  have hg3 := s.apex hp3 hi3
  have h1 := depth_closed F hp1.1
  have h2 := depth_closed F hp2.1
  have h3 := depth_closed F hp3.1
  have hpx := ha _ hp1 hi1
  have hpy := ha _ hp2 hi2
  have hpz := ha _ hp3 hi3
  have hx2 := (tri_points (F := F) (u := g) (v := x) (w := z) rfl).2.1
  have hx3 := (tri_points (F := F) (u := g) (v := x) (w := y) rfl).2.1
  have hy3 := (tri_points (F := F) (u := g) (v := x) (w := y) rfl).2.2
  have hpg := pair_exact s.hp h1 hpx hg1 hne
  have hl1 := span2_le F h1 hpx hg1
  have hnx : ¬ span2 F p g x := fun h => hx (hl1 x h)
  have ht := s.hc _ ⟨_,h2,tri_mem hpy hg2 hx2⟩
  have hpt : Proper (span2 F p g) (tri F p g x) :=
    ⟨span2_le F ht (tri_points (F := F) (u := p) (v := g) (w := x) rfl).1
      (tri_points (F := F) (u := p) (v := g) (w := x) rfl).2.1,
      fun e => hnx (e.symm ▸ (tri_points (F := F) (u := p) (v := g) (w := x) rfl).2.2)⟩
  have hdep := Depth.next hpg.1 ht hpt
  have hE2 := equal_depth hdep hp2 (tri_le rfl h2 hpy hg2 hx2)
  have hE3 := equal_depth hdep hp3 (tri_le rfl h3 hpz hg3 hx3)
  exact hy ((hE3.symm.trans hE2) ▸ hy3)

theorem join_R (hd : F B) (hr : Incl R B) (hq : B q) : Incl M B := by
  obtain ⟨x,y,z,hmin,he⟩ := s.witness
  have ha : Incl A B := by rw [← s.line]; exact span2_le F hd (hr _ s.hit) hq
  have hl : Incl (labels [x,y,z]) B := by
    apply (cl_le_iff F hd).mp
    rw [show cl F (labels [x,y,z]) = R from he]
    exact hr
  rw [← hmin.1]
  exact (grow_le_iff F hd _ _).mpr (fun t ht => ht.elim (ha t) (hl t))

end Source

structure Cyclic (F : Region α → Prop) (M R B S : Region α) (u v w : α) : Prop where
  line : Exact F B 2
  plane : Exact F S 3
  meet : ∀ t, B t → R t → t = u
  disjoint : ∀ t, S t → ¬ B t
  join : cl F (merge B S) = M
  cost : Minimum F B M [v,w]

namespace Source
variable (s : Source F A M R g q)
include s

theorem cyclic (he : tri F u v w = R) :
    Cyclic F M R (span2 F u q) (tri F g v w) u v w := by
  let D := span2 F u q
  let T := tri F g v w
  obtain ⟨hu,hv,hw⟩ := tri_points he
  obtain ⟨hs,htr,hnu,_⟩ := s.plane_data he
  have hq := s.base_le _ s.endpoints.2
  have hneq : u ≠ q := fun e => s.miss (e ▸ hu)
  have hd : Exact F D 2 := pair_exact s.hp s.target (s.sub _ hu) hq hneq
  have hD := depth_closed F hd.1
  have hdm : Incl D M := span2_le F s.target (s.sub _ hu) hq
  have hdu : D u := span2_left F u q
  have hdq : D q := span2_right F u q
  have hmeet : ∀ t, D t → R t → t = u := by
    intro t hdt hrt
    apply Classical.byContradiction
    intro hne
    have ht := span2_le F s.inside hrt hu
    rw [pair_eq s.hp hd hdt hdu hne] at ht
    exact s.miss (ht q hdq)
  have hdis : ∀ t, T t → ¬ D t := by
    intro t htt hdt
    exact hnu (hmeet t hdt (htr t htt) ▸ htt)
  have hgen : ∀ E, F E → Incl D E → E v → E w → Incl M E :=
    fun _ hE hde hev hew => s.join_R hE (tri_le he hE (hde u hdu) hev hew) (hde q hdq)
  have hj : cl F (merge D T) = M := by
    have htm := incl_trans htr s.sub
    have hL : Incl (merge D T) M := fun x hx => hx.elim (hdm x) (htm x)
    have hC := s.hc _ ⟨M,s.target,hL⟩
    obtain ⟨_,htv,htw⟩ := tri_points (F := F) (u := g) (v := v) (w := w) rfl
    have ie := extensive F (merge D T)
    exact incl_antisymm ((cl_le_iff F s.target).mpr hL)
      (hgen _ hC (fun t ht => ie t (Or.inl ht)) (ie v (Or.inr htv)) (ie w (Or.inr htw)))
  have hcost : Minimum F D M [v,w] := by
    have hle : Incl (grow F D [v,w]) M :=
      (grow_le_iff F s.target _ _).mpr
        (fun x hx => hx.elim (hdm x) (pair_mem (s.sub _ hv) (s.sub _ hw) x))
    have hE := grow_closed F s.hc hD s.target _ hle
    have hsub := (grow_le_iff F hE D [v,w]).mp (incl_refl _)
    refine ⟨incl_antisymm hle (hgen _ hE (grow_incl F _ _)
      (hsub v (Or.inr (by simp))) (hsub w (Or.inr (by simp)))),?_⟩
    intro L hL
    cases L with
    | nil =>
      have heq : D = M := hL
      have h5 := (s.plane_data he).2.2.2.2.1
      have h2 := hd.2 5 (heq.symm ▸ h5)
      omega
    | cons t rest =>
      cases rest with
      | nil =>
        have ht : M t := by
          have hi : Incl (grow F D [t]) M := by rw [hL]; exact incl_refl M
          exact (grow_le_iff F s.target D [t]).mp hi t (Or.inr (by simp))
        exact False.elim (s.no_two (s.sub _ hu) ht (by
          intro E hec hae heu het
          have hde : Incl D E := span2_le F hec heu (hae q s.endpoints.2)
          have hme : Incl M E := by
            rw [← hL]
            apply (grow_le_iff F hec D [t]).mpr
            intro z hz
            rcases hz with hz | hz
            · exact hde z hz
            · have hezt := List.mem_singleton.mp hz
              exact hezt.symm ▸ het
          exact incl_trans s.sub hme))
      | cons _ _ => simp
  exact ⟨hd,hs,hmeet,hdis,hj,hcost⟩

theorem distinct_lines (he : tri F u v w = R) :
    span2 F u q ≠ span2 F v q ∧ span2 F u q ≠ span2 F w q ∧
    span2 F v q ≠ span2 F w q := by
  obtain ⟨_,hv,hw⟩ := tri_points he
  have h1 := s.cyclic he
  have he' : tri F v u w = R := by
    have hl : labels [v,u,w] = labels [u,v,w] := by
      funext t
      simp [labels, or_left_comm]
    unfold tri; rw [hl]; exact he
  have h2 := s.cyclic he'
  have hnod := minimum_nodup F s.hc s.target (s.stable he)
  simp at hnod
  refine ⟨?_,?_,?_⟩
  · intro e
    exact hnod.1.1 (h1.meet v (e.symm ▸ span2_left F v q) hv).symm
  · intro e
    exact hnod.1.2 (h1.meet w (e.symm ▸ span2_left F w q) hw).symm
  · intro e
    exact hnod.2 (h2.meet w (e.symm ▸ span2_left F w q) hw).symm

end Source

theorem same_apex {A' M' : Region α} {g' q' : α}
    (s : Source F A M R g q) (s' : Source F A' M' R g' q') : g' = g :=
  s.apex_unique (fun _ hs hi => s'.apex hs hi)

theorem same_source {A' M' : Region α} {g' : α}
    (s : Source F A M R g q) (s' : Source F A' M' R g' q) :
    A' = A ∧ M' = M := by
  have he := same_apex s s'
  subst g'
  exact ⟨s'.line.symm.trans s.line, incl_antisymm
    (s'.join_R s.target s.sub (s.base_le _ s.endpoints.2))
    (s.join_R s'.target s'.sub (s'.base_le _ s'.endpoints.2))⟩

theorem Cyclic.unpaid (hc : ClosedWhenGood F) (hp : UniformPairs F) (c : Cyclic F M R B S u v w)
    {L : List α} {N : Region α} (hn : F N) (hl : Minimum F B N L)
    (he : cl F (labels L) = S) (hlen : 2 ≤ L.length) : False := by
  have hb := depth_closed F c.line.1
  have hbn : Incl B N := by rw [← hl.1]; exact grow_incl F _ _
  have hsn : Incl S N := by rw [← he]; exact (cl_le_iff F hn).mpr (minimum_in_target F hn hl)
  have hmn : Incl M N := by
    rw [← c.join]
    exact (cl_le_iff F hn).mpr (fun t ht => ht.elim (hbn t) (hsn t))
  have hms : Incl S M := by
    rw [← c.join]
    exact fun t ht => extensive F _ t (Or.inr ht)
  have hmb : Incl B M := by rw [← c.cost.1]; exact grow_incl F B _
  have hm : F M := by
    rw [← c.join]
    exact hc _ ⟨N,hn,fun t ht => ht.elim (hbn t) (hsn t)⟩
  have hnm : Incl N M := by
    rw [← hl.1]
    apply (grow_le_iff F hm B L).mpr
    have hls : Incl (labels L) S := by rw [← he]; exact extensive F _
    exact fun t ht => ht.elim (hmb t) (incl_trans hls hms t)
  have hnm' := incl_antisymm hnm hmn
  have hlen' := hl.2 [v,w] (c.cost.1.trans hnm'.symm)
  change L.length ≤ 2 at hlen'
  have hnod := minimum_nodup F hc hn hl
  cases L with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      have hnil : ys = [] := by
        simpa using hlen'
      subst ys
      have hxy : x ≠ y := by simpa using hnod
      have hp2 := hp x y hxy ⟨N,hn,minimum_in_target F hn hl⟩
      rw [he] at hp2
      have := hp2.2 _ c.plane.1
      omega

theorem Cyclic.excludes_double (c : Cyclic F M R B S u v w)
    {A' M' : Region α} {z : α} (d : Receipt F A' M' B S z) : False := by
  have he := d.join.symm.trans c.join
  have h := c.cost.2 [z] (d.cost.1.trans he)
  simp at h

#print axioms plane_generator
#print axioms Source.stable
#print axioms Source.plane_data
#print axioms Source.apex
#print axioms Source.apex_unique
#print axioms Source.cyclic
#print axioms Source.distinct_lines
#print axioms same_apex
#print axioms same_source
#print axioms Cyclic.unpaid
#print axioms Cyclic.excludes_double
end FranklSingle

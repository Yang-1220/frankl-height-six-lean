import FranklRankThreeCore

/-!
R04. A finite, line-indexed ticket accounting block for the height-six paper.
Only the local geometry bounds at a single key are hypotheses. We construct
the clean/noisy routing on each triple, sum it, and prove partition of the
finite slot pool. Lists count occurrences, not just distinct values.
-/

namespace AcceptanceTicketFibers
open FranklRankThreeCore
variable {β E : Type}

inductive Bucket (β : Type) where
  | clean (id : β)
  | noisy (id : β)
  | doubleHit (id : β)
deriving DecidableEq

inductive Candidate (β : Type) where
  | clean (id : β)
  | noisy (id : β)
deriving DecidableEq

abbrev Choices (β : Type) := Candidate β × Candidate β × Candidate β

def key : Candidate β → Bucket β
  | .clean k => .clean k
  | .noisy k => .noisy k

/-- Choose two clean options when possible; otherwise choose two noisy ones. -/
def route : Choices β → Candidate β × Candidate β
  | (.clean a, .clean b, _) => (.clean a, .clean b)
  | (.noisy a, .noisy b, _) => (.noisy a, .noisy b)
  | (.clean a, .noisy _, .clean c) => (.clean a, .clean c)
  | (.noisy a, .clean _, .noisy c) => (.noisy a, .noisy c)
  | (.clean _, .noisy b, .noisy c) => (.noisy b, .noisy c)
  | (.noisy _, .clean b, .clean c) => (.clean b, .clean c)

def kind : Candidate β → Bool
  | .clean _ => false
  | .noisy _ => true

theorem route_same_kind (e : Choices β) :
    kind (route e).1 = kind (route e).2 := by
  obtain ⟨a,b,c⟩ := e
  cases a <;> cases b <;> cases c <;> rfl

variable [DecidableEq β]

def hit (v k : Bucket β) : Nat := if v = k then 1 else 0

def charge (e : Choices β) (k : Bucket β) : Nat :=
  hit (key (route e).1) k + hit (key (route e).2) k

def demand (e : Choices β) (k : Bucket β) : Nat :=
  hit (key e.1) k + hit (key e.2.1) k + hit (key e.2.2) k

theorem charge_le_demand (e : Choices β) (k : Bucket β) :
    charge e k ≤ demand e k := by
  obtain ⟨a,b,c⟩ := e
  cases a <;> cases b <;> cases c <;> simp only [charge, demand, route] <;> omega

/-- No accidental double ticket at a key, given three distinct geometric keys. -/
theorem at_most_one (e : Choices β) (k : Bucket β)
    (hab : key e.1 ≠ key e.2.1)
    (hac : key e.1 ≠ key e.2.2)
    (hbc : key e.2.1 ≠ key e.2.2) : charge e k ≤ 1 := by
  apply Nat.le_trans (charge_le_demand e k)
  unfold demand hit
  by_cases h : key e.1 = k
  · subst k
    simp [Ne.symm hab, Ne.symm hac]
  · by_cases j : key e.2.1 = k
    · subst k
      simp [hab, Ne.symm hbc]
    · simp [h, j]
      split <;> omega

theorem one_key (ks : List (Bucket β)) (hn : ks.Nodup) (v : Bucket β) :
    count ks (hit v) = if v ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp [count]
  | cons k ks ih =>
    obtain ⟨hk,ht⟩ := List.nodup_cons.mp hn
    change hit v k + count ks (hit v) = _
    rw [ih ht]
    by_cases h : v = k
    · subst v
      simp [hit, hk]
    · simp [hit, h]

theorem constant_sum (xs : List E) (n : Nat) :
    count xs (fun _ => n) = n * xs.length := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    change n + count xs (fun _ => n) = _
    rw [ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Count a finite key by its actual list fiber. -/
def fiber (xs : List E) (f : E → Bucket β) (k : Bucket β) : Nat :=
  count xs (fun s => hit (f s) k)

/-- Summing all key fibers counts each listed object once. -/
theorem partition (ks : List (Bucket β)) (hn : ks.Nodup)
    (xs : List E) (f : E → Bucket β) (h : ∀ x ∈ xs, f x ∈ ks) :
    count ks (fiber xs f) = xs.length := by
  have swap := count_swap xs ks (fun x => hit (f x))
  unfold fiber
  rw [← swap]
  have eq : count xs (fun x => count ks (hit (f x))) = count xs (fun _ => 1) := by
    apply Nat.le_antisymm
    · apply count_le
      intro x hx
      simp [one_key ks hn, h x hx]
    · apply count_le
      intro x hx
      simp [one_key ks hn, h x hx]
  rw [eq, constant_sum, Nat.one_mul]

def covered (ks : List (Bucket β)) (e : Choices β) : Prop :=
  key e.1 ∈ ks ∧ key e.2.1 ∈ ks ∧ key e.2.2 ∈ ks

omit [DecidableEq β] in
theorem route_mem (ks : List (Bucket β)) (e : Choices β) (h : covered ks e) :
    key (route e).1 ∈ ks ∧ key (route e).2 ∈ ks := by
  obtain ⟨a,b,c⟩ := e
  cases a <;> cases b <;> cases c <;>
    simp only [covered, route] at h ⊢ <;>
    (first | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2.2⟩ | exact ⟨h.2.1,h.2.2⟩)

def issued (singles : List (Choices β)) (doubles : List β) (k : Bucket β) : Nat :=
  count singles (fun e => charge e k) + 2 * fiber doubles Bucket.doubleHit k

omit [DecidableEq β] in
theorem twice_sum (ks : List (Bucket β)) (f : Bucket β → Nat) :
    count ks (fun k => 2 * f k) = 2 * count ks f := by
  simp only [Nat.two_mul, count_add]

theorem issue_exact (ks : List (Bucket β)) (hn : ks.Nodup)
    (singles : List (Choices β)) (doubles : List β)
    (hs : ∀ e ∈ singles, covered ks e)
    (hd : ∀ d ∈ doubles, Bucket.doubleHit d ∈ ks) :
    count ks (issued singles doubles) = 2 * (singles.length + doubles.length) := by
  let f := fun e : Choices β => key (route e).1
  let g := fun e : Choices β => key (route e).2
  have h1 := partition ks hn singles f (fun e he => (route_mem ks e (hs e he)).1)
  have h2 := partition ks hn singles g (fun e he => (route_mem ks e (hs e he)).2)
  have h3 := partition ks hn doubles Bucket.doubleHit hd
  have h4 : (fun k => count singles (fun e => charge e k)) =
      (fun k => fiber singles f k + fiber singles g k) := by
    funext k
    exact count_add singles (fun e => hit (f e) k) (fun e => hit (g e) k)
  unfold issued
  rw [count_add, h4, count_add, h1, h2, twice_sum, h3]
  omega


/-- Local raw geometric multiplicities, prior to choosing any ticket.
Clean and double keys are individual witnesses, while a noisy key is (B,M).
The k-1 lower bound is encoded without subtraction. No global inequality
is part of these constraints. -/
def LocalGeometry (singles : List (Choices β)) (doubles : List β)
    (slots : List E) (pool : E → Bucket β) (k : Bucket β) : Prop :=
  let n := count singles (fun e => demand e k)
  let m := fiber slots pool k
  let d := fiber doubles Bucket.doubleHit k
  match k with
  | .clean _ => n ≤ 2 ∧ (0 < n → 1 ≤ m)
  | .noisy _ => 0 < n → 2 ≤ n ∧ n ≤ m + 1
  | .doubleHit _ => d ≤ 1 ∧ (0 < d → 1 ≤ m)

theorem zero_sum (xs : List E) (f : E → Nat) (h : ∀ x, f x = 0) :
    count xs f = 0 := by
  have hh : f = (fun _ => 0) := funext h
  rw [hh, constant_sum, Nat.zero_mul]

theorem double_not_clean (ds : List β) (b : β) :
    fiber ds Bucket.doubleHit (.clean b) = 0 := by
  apply zero_sum
  intro x
  simp [hit]

theorem double_not_noisy (ds : List β) (b : β) :
    fiber ds Bucket.doubleHit (.noisy b) = 0 := by
  apply zero_sum
  intro x
  simp [hit]

theorem demand_not_double (ss : List (Choices β)) (b : β) :
    count ss (fun e => demand e (.doubleHit b)) = 0 := by
  apply zero_sum
  rintro ⟨a,c,d⟩
  cases a <;> cases c <;> cases d <;> simp [demand, key, hit]

theorem local_bound (ss : List (Choices β)) (ds : List β)
    (slots : List E) (pool : E → Bucket β) (k : Bucket β)
    (hg : LocalGeometry ss ds slots pool k) :
    issued ss ds k ≤ 2 * fiber slots pool k := by
  have le := count_le ss (fun e => charge e k) (fun e => demand e k)
    (fun e _ => charge_le_demand e k)
  unfold issued
  cases k with
  | clean b =>
    simp only [LocalGeometry] at hg
    rw [double_not_clean]
    omega
  | noisy b =>
    simp only [LocalGeometry] at hg
    rw [double_not_noisy]
    omega
  | doubleHit b =>
    simp only [LocalGeometry] at hg
    rw [demand_not_double] at le
    omega

/-- slots lists the actual distinct available witnesses; pool assigns each
to precisely one tagged bucket. Raw local bounds suffice for the total. -/
theorem events_le_slots (ks : List (Bucket β)) (hn : ks.Nodup)
    (ss : List (Choices β)) (ds : List β)
    (slots : List E) (pool : E → Bucket β)
    (hs : ∀ e ∈ ss, covered ks e)
    (hd : ∀ d ∈ ds, Bucket.doubleHit d ∈ ks)
    (hp : ∀ s ∈ slots, pool s ∈ ks)
    (hg : ∀ k ∈ ks, LocalGeometry ss ds slots pool k) :
    ss.length + ds.length ≤ slots.length := by
  have bound := count_le ks (issued ss ds) (fun k => 2 * fiber slots pool k)
    (fun k hk => local_bound ss ds slots pool k (hg k hk))
  rw [issue_exact ks hn ss ds hs hd, twice_sum, partition ks hn slots pool hp] at bound
  omega

end AcceptanceTicketFibers

#print axioms AcceptanceTicketFibers.route_same_kind
#print axioms AcceptanceTicketFibers.at_most_one
#print axioms AcceptanceTicketFibers.partition
#print axioms AcceptanceTicketFibers.issue_exact
#print axioms AcceptanceTicketFibers.local_bound
#print axioms AcceptanceTicketFibers.events_le_slots


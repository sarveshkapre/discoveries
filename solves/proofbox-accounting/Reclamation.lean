import Std

/-! A single budget root and old generation. A right pays for at most one unit.
    Route binding, first gate admission, provider charge, acknowledgement,
    gate closure, and root issuance are separate durable transitions. -/
namespace ProofBox.Reclamation

/-- Maxima need a common witness. A product of feasible sets is one sufficient case. -/
theorem joint_max_iff (possible : Nat → Nat → Prop) (a b : Nat)
    (upper : ∀ x y, possible x y → x ≤ a ∧ y ≤ b) :
    (∃ x y, possible x y ∧ x + y = a + b) ↔ possible a b := by
  constructor
  · rintro ⟨x, y, h, eq⟩
    obtain ⟨hx, hy⟩ := upper x y h
    obtain rfl : x = a := by omega
    obtain rfl : y = b := by omega
    exact h
  · intro h
    exact ⟨a, b, h, rfl⟩

private theorem sum_bound {ι : Type} (indices : List ι) (v upper : ι → Nat)
    (bounded : ∀ i ∈ indices, v i ≤ upper i) :
    (indices.map v).sum ≤ (indices.map upper).sum := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    exact Nat.add_le_add (bounded i (by simp)) (ih (fun j h => bounded j (by simp [h])))

private theorem sum_eq_iff_all {ι : Type} (indices : List ι) (v upper : ι → Nat)
    (bounded : ∀ i ∈ indices, v i ≤ upper i) :
    (indices.map v).sum = (indices.map upper).sum ↔ ∀ i ∈ indices, v i = upper i := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    have head := bounded i (by simp)
    have tail := fun j (h : j ∈ is) => bounded j (List.mem_cons_of_mem i h)
    have le := sum_bound is v upper tail
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.forall_mem_cons]
    constructor
    · intro eq
      exact ⟨by omega, (ih tail).mp (by omega)⟩
    · rintro ⟨eq, all⟩
      rw [eq, (ih tail).mpr all]

/-- Any finite family of natural-valued coordinates and any feasible histories,
    including correlated histories. All marginal maxima must share one witness. -/
theorem finite_joint_max_iff {ι : Type} (indices : List ι) (possible : (ι → Nat) → Prop)
    (upper : ι → Nat) (bounded : ∀ v, possible v → ∀ i ∈ indices, v i ≤ upper i) :
    (∃ v, possible v ∧ (indices.map v).sum = (indices.map upper).sum) ↔
    ∃ v, possible v ∧ ∀ i ∈ indices, v i = upper i := by
  constructor
  · rintro ⟨v, hv, eq⟩
    exact ⟨v, hv, (sum_eq_iff_all indices v upper (bounded v hv)).mp eq⟩
  · rintro ⟨v, hv, all⟩
    exact ⟨v, hv, (sum_eq_iff_all indices v upper (bounded v hv)).mpr all⟩

structure Policy where
  budget : Nat
  prior : Nat  -- charges settled before this old generation
  units : Nat  -- old right identifiers are 0, ..., units-1
  allowed : Nat → List Nat
  funded : prior + units ≤ budget

structure Permit where
  right : Nat
  gate : Nat
  deriving DecidableEq, Repr

structure Fence where
  gate : Nat
  count : Nat
  deriving DecidableEq, Repr

abbrev Cut := List Fence

def outside : Cut → Nat → Bool
  | [], _ => true
  | f :: rest, g => if g = f.gate then false else outside rest g

def reserve (p : Policy) (cut : Cut) : Nat :=
  (cut.map Fence.count).sum +
    ((List.range p.units).filter fun r => (p.allowed r).any (outside cut)).length

structure Grant where
  controller : Nat
  version : Nat
  amount : Nat
  deriving DecidableEq, Repr

structure State where
  route : Nat → Option Nat := fun _ => none
  admitted : List Permit := []
  charged : List Permit := []    -- provider's actual effect history
  reported : List Permit := []   -- receipts delivered to accounting
  fence : Nat → Option Nat := fun _ => none
  grants : List Grant := []
  wallets : List Nat := []  -- remaining new allowance, indexed by issue version
  newCharged : Nat := 0

def atGate (events : List Permit) (g : Nat) : Nat :=
  events.countP fun e => e.gate == g

def issued (s : State) : Nat := (s.grants.map Grant.amount).sum

def initial : State := {}

def setKey (m : Nat → Option Nat) (k v : Nat) (i : Nat) : Option Nat :=
  if i = k then some v else m i

/-- A receipt can be arbitrarily old. Its provenance is the irrevocable gate
    record for this generation. No provider-charge count is inspected here. -/
def Authentic (s : State) (cut : Cut) : Prop :=
  ∀ f ∈ cut, s.fence f.gate = some f.count

def Accepts (p : Policy) (s : State) (cut : Cut) (g : Grant) : Prop :=
  Authentic s cut ∧ g.version = s.grants.length ∧ 0 < g.amount ∧
    p.prior + reserve p cut + issued s + g.amount ≤ p.budget

def commit (s : State) (g : Grant) : State := {s with grants := g :: s.grants, wallets := s.wallets ++ [g.amount]}

inductive Step (p : Policy) : State → State → Prop where
  | bind (s) (e : Permit) (valid : e.right < p.units)
      (eligible : e.gate ∈ p.allowed e.right) (fresh : s.route e.right = none) :
      Step p s {s with route := setKey s.route e.right e.gate}
  | admitRequest (s) (e : Permit) (bound : s.route e.right = some e.gate)
      (openGate : s.fence e.gate = none) (first : e ∉ s.admitted) :
      Step p s {s with admitted := e :: s.admitted}
  | effect (s) (e : Permit) (authorized : e ∈ s.admitted) (first : e ∉ s.charged) :
      Step p s {s with charged := e :: s.charged}
  | report (s) (e : Permit) (actual : e ∈ s.charged) (first : e ∉ s.reported) :
      Step p s {s with reported := e :: s.reported}
  | close (s) (g : Nat) (openGate : s.fence g = none) :
      Step p s {s with fence := setKey s.fence g (atGate s.admitted g)}
  | reissue (s) (cut : Cut) (g : Grant) (ok : Accepts p s cut g) :
      Step p s (commit s g)
  | spendNew (s) (g : Grant) (w q : Nat) (known : g ∈ s.grants)
      (balance : s.wallets[g.version]? = some w) (fits : q ≤ w) :
      Step p s {s with wallets := s.wallets.set g.version (w-q), newCharged := s.newCharged + q}
  | idle (s) : Step p s s

inductive Run (p : Policy) (s : State) : State → Prop where
  | refl : Run p s s
  | next {t u} : Run p s t → Step p t u → Run p s u

private theorem length_le_by_keys {α : Type} [DecidableEq α] {xs ys : List α}
    (distinct : xs.Nodup) (covered : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have mem := covered x (by simp)
    have bound := ih (ys := ys.erase x) rest (by
      intro y hy
      apply (List.mem_erase_of_ne (by rintro rfl; exact fresh hy)).2
      exact covered y (by simp [hy]))
    have len := List.length_erase_of_mem mem
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

structure Sound (p : Policy) (s : State) : Prop where
  route_valid : ∀ r g, s.route r = some g → r < p.units ∧ g ∈ p.allowed r
  routed : ∀ e ∈ s.admitted, s.route e.right = some e.gate
  distinct_rights : (s.admitted.map Permit.right).Nodup
  charged_once : s.charged.Nodup
  authorized : ∀ e ∈ s.charged, e ∈ s.admitted
  reported_once : s.reported.Nodup
  actual : ∀ e ∈ s.reported, e ∈ s.charged
  closed_count : ∀ g n, s.fence g = some n → atGate s.admitted g = n
  versions : s.grants.map Grant.version = (List.range s.grants.length).reverse
  wallet_count : s.wallets.length = s.grants.length
  new_conserved : s.newCharged + s.wallets.sum = issued s
  backing : ∃ cut, Authentic s cut ∧ p.prior + reserve p cut + issued s ≤ p.budget

private theorem initial_sound (p : Policy) : Sound p initial := by
  constructor
  all_goals try simp [initial, issued]
  refine ⟨[], by simp [Authentic], ?_⟩
  have h := List.length_filter_le (fun r => (p.allowed r).any (outside [])) (List.range p.units)
  simp only [List.length_range] at h
  simp only [reserve, List.map_nil, List.sum_nil, Nat.zero_add]
  exact Nat.le_trans (Nat.add_le_add_left h _) p.funded

private theorem debit_sum (wallets : List Nat) (v w q : Nat)
    (balance : wallets[v]? = some w) (fits : q ≤ w) :
    (wallets.set v (w-q)).sum + q = wallets.sum := by
  induction wallets generalizing v with
  | nil => simp at balance
  | cons a ws ih =>
    cases v with
    | zero => simp at balance; subst a; simp; omega
    | succ v =>
      have h := ih v (by simpa using balance)
      change (a + (ws.set v (w-q)).sum) + q = a + ws.sum
      omega

theorem step_preserves {p s t} (hs : Sound p s) (step : Step p s t) : Sound p t := by
  cases step with
  | idle => exact hs
  | bind e valid eligible fresh =>
    refine { hs with route_valid := ?_, routed := ?_ }
    · intro r g hr
      by_cases same : r = e.right
      · subst r
        have eq : e.gate = g := by simpa [setKey] using hr
        exact ⟨valid, eq ▸ eligible⟩
      · exact hs.route_valid r g (by simpa [setKey, same] using hr)
    · intro a ha
      have old := hs.routed a ha
      have diff : a.right ≠ e.right := by intro h; rw [h, fresh] at old; contradiction
      simpa [setKey, diff] using old
  | admitRequest e bound openGate first =>
    refine { hs with routed := ?_, distinct_rights := ?_, authorized := ?_, closed_count := ?_ }
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact bound
      · exact hs.routed a ha
    · apply List.nodup_cons.mpr
      refine ⟨?_, hs.distinct_rights⟩
      intro mem
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
      have old := hs.routed a ha
      rw [eq, bound] at old
      have geq := Option.some.inj old
      have same : a = e := by cases a; cases e; simp_all
      exact first (same ▸ ha)
    · intro a ha
      exact List.mem_cons_of_mem _ (hs.authorized a ha)
    · intro g n closed
      have diff : e.gate ≠ g := by intro h; subst g; rw [openGate] at closed; contradiction
      simpa [atGate, List.countP_cons, diff] using hs.closed_count g n closed
  | effect e authorized first =>
    refine { hs with charged_once := List.nodup_cons.mpr ⟨first, hs.charged_once⟩,
                     authorized := ?_, actual := ?_ }
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact authorized
      · exact hs.authorized a ha
    · intro a ha
      exact List.mem_cons_of_mem _ (hs.actual a ha)
  | report e actual first =>
    refine { hs with reported_once := List.nodup_cons.mpr ⟨first, hs.reported_once⟩, actual := ?_ }
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact actual
    · exact hs.actual a ha
  | close g openGate =>
    refine { hs with closed_count := ?_, backing := ?_ }
    · intro i n h
      by_cases eq : i = g
      · subst i; simpa [setKey] using h
      · exact hs.closed_count i n (by simpa [setKey, eq] using h)
    · obtain ⟨cut, good, le⟩ := hs.backing
      refine ⟨cut, ?_, le⟩
      intro f hf
      have old := good f hf
      have diff : f.gate ≠ g := by intro eq; rw [eq, openGate] at old; contradiction
      simpa [setKey, diff] using old
  | reissue cut g ok =>
    refine { hs with versions := ?_, wallet_count := ?_, new_conserved := ?_, backing := ⟨cut, ok.1, ?_⟩ }
    · simp [commit, List.range_succ, hs.versions, ok.2.1]
    · simp [commit, hs.wallet_count]
    · simp only [commit, issued, List.map_cons, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h := hs.new_conserved
      simp [issued] at h
      omega
    · simpa [commit, issued, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ok.2.2.2
  | spendNew g w q _ balance fits =>
    refine { hs with wallet_count := ?_, new_conserved := ?_ }
    · simpa using hs.wallet_count
    · have h := debit_sum s.wallets g.version w q balance fits
      have previous := hs.new_conserved
      change (s.newCharged + q) + (s.wallets.set g.version (w-q)).sum = issued s
      omega

private theorem outside_insert (events : List Permit) (g : Nat) (cut : Cut) (n : Nat) :
    (events.filter (fun e => outside cut e.gate)).length ≤ atGate events g +
      (events.filter (fun e => outside (⟨g,n⟩ :: cut) e.gate)).length := by
  induction events with
  | nil => simp [atGate]
  | cons e es ih =>
    by_cases hit : e.gate = g <;> by_cases ext : outside cut e.gate = true <;>
      simp [List.filter_cons, outside, atGate, hit, ext] at * <;>
      first | omega | split <;> simp_all <;> omega

private theorem split_at_cut (events : List Permit) (cut : Cut) :
    events.length ≤ (cut.map (fun f => atGate events f.gate)).sum +
      (events.filter (fun e => outside cut e.gate)).length := by
  induction cut with
  | nil => simp [outside, List.filter_eq_self.mpr]
  | cons f fs ih =>
    cases f with | mk gate n =>
      have split := outside_insert events gate fs n
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A certified cut bounds every old admission. Each outside permit uses a
    distinct eligible old unit. Inside the cut, fence counts bound admissions. -/
theorem admission_bound {p s} (hs : Sound p s) {cut} (auth : Authentic s cut) :
    s.admitted.length ≤ reserve p cut := by
  have caps : cut.map (fun f => atGate s.admitted f.gate) = cut.map Fence.count :=
    List.map_congr_left (fun f hf => hs.closed_count _ _ (auth f hf))
  have split := split_at_cut s.admitted cut
  rw [caps] at split
  let xs := s.admitted.filter (fun e => outside cut e.gate)
  have distinct : (xs.map Permit.right).Nodup :=
    (List.filter_sublist.map Permit.right).nodup hs.distinct_rights
  have le := length_le_by_keys (ys := (List.range p.units).filter
      (fun r => (p.allowed r).any (outside cut))) distinct (by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hadm, hout⟩ := List.mem_filter.mp he
    obtain ⟨valid, allowed⟩ := hs.route_valid _ _ (hs.routed _ hadm)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr valid, List.any_eq_true.mpr ⟨_, allowed, hout⟩⟩)
  simp only [List.length_map] at le
  exact Nat.le_trans split (Nat.add_le_add_left le _)

theorem charge_bound {p s} (hs : Sound p s) {cut} (auth : Authentic s cut) :
    s.charged.length ≤ reserve p cut :=
  Nat.le_trans (length_le_by_keys hs.charged_once hs.authorized) (admission_bound hs auth)

theorem step_keeps_receipts {p s t cut} (h : Step p s t) (auth : Authentic s cut) :
    Authentic t cut := by
  cases h with
  | close g openGate =>
    intro f hf
    have old := auth f hf
    have diff : f.gate ≠ g := by intro eq; rw [eq, openGate] at old; contradiction
    simpa [setKey, diff] using old
  | _ => exact auth

theorem Run.sound {p s t} (h : Run p s t) (start : Sound p s) : Sound p t := by
  induction h with
  | refl => exact start
  | next _ step ih => exact step_preserves ih step

theorem reachable_sound {p s} (run : Run p initial s) : Sound p s :=
  run.sound (initial_sound p)

theorem unique_wallet_versions {p s} (run : Run p initial s) :
    (s.grants.map Grant.version).Nodup := by
  rw [(reachable_sound run).versions]
  exact (List.reverse_perm _).symm.nodup List.nodup_range

theorem Run.keeps_receipts {p s t cut} (h : Run p s t) (auth : Authentic s cut) :
    Authentic t cut := by
  induction h with
  | refl => exact auth
  | next _ step ih => exact step_keeps_receipts step ih

theorem future_cut_covers {p s t cut} (hs : Sound p s) (auth : Authentic s cut)
    (future : Run p s t) : t.charged.length ≤ reserve p cut :=
  charge_bound (future.sound hs) (future.keeps_receipts auth)

theorem Run.version_monotone {p s t} (h : Run p s t) : s.grants.length ≤ t.grants.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | next _ step ih =>
    exact Nat.le_trans ih (by cases step <;> simp [commit])

theorem future_budget {p s} (hs : Sound p s) :
    p.prior + s.charged.length + issued s ≤ p.budget := by
  obtain ⟨cut, auth, safe⟩ := hs.backing
  have bound := charge_bound hs auth
  omega

theorem report_is_past_effect {p s t} (hs : Sound p s) (future : Run p s t) :
    ∀ e ∈ s.reported, e ∈ t.charged := by
  induction future with
  | refl => exact hs.actual
  | next _ step ih =>
    intro e he
    have past := ih e he
    cases step <;> simp_all [commit]

/-- After successful issuance: the accepted cut covers all old charges in any
    continuation, including already incurred but unreported charges. Subsequent
    issuances and new consumption preserve the root budget. Any proposal at
    the consumed revision is rejected, independently of controller and cut. -/
theorem certified_reclamation {p s t cut g}
    (start : Run p initial s) (ok : Accepts p s cut g) (future : Run p (commit s g) t) :
    t.charged.length ≤ reserve p cut ∧
    t.charged.length - s.reported.length ≤ reserve p cut - s.reported.length ∧
    p.prior + t.charged.length + issued t ≤ p.budget ∧
    p.prior + t.charged.length + t.newCharged ≤ p.budget ∧
    (∀ otherCut other, other.version = g.version → ¬ Accepts p t otherCut other) := by
  have committed := step_preserves (reachable_sound start) (Step.reissue s cut g ok)
  have finalState := future.sound committed
  have bound := future_cut_covers committed (cut := cut) ok.1 future
  have budget := future_budget finalState
  have funds := finalState.new_conserved
  refine ⟨bound, Nat.sub_le_sub_right bound _, budget, by omega, ?_⟩
  intro otherCut other same accepted
  have version := future.version_monotone
  simp only [commit, List.length_cons] at version
  have used := ok.2.1
  have reused := accepted.2.1
  omega

/-! All protocol guards below are decidable. Authentication corresponds to
    equality with durable, immutable gate receipts in this reference machine. -/
instance (s : State) (cut : Cut) : Decidable (Authentic s cut) :=
  inferInstanceAs (Decidable (∀ f ∈ cut, s.fence f.gate = some f.count))

instance (p : Policy) (s : State) (cut : Cut) (g : Grant) : Decidable (Accepts p s cut g) :=
  inferInstanceAs (Decidable (Authentic s cut ∧ g.version = s.grants.length ∧ 0 < g.amount ∧
    p.prior + reserve p cut + issued s + g.amount ≤ p.budget))

inductive Command where
  | bind (e : Permit)
  | admitRequest (e : Permit)
  | effect (e : Permit)
  | report (e : Permit)
  | close (gate : Nat)
  | reissue (cut : Cut) (g : Grant)
  | spendNew (g : Grant) (q : Nat)
  | restart
  deriving Repr

/-- An operation returns none on rejection. Each successful branch is one
    durable transaction of the responsible owner, gate, provider, or root. -/
def execute? (p : Policy) (s : State) : Command → Option State
  | .bind e =>
    if e.right < p.units ∧ e.gate ∈ p.allowed e.right ∧ s.route e.right = none
    then some {s with route := setKey s.route e.right e.gate} else none
  | .admitRequest e =>
    if s.route e.right = some e.gate ∧ s.fence e.gate = none ∧ e ∉ s.admitted
    then some {s with admitted := e :: s.admitted} else none
  | .effect e =>
    if e ∈ s.admitted ∧ e ∉ s.charged then some {s with charged := e :: s.charged} else none
  | .report e =>
    if e ∈ s.charged ∧ e ∉ s.reported then some {s with reported := e :: s.reported} else none
  | .close g =>
    if s.fence g = none then some {s with fence := setKey s.fence g (atGate s.admitted g)} else none
  | .reissue cut g => if Accepts p s cut g then some (commit s g) else none
  | .spendNew g q =>
    match s.wallets[g.version]? with
    | none => none
    | some w =>
      if g ∈ s.grants ∧ q ≤ w
      then some {s with wallets := s.wallets.set g.version (w-q), newCharged := s.newCharged+q}
      else none
  | .restart => some s

theorem execute_step {p s t cmd} (h : execute? p s cmd = some t) : Step p s t := by
  cases cmd with
  | bind e =>
    simp only [execute?] at h
    split at h <;> simp_all
    subst t
    rename_i ok
    exact Step.bind _ _ ok.1 ok.2.1 ok.2.2
  | admitRequest e =>
    simp only [execute?] at h
    split at h <;> simp_all
    subst t
    rename_i ok
    exact Step.admitRequest _ _ ok.1 ok.2.1 ok.2.2
  | effect e =>
    simp only [execute?] at h
    split at h <;> simp_all
    subst t
    rename_i ok
    exact Step.effect _ _ ok.1 ok.2
  | report e =>
    simp only [execute?] at h
    split at h <;> simp_all
    subst t
    rename_i ok
    exact Step.report _ _ ok.1 ok.2
  | close g =>
    simp only [execute?] at h
    split at h <;> simp_all
    subst t
    exact Step.close _ _ ‹_›
  | reissue cut g =>
    simp only [execute?] at h
    split at h <;> simp_all
    subst t
    exact Step.reissue _ cut _ ‹_›
  | spendNew g q =>
    simp only [execute?] at h
    split at h
    · contradiction
    · rename_i w balance
      split at h <;> simp_all
      subst t
      rename_i ok
      exact Step.spendNew _ _ _ _ ok.1 balance ok.2
  | restart => simp only [execute?, Option.some.injEq] at h; subst t; exact Step.idle _

def replay (p : Policy) (s : State) : List Command → State
  | [] => s
  | c :: cs => replay p ((execute? p s c).getD s) cs

theorem replay_run (p : Policy) (s : State) (cs : List Command) : Run p s (replay p s cs) := by
  suffices ∀ base, Run p base s → Run p base (replay p s cs) from this s .refl
  induction cs generalizing s with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    intro base h
    apply ih
    cases result : execute? p s c with
    | none => exact h
    | some t => exact Run.next h (execute_step result)

/-- The same guarantees for the executable entry points, without supplying a
    caller-authored invariant, cut soundness hypothesis, or accepted trace. -/
theorem executable_certificate (p : Policy) (before after : List Command) (cut : Cut) (g : Grant)
    (accepted : (execute? p (replay p initial before) (.reissue cut g)).isSome = true) :
    let s := replay p initial before
    let t := replay p (commit s g) after
    t.charged.length ≤ reserve p cut ∧
    t.charged.length - s.reported.length ≤ reserve p cut - s.reported.length ∧
    p.prior + t.charged.length + issued t ≤ p.budget ∧
    p.prior + t.charged.length + t.newCharged ≤ p.budget ∧
    (∀ otherCut other, other.version = g.version → execute? p t (.reissue otherCut other) = none) := by
  dsimp only
  have ok : Accepts p (replay p initial before) cut g := by
    simpa [execute?] using accepted
  obtain ⟨a,b,c,d,unique⟩ := certified_reclamation (replay_run p initial before) ok
    (replay_run p (commit (replay p initial before) g) after)
  exact ⟨a,b,c,d, fun cut' g' same => by simp [execute?, unique cut' g' same]⟩

/-- A unit-row assignment witnessing the paper's cut constraints. Grouping rows
    with the same policy gives a cohort bounded by its number of issued units. -/
structure Placement (p : Policy) (cut : Cut) (events : List Permit) : Prop where
  one_per_unit : (events.map Permit.right).Nodup
  eligible : ∀ e ∈ events, e.right < p.units ∧ e.gate ∈ p.allowed e.right
  ceilings : ∀ f ∈ cut, atGate events f.gate ≤ f.count

theorem realized_placement {p s cut} (hs : Sound p s) (auth : Authentic s cut) :
    Placement p cut s.charged := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hs.charged_once
    intro a b ha hb ne same
    have h₁ := hs.routed a (hs.authorized a ha)
    have h₂ := hs.routed b (hs.authorized b hb)
    change a.right = b.right at same
    rw [same, h₂] at h₁
    have geq := Option.some.inj h₁
    exact ne (by cases a; cases b; simp_all)
  · intro e h
    exact hs.route_valid _ _ (hs.routed _ (hs.authorized _ h))
  · intro f hf
    rw [← hs.closed_count _ _ (auth f hf)]
    simp only [atGate, List.countP_eq_length_filter]
    apply length_le_by_keys (List.filter_sublist.nodup hs.charged_once)
    intro e he
    obtain ⟨mem, gate⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨hs.authorized _ mem, gate⟩

theorem executable_charge_assignment (p : Policy) (before after : List Command)
    (cut : Cut) (g : Grant)
    (accepted : (execute? p (replay p initial before) (.reissue cut g)).isSome = true) :
    let s := replay p initial before
    let t := replay p (commit s g) after
    Placement p cut t.charged ∧ (∀ e ∈ s.reported, e ∈ t.charged) := by
  dsimp only
  let s := replay p initial before
  have ok : Accepts p s cut g := by simpa [s, execute?] using accepted
  have hs := reachable_sound (replay_run p initial before)
  have committed := step_preserves hs (Step.reissue s cut g ok)
  have future := replay_run p (commit s g) after
  exact ⟨realized_placement (future.sound committed) (future.keeps_receipts ok.1),
    report_is_past_effect (s := commit s g) committed future⟩

end ProofBox.Reclamation

#print axioms ProofBox.Reclamation.finite_joint_max_iff
#print axioms ProofBox.Reclamation.executable_charge_assignment
#print axioms ProofBox.Reclamation.executable_certificate

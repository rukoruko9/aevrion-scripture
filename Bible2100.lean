/-!
# Aevrion | Public infrastructure code, edition one
English adaptation of D Group's Bible2100.lean for The Bell of Unspent Hours.
Lean 4.13.0, core only. The input records describe claims made by the caller.
The checks neither observe a district nor authenticate an officer.
-/
namespace Bible2100

/-! ## Original decision rules
The five service groups include sanitation with water and heat with power.
The district flag is held fixed when comparing residents.
-/
inductive Basic where
  | housing | water | power | mobility | comm
  deriving DecidableEq, Repr

def canUse (areaMeetsFloor : Bool) (_f : Basic) (_employed _consentsToAI : Bool) : Bool :=
  areaMeetsFloor

/-- The floor includes safety. Recourse includes a timely route to challenge.
    Benefit is an externally supplied score. Larger is better. -/
structure Plan where
  meetsFloor  : Bool
  hasRecourse : Bool
  benefit     : Int

def admissible (p : Plan) : Bool := p.meetsFloor && p.hasRecourse

def best : List Plan → Option Plan
  | [] => none
  | p :: ps =>
    match best ps with
    | none => if admissible p then some p else none
    | some q => if admissible p && decide (p.benefit > q.benefit) then some p else some q

/-- Categories of harm in order of priority. The public supplies a tie rule. -/
inductive Harm where
  | life | basic | other
  deriving DecidableEq, Repr

def rank : Harm → Nat
  | .life => 0
  | .basic => 1
  | .other => 2

structure Damage where
  kind : Harm

def before (sameRank : Damage → Damage → Bool) (a b : Damage) : Bool :=
  decide (rank a.kind < rank b.kind) || (decide (rank a.kind = rank b.kind) && sameRank a b)

inductive Actor where
  | ai | officer | resident
  deriving DecidableEq, Repr

def mayInvoke : Actor → Bool
  | .officer => true
  | _ => false

/-- The poster model's record check. Use checkException for the full case. -/
def invoke (a : Actor) (support deadline reason : Bool) : Bool :=
  mayInvoke a && support && deadline && reason

/-! ## Arithmetic retained from the earlier source
These hypothetical inputs are not thresholds in the live poster.
Assume immediate resumption after repair, integer hours, and a constant
positive speed. Natural subtraction saturates at zero. Division truncates.
-/
def outage (households pumpRestore backup : Nat) : Nat :=
  households * (pumpRestore - backup)

def keepsWater (households pumpRestore backup : Nat) : Bool :=
  outage households pumpRestore backup == 0

def minutes (km speed : Nat) : Nat := km * 60 / speed

def reachable (target km : Nat) : Bool := decide (minutes km 30 ≤ target)

/-! ## Original proofs -/
theorem floor_independent (m : Bool) (f : Basic) (e₁ e₂ c₁ c₂ : Bool) :
    canUse m f e₁ c₁ = canUse m f e₂ c₂ := rfl

theorem best_admissible (ps : List Plan) (q : Plan) (h : best ps = some q) :
    admissible q = true := by
  induction ps generalizing q with
  | nil => simp [best] at h
  | cons p ps ih =>
    unfold best at h
    cases hb : best ps with
    | none =>
      rw [hb] at h
      by_cases ha : admissible p = true
      · simp [ha] at h
        subst h
        exact ha
      · simp [ha] at h
    | some r =>
      rw [hb] at h
      by_cases hc : (admissible p && decide (p.benefit > r.benefit)) = true
      · simp only [hc, if_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hc
        exact hc.1
      · simp only [hc, Bool.false_eq_true, if_false, Option.some.injEq] at h
        subst h
        exact ih r hb

theorem below_floor_never_chosen (ps : List Plan) (q : Plan) (h : best ps = some q) :
    q.meetsFloor = true := by
  have := best_admissible ps q h
  simp only [admissible, Bool.and_eq_true] at this
  exact this.1

theorem adding_inadmissible (p : Plan) (ps : List Plan) (h : admissible p = false) :
    best (p :: ps) = best ps := by
  cases hb : best ps with
  | none => simp [best, hb, h]
  | some r => simp [best, hb, h]

theorem life_first (s : Damage → Damage → Bool) (a b : Damage)
    (ha : a.kind = .life) (hb : b.kind ≠ .life) : before s a b = true := by
  cases b with
  | mk k =>
    cases k with
    | life => exact absurd rfl hb
    | basic => simp [before, rank, ha]
    | other => simp [before, rank, ha]

theorem ai_cannot_invoke (s d r : Bool) : invoke .ai s d r = false := by
  simp [invoke, mayInvoke]

theorem invoke_needs_record (a : Actor) (s d r : Bool) (h : invoke a s d r = true) :
    s = true ∧ d = true ∧ r = true := by
  simp only [invoke, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem house_first_backup1 : outage 2000 2 1 = 2000 := by decide
theorem house_first_backup2 : outage 2000 2 2 = 0 := by decide

theorem repair_delay : outage 2000 3 2 = 2000 := by decide

theorem pump_first_backup1 : outage 2000 1 1 = 0 := by decide

theorem house_first_backup1_rejected : keepsWater 2000 2 1 = false := by decide

theorem detour_minutes : minutes 24 30 = 48 := by decide
theorem new_route_minutes : minutes 12 30 = 24 := by decide

theorem detour_rejected : reachable 30 24 = false := by decide
theorem new_route_accepted : reachable 30 12 = true := by decide

/-! ## Tests of the obligations described in the current poster -/

structure District where
  residentsAgreed : Bool
  municipalityAgreed : Bool
  reviewCurrent : Bool
  minimum : Nat
  target : Nat

/-- Each call covers one district and service in agreed units. -/
def checkDistrict (d : District) (supply recoveryTime : Nat) : Bool :=
  d.residentsAgreed && d.municipalityAgreed && d.reviewCurrent &&
  decide (d.minimum ≤ supply) && decide (recoveryTime ≤ d.target)

theorem joint_agreement_required (d : District) (x t : Nat)
    (h : checkDistrict d x t = true) :
    d.residentsAgreed = true ∧ d.municipalityAgreed = true := by
  simp only [checkDistrict, Bool.and_eq_true] at h
  exact h.1.1.1

/-- A model of sustaining the pump until repair. The input is the combined
    duration of usable storage, backup power and deliveries at tested demand. -/
def checkWater (d : District) (supply restore covered : Nat) (safe : Bool) : Bool :=
  checkDistrict d supply restore && safe && decide (restore ≤ covered)

/-- An alternate route must work under the same flood and switch at closure. -/
def checkBridge (sameFlood switchAtClosure safe : Bool) : Bool :=
  sameFlood && switchAtClosure && safe

/-- All five forms of recourse must be usable before loss of livelihood. -/
def checkRecourse (alternative reasons interim independent inTime : Bool) : Bool :=
  alternative && reasons && interim && independent && inTime

structure Disclosure where
  costByDistrict : Bool
  timeByDistrict : Bool
  harmByDistrict : Bool
  environmentByDistrict : Bool
  methodPublishedBeforeOrder : Bool

def checkDisclosure (d : Disclosure) : Bool :=
  d.costByDistrict && d.timeByDistrict && d.harmByDistrict &&
  d.environmentByDistrict && d.methodPublishedBeforeOrder

/-- AI recommendation only. Disclosures cover the whole candidate set.
    The human procurement authority retains the award decision. -/
def recommend (d : Disclosure) (ps : List Plan) : Option Plan :=
  if checkDisclosure d then best ps else none

theorem recommendation_sound (d : Disclosure) (ps : List Plan) (q : Plan)
    (h : recommend d ps = some q) :
    checkDisclosure d = true ∧ q.meetsFloor = true ∧ q.hasRecourse = true := by
  unfold recommend at h
  split at h
  · rename_i hd
    have ok := best_admissible ps q h
    simp only [admissible, Bool.and_eq_true] at ok
    exact ⟨hd, ok⟩
  · contradiction

/-! ## The emergency file
A proposal carries three nonnegative loss scores. Smaller is better.
Compare the first unequal category. A complete tie allows either proposal.
-/
structure Loss where
  life : Nat
  basic : Nat
  other : Nat
  deriving DecidableEq, Repr

def noWorse (x y : Loss) : Bool :=
  if x.life ≠ y.life then decide (x.life < y.life)
  else if x.basic ≠ y.basic then decide (x.basic < y.basic)
  else decide (x.other ≤ y.other)

theorem less_life_harm_wins (x y : Loss) (h : x.life < y.life) :
    noWorse x y = true := by
  simp [noWorse, Nat.ne_of_lt h, h]

/-- The proposed loss profile must occur in the supplied alternatives
    and be no worse than every one of them. -/
def checkProposal (x : Loss) (options : List Loss) : Bool :=
  decide (x ∈ options) && options.all (noWorse x)

structure Record where
  disaster : Bool
  prioritiesPublished : Bool
  searchComplete : Bool
  normalServiceImpossible : Bool
  support : Bool
  reason : Bool
  scopeRecorded : Bool
  startTime : Nat
  expiry : Nat
  referredForIndependentReview : Bool

/-- Eligibility of a human decision at a given minute. Never an actuator.
    A missing disclosure or an empty plan list cannot by itself justify it. -/
def checkException (a : Actor) (ps : List Plan) (x : Loss) (options : List Loss)
    (r : Record) (now : Nat) : Bool :=
  invoke a r.support (decide (r.startTime < r.expiry)) r.reason &&
  (best ps).isNone && r.disaster && r.prioritiesPublished && r.searchComplete &&
  r.normalServiceImpossible && r.scopeRecorded && decide (r.startTime ≤ now) &&
  decide (now < r.expiry) && checkProposal x options && r.referredForIndependentReview

theorem only_officer (a : Actor) (ps : List Plan) (x : Loss) (options : List Loss)
    (r : Record) (now : Nat) (h : checkException a ps x options r now = true) :
    a = .officer := by
  cases a <;> simp [checkException, invoke, mayInvoke] at h ⊢

theorem ordinary_blocks_exception (a : Actor) (ps : List Plan) (q : Plan)
    (x : Loss) (options : List Loss) (r : Record) (now : Nat)
    (h : best ps = some q) : checkException a ps x options r now = false := by
  simp [checkException, h]

theorem exception_needs_referral (a : Actor) (ps : List Plan) (x : Loss)
    (xs : List Loss) (r : Record) (t : Nat)
    (h : checkException a ps x xs r t = true) :
    r.referredForIndependentReview = true := by
  simp only [checkException, Bool.and_eq_true] at h
  exact h.2

theorem exception_expires (a : Actor) (ps : List Plan) (x : Loss)
    (xs : List Loss) (r : Record) (t : Nat) (h : r.expiry ≤ t) :
    checkException a ps x xs r t = false := by
  simp [checkException, Nat.not_lt.mpr h]

/-- Referral is distinct from a completed, independent finding. Closure
    records the judgment, which may criticize or overturn the original act. -/
def checkClosure (r : Record) (independent heard findingLogged restored : Bool) : Bool :=
  r.referredForIndependentReview && independent && heard && findingLogged && restored

theorem closure_needs_independence (r : Record) (i heard f restored : Bool)
    (h : checkClosure r i heard f restored = true) : i = true := by
  simp only [checkClosure, Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- A prediction cannot substitute for a witnessed handover. -/
def checkDelivery (_predicted witnessed : Bool) : Bool := witnessed

/-! ## Estuary fixtures
For the pump, the example minimum is one unit per period and the target
is two hours. For the exception, times are minutes past midnight.
All scores, flags and quantities here are fictional inputs.
-/
def reed : District := ⟨true, true, true, 1, 2⟩
def shared : Disclosure := ⟨true, true, true, true, true⟩
def appeal := checkRecourse true true true true true
def lowRoad : Plan := ⟨checkBridge false true true, appeal, 999⟩
def birds : Plan := ⟨true, checkRecourse true true true false true, 900⟩
def shelf : Plan := ⟨checkBridge true true true, appeal, 7⟩
def station : Plan := ⟨checkBridge true true true, appeal, 9⟩
def roads := [lowRoad, birds, shelf, station]
def care : Loss := ⟨0, 12, 4⟩
def pump : Loss := ⟨1, 0, 0⟩
def options := [care, pump]
-- Neither ordinary response can protect BOTH full water service and life.
def failed : List Plan :=
  [⟨checkWater reed 0 1 1 true, appeal, 4⟩,
   ⟨checkWater reed 1 1 1 false, appeal, 6⟩]
def file : Record := {
  disaster := true, prioritiesPublished := true, searchComplete := true
  normalServiceImpossible := true, support := true, reason := true
  scopeRecorded := true, startTime := 250, expiry := 310
  referredForIndependentReview := true
}

/-! ## Runnable readings
Each #guard is a regression assertion. Each #eval displays a result.
Run the whole file with lean Bible2100.lean.
-/

-- Chapter 4
#eval canUse true .housing false false
#guard canUse true .housing false false

-- Chapter 5
#eval checkDistrict reed 1 2
#guard checkDistrict reed 1 2

-- Chapter 5
#eval checkDistrict { reed with residentsAgreed := false } 1 2
#guard !(checkDistrict { reed with residentsAgreed := false } 1 2)

-- Chapter 6
#eval checkWater reed 1 2 1 true
#guard !(checkWater reed 1 2 1 true)

-- Chapter 6
#eval checkWater reed 1 1 1 true
#guard checkWater reed 1 1 1 true

-- Chapter 9
#eval checkRecourse true true true false true
#guard !(checkRecourse true true true false true)

-- Chapter 9
#eval checkRecourse true true true true true
#guard checkRecourse true true true true true

-- Chapter 11
#eval checkDisclosure { shared with timeByDistrict := false }
#guard !(checkDisclosure { shared with timeByDistrict := false })

-- Chapter 12
#eval checkBridge false true true
#guard !(checkBridge false true true)

-- Chapter 13
#eval (recommend shared roads).map Plan.benefit == some 9
#guard (recommend shared roads).map Plan.benefit == some 9

-- Chapter 15
#eval checkException .ai failed care options file 250
#guard !(checkException .ai failed care options file 250)

-- Chapter 16
#eval checkProposal pump options
#guard !(checkProposal pump options)

-- Chapter 16
#eval checkException .officer failed care options file 250
#guard checkException .officer failed care options file 250

-- Chapter 17
#eval checkDelivery true false
#guard !(checkDelivery true false)

-- Chapter 17
#eval checkException .officer failed care options { file with normalServiceImpossible := false } 303
#guard !(checkException .officer failed care options { file with normalServiceImpossible := false } 303)

-- Chapter 17
#eval checkException .officer failed care options file 310
#guard !(checkException .officer failed care options file 310)

-- Chapter 18
#eval checkClosure file false true true true
#guard !(checkClosure file false true true true)

-- Chapter 18
#eval checkClosure file true true true true
#guard checkClosure file true true true true

-- Further boundary and refusal cases
#guard !checkDistrict { reed with municipalityAgreed := false } 1 2
#guard !checkDistrict { reed with reviewCurrent := false } 1 2
#guard !checkDistrict reed 0 2
#guard !checkDistrict reed 1 3
#guard !checkWater reed 1 1 1 false
#guard !checkBridge true false true
#guard !checkRecourse true true false true true
#guard !checkRecourse true true true true false
#guard (recommend { shared with methodPublishedBeforeOrder := false } roads).isNone
#guard (best [lowRoad, birds]).isNone
#guard (best []).isNone
#guard noWorse ⟨0, 1, 900⟩ ⟨0, 2, 0⟩
#guard noWorse ⟨0, 1, 1⟩ ⟨0, 1, 2⟩
#guard !checkProposal care []
#guard !checkProposal ⟨0, 0, 0⟩ options
#guard !checkException .resident failed care options file 250
#guard !checkException .officer roads care options file 250
#guard !checkException .officer failed care options file 249
#guard !checkException .officer failed care options { file with support := false } 250
#guard !checkException .officer failed care options { file with reason := false } 250
#guard !checkException .officer failed care options { file with referredForIndependentReview := false } 250
#guard !checkException .officer failed care options { file with searchComplete := false } 250
#guard !checkException .officer failed care options { file with normalServiceImpossible := false } 250
#guard !checkException .officer failed care options { file with disaster := false } 250
#guard !checkException .officer failed care options { file with scopeRecorded := false } 250
#guard !checkException .officer failed care options { file with prioritiesPublished := false } 250
#guard !checkException .officer failed care options { file with expiry := 250 } 250
#guard !checkClosure file true true false true
#guard !checkClosure file true true true false

#print axioms best_admissible
#print axioms life_first
#print axioms house_first_backup1_rejected
#print axioms recommendation_sound
#print axioms only_officer
#print axioms closure_needs_independence

end Bible2100

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
@[expose] public section

namespace Q230

/-- Printed Table 3 values in units of the rounding radius (0.005 mm/day). -/
def simplex (i p x : ℝ) : Prop := 0 ≤ i ∧ 0 ≤ p ∧ 0 ≤ x ∧ i+p+x=1

def row (B W s t : ℝ) : Prop :=
  W+s ≤ (1+t)*(B-s) ∧ (1-t)*(B+s) ≤ W-s

def mamLand (i p x : ℝ) : ℝ := 292*i+324*p+502*x
def mamGhats (i p x : ℝ) : ℝ := 210*i+254*p+452*x
def mamCentral (i p x : ℝ) : ℝ := 120*i+150*p+334*x
def mamNE (i p x : ℝ) : ℝ := 1332*i+1262*p+1546*x
def julLand (i p x : ℝ) : ℝ := 1462*i+1482*p+1250*x
def julGhats (i p x : ℝ) : ℝ := 1438*i+1400*p+1092*x
def julCentral (i p x : ℝ) : ℝ := 1744*i+1786*p+1444*x
def julNE (i p x : ℝ) : ℝ := 1926*i+1830*p+1658*x

def mamFeasible (i p x s t : ℝ) : Prop :=
  simplex i p x ∧ row (mamLand i p x) 380 s t ∧
  row (mamGhats i p x) 410 s t ∧ row (mamCentral i p x) 122 s t ∧
  row (mamNE i p x) 1686 s t

def julFeasible (i p x s t : ℝ) : Prop :=
  simplex i p x ∧ row (julLand i p x) 1652 s t ∧
  row (julGhats i p x) 1700 s t ∧ row (julCentral i p x) 2008 s t ∧
  row (julNE i p x) 2636 s t

/-- Adverse row constraints imply all lower rounding modes (including
favorable and center) for 0 ≤ t ≤ 1. -/
theorem row_mode_mono (B W s s' t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : s ≤ s') (h : row B W s' t) : row B W s t := by
  sorry

/-- Convex averaging of independently perturbed references stays
inside exactly the same unit rounding interval. -/
theorem blend_interval (i p x a b c : ℝ)
    (h : simplex i p x)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) :
    -1 ≤ i*a+p*b+x*c ∧ i*a+p*b+x*c ≤ 1 := by
  sorry

/-- Worst-case robust row over the exact independent scalar rounding
box. The blend radius is one, attained by simultaneous shifts. -/
theorem robust_row_iff (B W t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    row B W 1 t ↔ ∀ a b : ℝ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
      W+a ≤ (1+t)*(B+b) ∧ (1-t)*(B+b) ≤ W+a := by
  sorry

/-- The favorite rounding box permits some compatible W' and B' iff
the two extreme interval constraints hold. Construct a point on the
segment between opposite endpoints using a scalar λ in [0,1].
Here positive denominators require B>1. -/
theorem favorable_row_iff (B W t : ℝ) (hB : 1 < B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    row B W (-1) t ↔ ∃ a b : ℝ, -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧
      W+a ≤ (1+t)*(B+b) ∧ (1-t)*(B+b) ≤ W+a := by
  sorry

/-- Both MAM minimal-conflict pairs fail even under favorable rounding. -/
theorem mam_20_conflicts (i p x : ℝ) (hs : simplex i p x)
    (hc : row (mamCentral i p x) 122 (-1) (1/5)) :
    ¬row (mamGhats i p x) 410 (-1) (1/5) ∧
    ¬row (mamNE i p x) 1686 (-1) (1/5) := by
  sorry

theorem mam_20_robust_witnesses :
    (simplex 0 1 0 ∧ row (mamLand 0 1 0) 380 1 (1/5) ∧
      row (mamCentral 0 1 0) 122 1 (1/5)) ∧
    (simplex (1/3) 0 (2/3) ∧ row (mamLand (1/3) 0 (2/3)) 380 1 (1/5) ∧
      row (mamGhats (1/3) 0 (2/3)) 410 1 (1/5) ∧
      row (mamNE (1/3) 0 (2/3)) 1686 1 (1/5)) := by
  sorry

theorem jul_20_conflict (i p x : ℝ) (hs : simplex i p x) :
    ¬row (julNE i p x) 2636 (-1) (1/5) := by
  sorry

theorem jul_20_robust_witness :
    simplex 1 0 0 ∧ row (julLand 1 0 0) 1652 1 (1/5) ∧
    row (julGhats 1 0 0) 1700 1 (1/5) ∧ row (julCentral 1 0 0) 2008 1 (1/5) := by
  sorry

/-- The actual scaled column identity in the MAM dual argument. -/
theorem mam_dual_identity (i p x : ℝ) (h : simplex i p x) :
    92*mamGhats i p x-99*mamCentral i p x=8518-1078*i := by
  sorry

def dualP (s t : ℝ) : ℝ :=
  (8518-191*s)*(1-t^2)-92*(410+s)*(1-t)+99*(122-s)*(1+t)

/-- Exact separating polynomial P_s(t) and bound on IMD weight,
derived from two actual regional constraints; no finite grid. -/
theorem mam_dual_bound (i p x s t : ℝ) (hs : simplex i p x)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hg : row (mamGhats i p x) 410 s t)
    (hc : row (mamCentral i p x) 122 s t) :
    1078*i*(1-t^2) ≤ dualP s t := by
  sorry

theorem mam_dual_strict_mono (s t u : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) :
    dualP s t < dualP s u := by
  sorry

/-- At a zero of P_s(t), the two binding constraints must be equalities
and the IMD weight must vanish. This is the exact sharpness dual argument. -/
theorem mam_dual_equality (i p x s t : ℝ) (hs : simplex i p x)
    (ht : 0 ≤ t) (ht' : t < 1) (hz : dualP s t=0)
    (hg : row (mamGhats i p x) 410 s t)
    (hc : row (mamCentral i p x) 122 s t) :
    i=0 ∧ (1+t)*(mamGhats i p x-s)=410+s ∧
      (1-t)*(mamCentral i p x+s)=122-s := by
  sorry

/-- July+September pure IMD achieves exactly the paper's rational
sharp tolerance in each of the three rounding modes. -/
noncomputable def julT (s : ℝ) : ℝ := (2636+s)/(1926-s)-1

theorem jul_exact_values :
    julT (-1)=708/1927 ∧ julT 0=355/963 ∧ julT 1=712/1925 := by
  sorry

theorem jul_optimal_lower (i p x s t : ℝ)
    (hs : -1 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t)
    (hf : julFeasible i p x s t) :
    julT s ≤ t := by
  sorry

theorem jul_unique_optimum (i p x s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (hf : julFeasible i p x s (julT s)) :
    i=1 ∧ p=0 ∧ x=0 := by
  sorry

theorem jul_attainment :
    julFeasible 1 0 0 (-1) (julT (-1)) ∧
    julFeasible 1 0 0 0 (julT 0) ∧
    julFeasible 1 0 0 1 (julT 1) := by
  sorry

def edgeD (s : ℝ) : ℝ := 53276+42*s
def edgeE (s : ℝ) : ℝ := -16288+24*s-4*s^2
def edgePoly (s x : ℝ) : ℝ := 72864*x^2+edgeD s*x+edgeE s

noncomputable def edgeRoot (s : ℝ) : ℝ :=
  (Real.sqrt ((edgeD s)^2-4*72864*edgeE s)-edgeD s)/(2*72864)

noncomputable def mamT (s : ℝ) : ℝ :=
  (410+s)/(254-s+198*edgeRoot s)-1

theorem edge_root_exact (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    edgePoly s (edgeRoot s)=0 ∧ (21/100:ℝ) < edgeRoot s ∧ edgeRoot s < 1/4 := by
  sorry

/-- Exact algebraic root gives equal opposite binding errors at CPC-
CMORPH2 mixture. The remaining rows are checked separately. -/
theorem mam_binding_root (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    3/10 < mamT s ∧ mamT s < 1 ∧
    (1+mamT s)*(mamGhats 0 (1-edgeRoot s) (edgeRoot s)-s)=410+s ∧
    (1-mamT s)*(mamCentral 0 (1-edgeRoot s) (edgeRoot s)+s)=122-s := by
  sorry

theorem mam_edge_slack (s t x : ℝ)
    (hs : -1 ≤ s ∧ s ≤ 1) (ht : 3/10 ≤ t) (ht' : t ≤ 1)
    (hx : 21/100 ≤ x ∧ x ≤ 1/4) :
    row (mamLand 0 (1-x) x) 380 s t ∧
    row (mamNE 0 (1-x) x) 1686 s t ∧
    (1-t)*(mamGhats 0 (1-x) x+s) ≤ 410-s ∧
    122+s ≤ (1+t)*(mamCentral 0 (1-x) x-s) := by
  sorry

/-- Actual sharp algebraic MAM extremizer, with all four rows checked. -/
theorem mam_attainment (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    mamFeasible 0 (1-edgeRoot s) (edgeRoot s) s (mamT s) := by
  sorry

theorem mam_root_dual_zero (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    dualP s (mamT s)=0 := by
  sorry

/-- Global optimality for all weights on the simplex (not only edge),
for each mode; the same argument covers the whole continuous s range. -/
theorem mam_global_minimum (i p x s t : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (ht : 0 ≤ t) (hf : mamFeasible i p x s t) : mamT s ≤ t := by
  sorry

theorem mam_unique_minimum (i p x s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (hf : mamFeasible i p x s (mamT s)) :
    i=0 ∧ p=1-edgeRoot s ∧ x=edgeRoot s := by
  sorry

/-- Exact rational bisection endpoints bracket the algebraic optimum
when the dual signs are strict. -/
theorem mam_dual_bracket (s lo hi : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hlohi : lo ≤ hi)
    (hp : dualP s lo < 0) (hq : 0 < dualP s hi) :
    lo < mamT s ∧ mamT s < hi := by
  sorry

theorem mam_favorable_exact_bracket :
    (1862178392829216037811821250732395/5192296858534827628530496329220096:ℝ) < mamT (-1) ∧ mamT (-1) < (465544598207304009452955312683099/1298074214633706907132624082305024:ℝ) := by
  sorry

theorem mam_center_exact_bracket :
    (1905026242091748727596972945243465/5192296858534827628530496329220096:ℝ) < mamT (0) ∧ mamT (0) < (952513121045874363798486472621733/2596148429267413814265248164610048:ℝ) := by
  sorry

theorem mam_adverse_exact_bracket :
    (1947750376758936913834689824400589/5192296858534827628530496329220096:ℝ) < mamT (1) ∧ mamT (1) < (973875188379468456917344912200295/2596148429267413814265248164610048:ℝ) := by
  sorry

/-- The two simultaneously adverse rows alone certify the worst-refit
lower endpoint, even if weights change after revelation. -/
theorem mam_adverse_refit_lower (i p x t : ℝ) (hs : simplex i p x) (ht : 0 ≤ t)
    (hg : 411 ≤ (1+t)*(mamGhats i p x-1))
    (hc : (1-t)*(mamCentral i p x+1) ≤ 121) : mamT 1 ≤ t := by
  sorry

theorem jul_adverse_refit_lower (i p x t : ℝ) (hs : simplex i p x) (ht : 0 ≤ t)
    (hN : 2637 ≤ (1+t)*(julNE i p x-1)) : julT 1 ≤ t := by
  sorry

end Q230

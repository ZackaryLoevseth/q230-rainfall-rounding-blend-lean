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
  unfold row at *
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (sub_nonneg.mpr hs)]
  · nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr hs)]

/-- Convex averaging of independently perturbed references stays
inside exactly the same unit rounding interval. -/
theorem blend_interval (i p x a b c : ℝ)
    (h : simplex i p x)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) :
    -1 ≤ i*a+p*b+x*c ∧ i*a+p*b+x*c ≤ 1 := by
  obtain ⟨hi,hp,hx,he⟩ := h
  constructor <;> nlinarith [
    mul_nonneg hi (show 0 ≤ a+1 by linarith),
    mul_nonneg hp (show 0 ≤ b+1 by linarith),
    mul_nonneg hx (show 0 ≤ c+1 by linarith),
    mul_nonneg hi (show 0 ≤ 1-a by linarith),
    mul_nonneg hp (show 0 ≤ 1-b by linarith),
    mul_nonneg hx (show 0 ≤ 1-c by linarith)]

/-- Worst-case robust row over the exact independent scalar rounding
box. The blend radius is one, attained by simultaneous shifts. -/
theorem robust_row_iff (B W t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    row B W 1 t ↔ ∀ a b : ℝ, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
      W+a ≤ (1+t)*(B+b) ∧ (1-t)*(B+b) ≤ W+a := by
  unfold row
  constructor
  · intro h a b ha ha' hb hb'
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (show 0 ≤ b+1 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1-b by linarith)]
  · intro h
    exact ⟨(h 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
      (h (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2⟩

/-- The favorite rounding box permits some compatible W' and B' iff
the two extreme interval constraints hold. Construct a point on the
segment between opposite endpoints using a scalar λ in [0,1].
Here positive denominators require B>1. -/
theorem favorable_row_iff (B W t : ℝ) (hB : 1 < B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    row B W (-1) t ↔ ∃ a b : ℝ, -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧
      W+a ≤ (1+t)*(B+b) ∧ (1-t)*(B+b) ≤ W+a := by
  unfold row
  constructor
  · intro h
    by_cases hu : W ≤ (1+t)*B
    · by_cases hl : (1-t)*B ≤ W
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simpa using hu,by simpa using hl⟩
      · let a := min 1 ((1-t)*B-W)
        let b := (W+a)/(1-t)-B
        by_cases ht1 : t=1
        · -- Lower edge is zero; a compensates any negative W.
          subst t
          have hW : -1 ≤ W := by nlinarith [h.2]
          refine ⟨max 0 (-W),0,?_,?_,by norm_num,by norm_num,?_,?_⟩
          · have h := le_max_left 0 (-W); linarith
          · exact max_le (by norm_num) (by linarith)
          · rcases le_total 0 (-W) with hh|hh
            · rw [max_eq_right hh]; nlinarith
            · rw [max_eq_left hh]; nlinarith
          · have h := le_max_right 0 (-W); nlinarith
        · have hpos : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht' ht1)
          have ha0 : 0 ≤ a := le_min (by norm_num) (by linarith)
          have ha1 : a ≤ 1 := min_le_left _ _
          have hbEq : (1-t)*(B+b)=W+a := by
            dsimp [b]
            field_simp [ne_of_gt hpos]
            <;> ring
          have hb0 : b ≤ 0 := by
            have hmin : a ≤ (1-t)*B-W := min_le_right _ _
            by_contra! hh
            nlinarith [mul_pos hpos hh]
          have hb1 : -1 ≤ b := by
            rcases le_total 1 ((1-t)*B-W) with hh|hh
            · have hae : a=1 := min_eq_left hh
              by_contra! hb'
              have hm := mul_pos hpos (show 0 < -(b+1) by linarith)
              nlinarith [h.2]
            · have hae : a=(1-t)*B-W := min_eq_right hh
              by_contra! hb'
              nlinarith [mul_pos hpos (show 0 < -(b+1) by linarith)]
          refine ⟨a,b,by linarith,ha1,hb1,by linarith,?_,by nlinarith [hbEq]⟩
          rw [←hbEq]
          nlinarith [mul_nonneg ht (show 0 ≤ B+b by linarith)]
    · let a := max (-1) ((1+t)*B-W)
      let b := (W+a)/(1+t)-B
      have hpos : 0 < 1+t := by linarith
      have ha0 : a ≤ 0 := max_le (by norm_num) (by linarith)
      have ha1 : -1 ≤ a := le_max_left _ _
      have hbEq : (1+t)*(B+b)=W+a := by
        dsimp [b]
        field_simp [ne_of_gt hpos]
        <;> ring
      have hb0 : 0 ≤ b := by
        have hmax : (1+t)*B-W ≤ a := le_max_right _ _
        by_contra! hh
        nlinarith [mul_pos hpos (neg_pos.mpr hh)]
      have hb1 : b ≤ 1 := by
        rcases le_total (-1) ((1+t)*B-W) with hh|hh
        · have hae : a=(1+t)*B-W := max_eq_right hh
          by_contra! hb'
          nlinarith [mul_pos hpos (show 0 < b-1 by linarith)]
        · have hae : a= -1 := max_eq_left hh
          by_contra! hb'
          nlinarith [mul_pos hpos (show 0 < b-1 by linarith),h.1]
      refine ⟨a,b,ha1,by linarith,by linarith,hb1,by nlinarith [hbEq],?_⟩
      rw [←hbEq]
      nlinarith [mul_nonneg ht (show 0 ≤ B+b by linarith)]
  · rintro ⟨a,b,ha,ha',hb,hb',hu,hl⟩
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (show 0 ≤ 1-b by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ b+1 by linarith)]

/-- Both MAM minimal-conflict pairs fail even under favorable rounding. -/
theorem mam_20_conflicts (i p x : ℝ) (hs : simplex i p x)
    (hc : row (mamCentral i p x) 122 (-1) (1/5)) :
    ¬row (mamGhats i p x) 410 (-1) (1/5) ∧
    ¬row (mamNE i p x) 1686 (-1) (1/5) := by
  rcases hs with ⟨hi,hp,hx,he⟩
  unfold row mamCentral at hc
  constructor <;> intro h
  · unfold row mamGhats at h
    linarith [hc.2,h.1]
  · unfold row mamNE at h
    linarith [hc.2,h.1]

theorem mam_20_robust_witnesses :
    (simplex 0 1 0 ∧ row (mamLand 0 1 0) 380 1 (1/5) ∧
      row (mamCentral 0 1 0) 122 1 (1/5)) ∧
    (simplex (1/3) 0 (2/3) ∧ row (mamLand (1/3) 0 (2/3)) 380 1 (1/5) ∧
      row (mamGhats (1/3) 0 (2/3)) 410 1 (1/5) ∧
      row (mamNE (1/3) 0 (2/3)) 1686 1 (1/5)) := by
  norm_num [simplex,row,mamLand,mamCentral,mamGhats,mamNE]

theorem jul_20_conflict (i p x : ℝ) (hs : simplex i p x) :
    ¬row (julNE i p x) 2636 (-1) (1/5) := by
  rcases hs with ⟨hi,hp,hx,he⟩
  unfold row julNE
  intro h
  linarith [h.1]

theorem jul_20_robust_witness :
    simplex 1 0 0 ∧ row (julLand 1 0 0) 1652 1 (1/5) ∧
    row (julGhats 1 0 0) 1700 1 (1/5) ∧ row (julCentral 1 0 0) 2008 1 (1/5) := by
  norm_num [simplex,row,julLand,julGhats,julCentral]

/-- The actual scaled column identity in the MAM dual argument. -/
theorem mam_dual_identity (i p x : ℝ) (h : simplex i p x) :
    92*mamGhats i p x-99*mamCentral i p x=8518-1078*i := by
  obtain ⟨hi,hp,hx,he⟩ := h
  unfold mamGhats mamCentral
  linarith

def dualP (s t : ℝ) : ℝ :=
  (8518-191*s)*(1-t^2)-92*(410+s)*(1-t)+99*(122-s)*(1+t)

/-- Exact separating polynomial P_s(t) and bound on IMD weight,
derived from two actual regional constraints; no finite grid. -/
theorem mam_dual_bound (i p x s t : ℝ) (hs : simplex i p x)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hg : row (mamGhats i p x) 410 s t)
    (hc : row (mamCentral i p x) 122 s t) :
    1078*i*(1-t^2) ≤ dualP s t := by
  have he := mam_dual_identity i p x hs
  have hidentity := congrArg (fun k : ℝ => k*(1-t^2)) he
  unfold row at hg hc
  have h1 := mul_nonneg (show 0 ≤ 92*(1-t) by linarith)
    (sub_nonneg.mpr hg.1)
  have h2 := mul_nonneg (show 0 ≤ 99*(1+t) by linarith)
    (sub_nonneg.mpr hc.2)
  unfold dualP
  nlinarith only [h1,h2,hidentity]

theorem mam_dual_strict_mono (s t u : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) :
    dualP s t < dualP s u := by
  have h1 : 0 < 49798-7*s-(8518-191*s)*(u+t) := by
    have h2 := mul_nonneg (show 0 ≤ 8518-191*s by linarith [hs.2])
      (show 0 ≤ 2-u-t by linarith)
    nlinarith [hs.1,hs.2]
  have he : dualP s u-dualP s t=(u-t)*(49798-7*s-(8518-191*s)*(u+t)) := by
    unfold dualP; ring
  rw [←sub_pos]
  rw [he]
  exact mul_pos (sub_pos.mpr htu) h1

/-- At a zero of P_s(t), the two binding constraints must be equalities
and the IMD weight must vanish. This is the exact sharpness dual argument. -/
theorem mam_dual_equality (i p x s t : ℝ) (hs : simplex i p x)
    (ht : 0 ≤ t) (ht' : t < 1) (hz : dualP s t=0)
    (hg : row (mamGhats i p x) 410 s t)
    (hc : row (mamCentral i p x) 122 s t) :
    i=0 ∧ (1+t)*(mamGhats i p x-s)=410+s ∧
      (1-t)*(mamCentral i p x+s)=122-s := by
  have hdual := mam_dual_bound i p x s t hs ht ht'.le hg hc
  have hpos : 0 < 1-t^2 := by nlinarith [mul_pos (show 0 < 1+t by linarith) (sub_pos.mpr ht')]
  have hi0 := hs.1
  have hi : i=0 := by
    by_contra hn
    have hh := mul_pos (show 0 < 1078*i by exact mul_pos (by norm_num) (lt_of_le_of_ne hi0 (Ne.symm hn))) hpos
    linarith
  have he := mam_dual_identity i p x hs
  have hidentity := congrArg (fun k : ℝ => k*(1-t^2)) he
  unfold row at hg hc
  have h1 := mul_nonneg (show 0 ≤ 92*(1-t) by linarith)
    (sub_nonneg.mpr hg.1)
  have h2 := mul_nonneg (show 0 ≤ 99*(1+t) by linarith)
    (sub_nonneg.mpr hc.2)
  unfold dualP at hz
  have hG : (1+t)*(mamGhats i p x-s)=410+s := by
    by_contra hn
    have hh := mul_pos (show 0 < 92*(1-t) by linarith)
      (sub_pos.mpr (lt_of_le_of_ne hg.1 (Ne.symm hn)))
    have hzero := congrArg (fun k : ℝ => 1078*k*(1-t^2)) hi
    nlinarith only [hh,h2,hidentity,hz,hzero]
  have hC : (1-t)*(mamCentral i p x+s)=122-s := by
    by_contra hn
    have hh := mul_pos (show 0 < 99*(1+t) by linarith)
      (sub_pos.mpr (lt_of_le_of_ne hc.2 hn))
    have hzero := congrArg (fun k : ℝ => 1078*k*(1-t^2)) hi
    nlinarith only [h1,hh,hidentity,hz,hzero]
  exact ⟨hi,hG,hC⟩

/-- July+September pure IMD achieves exactly the paper's rational
sharp tolerance in each of the three rounding modes. -/
noncomputable def julT (s : ℝ) : ℝ := (2636+s)/(1926-s)-1

theorem jul_exact_values :
    julT (-1)=708/1927 ∧ julT 0=355/963 ∧ julT 1=712/1925 := by
  norm_num [julT]

theorem jul_optimal_lower (i p x s t : ℝ)
    (hs : -1 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t)
    (hf : julFeasible i p x s t) :
    julT s ≤ t := by
  obtain ⟨⟨hi,hp,hx,he⟩,hL,hG,hC,hN⟩ := hf
  have hmix : julNE i p x ≤ 1926 := by unfold julNE; linarith
  unfold row at hN
  unfold julT
  have hd : 0 < 1926-s := by linarith [hs.2]
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  nlinarith [hN.1,mul_nonneg (show 0 ≤ 1+t by linarith) (sub_nonneg.mpr hmix)]

theorem jul_unique_optimum (i p x s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (hf : julFeasible i p x s (julT s)) :
    i=1 ∧ p=0 ∧ x=0 := by
  obtain ⟨⟨hi,hp,hx,he⟩,hL,hG,hC,hN⟩ := hf
  have hd : 0 < 1926-s := by linarith [hs.2]
  have hT : 1+julT s=(2636+s)/(1926-s) := by unfold julT; ring
  have hpos : 0 < 1+julT s := by rw [hT]; exact div_pos (by linarith [hs.1]) hd
  have heq : (1+julT s)*(1926-s)=2636+s := by
    rw [hT]
    field_simp
  unfold row julNE at hN
  have hL' : 1926 ≤ 1926*i+1830*p+1658*x := by
    by_contra! hn
    have hh := mul_pos hpos (show 0 < 1926-(1926*i+1830*p+1658*x) by linarith)
    nlinarith only [hh,hN.1,heq]
  constructor
  · linarith
  · constructor <;> linarith

theorem jul_attainment :
    julFeasible 1 0 0 (-1) (julT (-1)) ∧
    julFeasible 1 0 0 0 (julT 0) ∧
    julFeasible 1 0 0 1 (julT 1) := by
  norm_num [julFeasible,simplex,row,julLand,julGhats,julCentral,julNE,julT]

def edgeD (s : ℝ) : ℝ := 53276+42*s
def edgeE (s : ℝ) : ℝ := -16288+24*s-4*s^2
def edgePoly (s x : ℝ) : ℝ := 72864*x^2+edgeD s*x+edgeE s

noncomputable def edgeRoot (s : ℝ) : ℝ :=
  (Real.sqrt ((edgeD s)^2-4*72864*edgeE s)-edgeD s)/(2*72864)

noncomputable def mamT (s : ℝ) : ℝ :=
  (410+s)/(254-s+198*edgeRoot s)-1

theorem edge_root_exact (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    edgePoly s (edgeRoot s)=0 ∧ (21/100:ℝ) < edgeRoot s ∧ edgeRoot s < 1/4 := by
  have hD : 0 < edgeD s := by unfold edgeD; linarith [hs.1]
  have hE : edgeE s < 0 := by unfold edgeE; nlinarith [hs.2,sq_nonneg s]
  have hdisc : 0 ≤ (edgeD s)^2-4*72864*edgeE s := by nlinarith [sq_nonneg (edgeD s)]
  have hsq := Real.sq_sqrt hdisc
  have hsr := Real.sqrt_nonneg ((edgeD s)^2-4*72864*edgeE s)
  have hroot : 0 < edgeRoot s := by
    unfold edgeRoot
    apply div_pos _ (by norm_num)
    by_contra! hh
    have hle : Real.sqrt ((edgeD s)^2-4*72864*edgeE s) ≤ edgeD s := by linarith
    have h2 := pow_le_pow_left₀ hsr hle 2
    nlinarith [hsq]
  have hpoly : edgePoly s (edgeRoot s)=0 := by
    calc
      _ = ((Real.sqrt ((edgeD s)^2-4*72864*edgeE s))^2-(edgeD s)^2+4*72864*edgeE s)/(4*72864) := by unfold edgePoly edgeRoot; ring
      _ = 0 := by rw [hsq]; ring
  refine ⟨hpoly,?_,?_⟩
  · by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 72864*((21/100:ℝ)+edgeRoot s)+edgeD s by linarith)
    have hm : edgePoly s (21/100)<0 := by
      unfold edgePoly edgeD edgeE
      nlinarith [hs.2,sq_nonneg s]
    unfold edgePoly at hp hpoly hm
    nlinarith [hp,hpoly,hm]
  · by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 72864*((1/4:ℝ)+edgeRoot s)+edgeD s by linarith)
    have hm : 0 < edgePoly s (1/4) := by
      unfold edgePoly edgeD edgeE
      have hab : s^2≤1 := by nlinarith [mul_nonneg (show 0 ≤ 1-s by linarith [hs.2]) (show 0 ≤ 1+s by linarith [hs.1])]
      nlinarith [hs.1,hab]
    unfold edgePoly at hp hpoly hm
    nlinarith [hp,hpoly,hm]

/-- Exact algebraic root gives equal opposite binding errors at CPC-
CMORPH2 mixture. The remaining rows are checked separately. -/
theorem mam_binding_root (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    3/10 < mamT s ∧ mamT s < 1 ∧
    (1+mamT s)*(mamGhats 0 (1-edgeRoot s) (edgeRoot s)-s)=410+s ∧
    (1-mamT s)*(mamCentral 0 (1-edgeRoot s) (edgeRoot s)+s)=122-s := by
  obtain ⟨hroot,hxlo,hxhi⟩ := edge_root_exact s hs
  let x := edgeRoot s
  change edgePoly s x=0 at hroot
  change (21/100:ℝ) < x at hxlo
  change x < 1/4 at hxhi
  have hden : 0 < 254-s+198*x := by linarith [hs.2]
  have he : 1+mamT s=(410+s)/(254-s+198*x) := by unfold mamT; dsimp [x]; ring
  have hG : (1+mamT s)*(254-s+198*x)=410+s := by rw [he]; field_simp
  have hTlo : 3/10 < mamT s := by
    by_contra! hh
    have hm := mul_nonneg (show 0 ≤ 3/10-mamT s by linarith) hden.le
    nlinarith [hG,hs.1,hs.2]
  have hThi : mamT s < 1 := by
    by_contra! hh
    have hm := mul_nonneg (show 0 ≤ mamT s-1 by linarith) hden.le
    nlinarith [hG,hs.1,hs.2]
  have hpoly : (410+s)*(150+s+184*x)+(122-s)*(254-s+198*x) =
      2*(254-s+198*x)*(150+s+184*x) := by
    unfold edgePoly edgeD edgeE at hroot
    nlinarith [hroot]
  have hC : (1-mamT s)*(150+s+184*x)=122-s := by
    apply mul_left_cancel₀ (show (254-s+198*x)≠0 from hden.ne')
    calc
      _ = (2*(254-s+198*x)-(1+mamT s)*(254-s+198*x))*(150+s+184*x) := by ring
      _ = _ := by rw [hG]; nlinarith [hpoly]
  refine ⟨hTlo,hThi,?_,?_⟩
  · unfold mamGhats
    change (1+mamT s)*(210*0+254*(1-x)+452*x-s)=410+s
    convert hG using 1 <;> ring
  · unfold mamCentral
    change (1-mamT s)*(120*0+150*(1-x)+334*x+s)=122-s
    convert hC using 1 <;> ring

theorem mam_edge_slack (s t x : ℝ)
    (hs : -1 ≤ s ∧ s ≤ 1) (ht : 3/10 ≤ t) (ht' : t ≤ 1)
    (hx : 21/100 ≤ x ∧ x ≤ 1/4) :
    row (mamLand 0 (1-x) x) 380 s t ∧
    row (mamNE 0 (1-x) x) 1686 s t ∧
    (1-t)*(mamGhats 0 (1-x) x+s) ≤ 410-s ∧
    122+s ≤ (1+t)*(mamCentral 0 (1-x) x-s) := by
  have hL : mamLand 0 (1-x) x=324+178*x := by unfold mamLand; ring
  have hN : mamNE 0 (1-x) x=1262+284*x := by unfold mamNE; ring
  have hG : mamGhats 0 (1-x) x=254+198*x := by unfold mamGhats; ring
  have hC : mamCentral 0 (1-x) x=150+184*x := by unfold mamCentral; ring
  simp only [row,hL,hN,hG,hC]
  have h1 := mul_nonneg (show 0 ≤ t-3/10 by linarith)
    (show 0 ≤ 324+178*x-s by linarith [hx.1,hs.2])
  have h2 := mul_nonneg (show 0 ≤ t-3/10 by linarith)
    (show 0 ≤ 324+178*x+s by linarith [hx.1,hs.1])
  have h3 := mul_nonneg (show 0 ≤ t-3/10 by linarith)
    (show 0 ≤ 1262+284*x-s by linarith [hx.1,hs.2])
  have h4 := mul_nonneg (show 0 ≤ t-3/10 by linarith)
    (show 0 ≤ 1262+284*x+s by linarith [hx.1,hs.1])
  have h5 := mul_nonneg (show 0 ≤ t-3/10 by linarith)
    (show 0 ≤ 254+198*x+s by linarith [hx.1,hs.1])
  have h6 := mul_nonneg (show 0 ≤ t-3/10 by linarith)
    (show 0 ≤ 150+184*x-s by linarith [hx.1,hs.2])
  exact ⟨⟨by nlinarith [hx.1,hs.2,h1],by nlinarith [hx.2,hs.2,h2]⟩,
    ⟨by nlinarith [hx.1,hs.2,h3],by nlinarith [hx.2,hs.2,h4]⟩,
    by nlinarith [hx.2,hs.2,h5],by nlinarith [hx.1,hs.2,h6]⟩

/-- Actual sharp algebraic MAM extremizer, with all four rows checked. -/
theorem mam_attainment (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    mamFeasible 0 (1-edgeRoot s) (edgeRoot s) s (mamT s) := by
  obtain ⟨hpoly,hxlo,hxhi⟩ := edge_root_exact s hs
  obtain ⟨ht,ht',hg,hc⟩ := mam_binding_root s hs
  obtain ⟨hL,hN,hG,hC⟩ := mam_edge_slack s (mamT s) (edgeRoot s) hs ht.le ht'.le ⟨hxlo.le,hxhi.le⟩
  refine ⟨⟨by norm_num,by linarith,by linarith,by ring⟩,hL,⟨hg.ge,hG⟩,⟨hC,hc.le⟩,hN⟩

theorem mam_root_dual_zero (s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1) :
    dualP s (mamT s)=0 := by
  obtain ⟨ht,ht',hg,hc⟩ := mam_binding_root s hs
  have hG := congrArg (fun a : ℝ => 92*a*(1-mamT s)) hg
  have hC := congrArg (fun a : ℝ => 99*a*(1+mamT s)) hc
  have he := mam_dual_identity 0 (1-edgeRoot s) (edgeRoot s)
    ⟨by norm_num,by have h := (edge_root_exact s hs).2.2; linarith,
    by have h := (edge_root_exact s hs).2.1; linarith,by ring⟩
  have he' := congrArg (fun a : ℝ => a*(1-(mamT s)^2)) he
  unfold dualP
  nlinarith only [hG,hC,he']

/-- Global optimality for all weights on the simplex (not only edge),
for each mode; the same argument covers the whole continuous s range. -/
theorem mam_global_minimum (i p x s t : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (ht : 0 ≤ t) (hf : mamFeasible i p x s t) : mamT s ≤ t := by
  by_contra! hn
  obtain ⟨hT,hT',hG,hC⟩ := mam_binding_root s hs
  obtain ⟨hS,hl,hg,hc,hnr⟩ := hf
  have ht' : t ≤ 1 := by linarith
  have hdual := mam_dual_bound i p x s t hS ht ht' hg hc
  have hP := mam_dual_strict_mono s t (mamT s) hs ht hn hT'.le
  have hz := mam_root_dual_zero s hs
  have hi := hS.1
  have hpos : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (show 0 ≤ 1-t by linarith)]
  have hh := mul_nonneg (show 0 ≤ 1078*i by positivity) hpos
  linarith

theorem mam_unique_minimum (i p x s : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (hf : mamFeasible i p x s (mamT s)) :
    i=0 ∧ p=1-edgeRoot s ∧ x=edgeRoot s := by
  obtain ⟨hT,hT',hG,hC⟩ := mam_binding_root s hs
  obtain ⟨hS,hl,hg,hc,hnr⟩ := hf
  obtain ⟨hi,heG,heC⟩ := mam_dual_equality i p x s (mamT s)
    hS (by linarith) hT' (mam_root_dual_zero s hs) hg hc
  have hprod := congrArg (fun a : ℝ => a) (heG.trans hG.symm)
  have hGe : mamGhats i p x=mamGhats 0 (1-edgeRoot s) (edgeRoot s) := by
    apply sub_left_inj.mp
    exact mul_left_cancel₀ (show (1+mamT s)≠0 by linarith) hprod
  have hsum := hS.2.2.2
  unfold mamGhats at hGe
  exact ⟨hi,by linarith,by linarith⟩

/-- Exact rational bisection endpoints bracket the algebraic optimum
when the dual signs are strict. -/
theorem mam_dual_bracket (s lo hi : ℝ) (hs : -1 ≤ s ∧ s ≤ 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hlohi : lo ≤ hi)
    (hp : dualP s lo < 0) (hq : 0 < dualP s hi) :
    lo < mamT s ∧ mamT s < hi := by
  have hz := mam_root_dual_zero s hs
  obtain ⟨ht,ht',_,_⟩ := mam_binding_root s hs
  constructor
  · by_contra! hn
    rcases lt_or_eq_of_le hn with hh|hh
    · have hm := mam_dual_strict_mono s (mamT s) lo hs (by linarith) hh (hlohi.trans hhi) 
      linarith
    · rw [←hh] at hp; linarith
  · by_contra! hn
    rcases lt_or_eq_of_le hn with hh|hh
    · have hm := mam_dual_strict_mono s hi (mamT s) hs (hlo.trans hlohi) hh ht'.le
      linarith
    · rw [hh] at hq; linarith

theorem mam_favorable_exact_bracket :
    (1862178392829216037811821250732395/5192296858534827628530496329220096:ℝ) < mamT (-1) ∧ mamT (-1) < (465544598207304009452955312683099/1298074214633706907132624082305024:ℝ) := by
  apply mam_dual_bracket
  all_goals norm_num [dualP]

theorem mam_center_exact_bracket :
    (1905026242091748727596972945243465/5192296858534827628530496329220096:ℝ) < mamT (0) ∧ mamT (0) < (952513121045874363798486472621733/2596148429267413814265248164610048:ℝ) := by
  apply mam_dual_bracket
  all_goals norm_num [dualP]

theorem mam_adverse_exact_bracket :
    (1947750376758936913834689824400589/5192296858534827628530496329220096:ℝ) < mamT (1) ∧ mamT (1) < (973875188379468456917344912200295/2596148429267413814265248164610048:ℝ) := by
  apply mam_dual_bracket
  all_goals norm_num [dualP]

/-- The two simultaneously adverse rows alone certify the worst-refit
lower endpoint, even if weights change after revelation. -/
theorem mam_adverse_refit_lower (i p x t : ℝ) (hs : simplex i p x) (ht : 0 ≤ t)
    (hg : 411 ≤ (1+t)*(mamGhats i p x-1))
    (hc : (1-t)*(mamCentral i p x+1) ≤ 121) : mamT 1 ≤ t := by
  by_contra! hn
  have hmode : (-1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 := by norm_num
  obtain ⟨hT,hT',_,_⟩ := mam_binding_root 1 hmode
  have ht' : t < 1 := by linarith
  have he := mam_dual_identity i p x hs
  have he' := congrArg (fun k : ℝ => k*(1-t^2)) he
  have h1 := mul_nonneg (show 0 ≤ 92*(1-t) by linarith) (sub_nonneg.mpr hg)
  have h2 := mul_nonneg (show 0 ≤ 99*(1+t) by linarith) (sub_nonneg.mpr hc)
  have hdual : 1078*i*(1-t^2) ≤ dualP 1 t := by unfold dualP; nlinarith only [h1,h2,he']
  have hP := mam_dual_strict_mono 1 t (mamT 1) hmode ht hn hT'.le
  have hz := mam_root_dual_zero 1 hmode
  have hi := hs.1
  have hpos : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (show 0 ≤ 1-t by linarith)]
  have hh := mul_nonneg (show 0 ≤ 1078*i by positivity) hpos
  linarith

theorem jul_adverse_refit_lower (i p x t : ℝ) (hs : simplex i p x) (ht : 0 ≤ t)
    (hN : 2637 ≤ (1+t)*(julNE i p x-1)) : julT 1 ≤ t := by
  obtain ⟨hi,hp,hx,he⟩ := hs
  have hmix : julNE i p x ≤ 1926 := by unfold julNE; linarith
  have hh := mul_nonneg (show 0 ≤ 1+t by linarith) (sub_nonneg.mpr hmix)
  norm_num [julT]
  nlinarith [hN,hh]

#print axioms mam_adverse_refit_lower
#print axioms jul_adverse_refit_lower
#print axioms mam_dual_bracket
#print axioms mam_favorable_exact_bracket
#print axioms mam_center_exact_bracket
#print axioms mam_adverse_exact_bracket
#print axioms mam_edge_slack
#print axioms mam_attainment
#print axioms mam_root_dual_zero
#print axioms mam_global_minimum
#print axioms mam_unique_minimum
#print axioms edge_root_exact
#print axioms mam_binding_root
#print axioms mam_dual_identity
#print axioms mam_dual_bound
#print axioms mam_dual_strict_mono
#print axioms mam_dual_equality
#print axioms jul_exact_values
#print axioms jul_optimal_lower
#print axioms jul_unique_optimum
#print axioms jul_attainment
#print axioms row_mode_mono
#print axioms blend_interval
#print axioms robust_row_iff
#print axioms favorable_row_iff
#print axioms mam_20_conflicts
#print axioms mam_20_robust_witnesses
#print axioms jul_20_conflict
#print axioms jul_20_robust_witness
end Q230

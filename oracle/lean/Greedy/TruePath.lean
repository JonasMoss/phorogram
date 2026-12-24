import Greedy.SampleLaw
import Greedy.Line

/-!
# From empirical knots to oscillation bounds for the true affine target

Every valid knot lies in rescaled sample space and records a discrepancy
up to one observation. This permits either allocation at a sample point.
The deterministic count bound on the full interval supplies boundedness
even on samples outside the almost-sure window estimates.
-/

open MeasureTheory OracleCount GreedyAffine GreedyLimits GreedyCoverage GreedyDisplacement
noncomputable section
namespace GreedyEmpirical

/-- A single knot records the discrepancy up to one observation. -/
def CountKnot (f : ℝ → ℝ) (b : ℝ) {n : ℕ} (X : Fin n → ℝ) (v : Knot) : Prop :=
  0 ≤ v.t ∧ v.t ≤ scale n ∧
    |b * scale n * v.z - n * (leftCDF X (v.t / scale n) -
      prim (ext f) (v.t / scale n))| ≤ 1

/-- Pointwise requirement on the valid knots, off the exceptional set. -/
def TrueGraph (b : ℝ) (n : ℕ) (F : Forest (Fin n → ℝ)) : Prop :=
  ∀ X, X ∉ F.bad → ∀ v, (F.rule X).valid v → CountKnot (line b) b X v

variable {b : ℝ} {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {p q R : ℝ}

/-- On the support, the primitive of the constant extension is the
polynomial used in the empirical loss calculation. -/
theorem prim_line_ext (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    prim (ext (line b)) x = GreedyAffine.cdf b x := by
  have h : prim (ext (line b)) x = ∫ t in (0:ℝ)..x, line b t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx.1] at ht
    exact ext_eq ⟨ht.1,ht.2.trans hx.2⟩
  rw [h,integral_line]
  simp [GreedyAffine.cdf]

/-- In a sample without ties either allocation changes a prefix count by at most one. -/
theorem count_jump (hinj : Function.Injective X) (hn : 0 < n) (x : ℝ) :
    n * rightCDF X x - n * leftCDF X x ≤ 1 := by
  let S := Finset.univ.filter fun i => X i = x
  have hs : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => hinj ?_
    exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have he (i : Fin n) : (if X i ≤ x then (1:ℝ) else 0) - (if X i < x then 1 else 0) =
      if X i = x then 1 else 0 := by
    split_ifs <;> grind
  rw [rightCDF,leftCDF,mul_div_cancel₀ _ hn',mul_div_cancel₀ _ hn',← Finset.sum_sub_distrib]
  simp_rw [he,Finset.sum_boole]
  exact_mod_cast hs

/-- The actual integer endpoints used by `Selector.toRule` satisfy the graph
condition with either allocation of a sample point. -/
theorem endpoint_countKnot (hb : 0 < b) (hn : 0 < n) (hinj : Function.Injective X)
    {e : Endpoint} (hx : e.x ∈ Set.Icc (0:ℝ) 1)
    (hk : n * leftCDF X e.x ≤ (e.k:ℝ)) (hk' : (e.k:ℝ) ≤ n * rightCDF X e.x) :
    CountKnot (line b) b X (knot b b (scale n) n e) := by
  have ht := scale_pos hn
  unfold CountKnot
  simp only [knot,mul_div_cancel_left₀ _ ht.ne',prim_line_ext b hx,
    pilotPath_eq ht (cube n).symm]
  refine ⟨mul_nonneg ht.le hx.1,mul_le_of_le_one_right ht.le hx.2,?_⟩
  have hs : b * scale n * (GreedyAffine.residual b (scale n) n e / b) =
      (e.k:ℝ) - n * GreedyAffine.cdf b e.x := by
    unfold GreedyAffine.residual
    field_simp
  rw [hs,abs_le]
  constructor <;> linarith only [hk,hk',count_jump hinj hn e.x]

/-- To verify the forest condition for an integrated-loss selector,
it suffices to check support and the two empirical prefix counts. -/
theorem trueGraph_of_selector (hb : 0 < b) (hn : 0 < n)
    {F : Forest (Fin n → ℝ)} (s : (Fin n → ℝ) → GreedyAffine.Selector b n)
    (hr : ∀ X, X ∉ F.bad →
      F.rule X = (s X).toRule (scale_pos hn) (cube n).symm b hb.ne')
    (hinj : ∀ X, X ∉ F.bad → Function.Injective X)
    (hv : ∀ X, X ∉ F.bad → ∀ e, (s X).valid e →
      e.x ∈ Set.Icc (0:ℝ) 1 ∧ n * leftCDF X e.x ≤ (e.k:ℝ) ∧
      (e.k:ℝ) ≤ n * rightCDF X e.x) :
    TrueGraph b n F := by
  intro X hX v h
  rw [hr X hX] at h
  obtain ⟨e,he,rfl⟩ := h
  obtain ⟨hx,hk,hk'⟩ := hv X hX e he
  exact endpoint_countKnot hb hn (hinj X hX) hx hk hk'

theorem counts_unit (hf : H1Density f) (hn : 0 < n) (X : Fin n → ℝ) :
    Counts f X 0 1 (((n : ℝ) + 2) / scale n) := by
  intro l r hl hlr hr
  have ht := scale_pos hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : 0 ≤ sampleMass X l r ∧ sampleMass X l r ≤ 1 := by
    rw [sampleMass_card]
    refine ⟨by positivity, (div_le_one hn').mpr ?_⟩
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
  have hl' : 0 ≤ prim (ext f) l := prim_zero.symm.trans_le (hf.dens.mono hl)
  have hr' : prim (ext f) r ≤ 1 := (hf.dens.mono hr).trans_eq hf.dens.prim_one
  have h : |massErr (ext f) X l r| ≤ 1 := by
    rw [massErr,abs_le]
    constructor <;> linarith [hf.dens.mono hlr]
  rw [div_mul_cancel₀ _ ht.ne',abs_mul,abs_of_pos hn']
  exact add_le_add (mul_le_of_le_one_right hn'.le h) le_rfl

/-- Endpoint rounding errors cost one unit each. The two units of slack
in `Counts` absorb them, even if both knots have the same position. -/
theorem countKnot_diff (hb : 0 < b) (hn : 0 < n) {v w : Knot}
    (hv : CountKnot f b X v) (hw : CountKnot f b X w)
    (hc : Counts f X p q R)
    (hl : p ≤ v.t / scale n) (hm : v.t ≤ w.t) (hr : w.t / scale n ≤ q) :
    |v.z - w.z| ≤ (1/b)*R := by
  have ht := scale_pos hn
  have h := hc _ _ hl (div_le_div_of_nonneg_right hm ht.le) hr
  rw [massErr,sampleMass_eq X (div_le_div_of_nonneg_right hm ht.le)] at h
  have h' := abs_le.mp (le_sub_iff_add_le.mpr h)
  have hv' := abs_le.mp hv.2.2
  have hw' := abs_le.mp hw.2.2
  apply (mul_le_mul_iff_right₀ (mul_pos hb ht)).mp
  rw [show b * scale n * (1/b * R) = R * scale n by field_simp,
    ← abs_of_pos (mul_pos hb ht), ← abs_mul, abs_le]
  constructor <;> linarith only [h'.1,h'.2,hv'.1,hv'.2,hw'.1,hw'.2]

theorem countKnot_osc (hb : 0 < b) (hn : 0 < n) {g : Rule} {L H : ℝ}
    (hg : ∀ v, g.valid v → CountKnot f b X v) (hc : Counts f X p q R)
    (hw : ∀ t, 0 ≤ t → t ≤ scale n → L ≤ t → t ≤ H →
      p ≤ t / scale n ∧ t / scale n ≤ q) :
    Osc g L H ((1/b)*R) := by
  intro v w hv hw' hlv hrv hlw hrw
  have h1 := hg v hv
  have h2 := hg w hw'
  have hv' := hw v.t h1.1 h1.2.1 hlv hrv
  have hw'' := hw w.t h2.1 h2.2.1 hlw hrw
  rcases le_total v.t w.t with h|h
  · exact countKnot_diff hb hn h1 h2 hc hv'.1 h hw''.2
  · rw [abs_sub_comm]
    exact countKnot_diff hb hn h2 h1 hc hw''.1 h hv'.2

private theorem clip_gap {s t : ℝ} (h : s ≤ t) :
    max 0 (min t 1) - max 0 (min s 1) ≤ t-s := by
  rcases le_total 1 s with hs|hs
  · rw [min_eq_right hs,min_eq_right (hs.trans h),sub_self]
    exact sub_nonneg.mpr h
  rcases le_total t 0 with ht|ht
  · rw [max_eq_left ((min_le_left _ _).trans ht),
      max_eq_left ((min_le_left _ _).trans (h.trans ht)),sub_self]
    exact sub_nonneg.mpr h
  rw [min_eq_left hs]
  exact sub_le_sub (max_le ht (min_le_left _ _)) (le_max_right _ _)

/-- Clip both endpoints independently. If the rescaled window misses the
support, the clipped interval is a singleton and the oscillation is vacuous. -/
theorem line_window (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) (x u : ℝ) (hu : 0 ≤ u) :
    ∃ p q, Window (line b) n 6 u p q ∧
      ∀ t, 0 ≤ t → t ≤ scale n → x-u ≤ t → t ≤ x+2*u →
        p ≤ t / scale n ∧ t / scale n ≤ q := by
  have ht := scale_pos hn
  let s := (x-u)/scale n
  let d := (x+2*u)/scale n
  let p := max 0 (min s 1)
  let q := max 0 (min d 1)
  have h : s ≤ d := div_le_div_of_nonneg_right (by linarith) ht.le
  have hpq : p ≤ q := max_le_max le_rfl (min_le_min h le_rfl)
  refine ⟨p,q,⟨(clip_mem s).1,hpq,(clip_mem d).2,?_⟩,?_⟩
  · have hf := (GreedyAffine.density hb hb').dens
    have hcap (z : ℝ) : ext (line b) z ≤ 2 := by
      unfold OracleCount.ext line
      nlinarith [mul_le_mul_of_nonneg_left (clip_mem z).2 hb]
    rw [prim_sub hf.cont]
    have hmass := intervalIntegral.integral_mono_on (μ := volume) hpq
      (hf.cont.intervalIntegrable _ _) intervalIntegrable_const (fun z _ => hcap z)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hmass
    calc
      _ ≤ (q-p)*2 := hmass
      _ ≤ (d-s)*2 := mul_le_mul_of_nonneg_right (clip_gap h) (by norm_num)
      _ = _ := by unfold d s; ring
  · intro t ht0 ht1 htl htr
    exact ⟨max_le (div_nonneg ht0 ht.le)
      ((min_le_left _ _).trans (div_le_div_of_nonneg_right htl ht.le)),
      (le_min (div_le_div_of_nonneg_right htr ht.le) ((div_le_one ht).mpr ht1)).trans
        (le_max_right _ _)⟩

/-- The known affine discrepancy path needs no stochastic assumptions on
the tree. The deterministic knot condition suffices for every sample. -/
theorem true_path {b : ℝ} (hb : 0 < b) (hb' : b ≤ 2) {n : ℕ} (hn : 0 < n)
    {F : Forest (Fin n → ℝ)} (hg : TrueGraph b n F) :
    CountPath (line b) n F 6 (1/b) := by
  have ht := scale_pos hn
  constructor
  · intro X hx
    refine ⟨(1/b)*(((n:ℝ)+2)/scale n),by positivity,fun _ _ =>
      countKnot_osc hb hn (hg X hx) (counts_unit (GreedyAffine.density hb.le hb') hn X) ?_⟩
    exact fun _ h0 h1 _ _ => ⟨div_nonneg h0 ht.le,(div_le_one ht).mpr h1⟩
  · intro x u hu
    obtain ⟨p,q,hw,hl⟩ := line_window hb.le hb' hn x u (by linarith)
    exact ⟨p,q,hw,ae_of_all _ fun X hx _ _ hc => countKnot_osc hb hn (hg X hx) hc hl⟩

#print axioms trueGraph_of_selector
#print axioms true_path

end GreedyEmpirical

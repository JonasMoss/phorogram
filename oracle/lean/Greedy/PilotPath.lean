import Greedy.Clipped
import Greedy.TruePath

/-!
# Oscillation of the greedy path for an estimated affine slope

The raw count discrepancy is always centered at the true density.
The pilot correction depends on the same sample. Its contribution on
a local window is proportional to the smaller of the window width
and the support width.
-/

open OracleCount GreedyAffine GreedyLimits GreedyCoverage GreedyDisplacement
noncomputable section
namespace GreedyEmpirical

/-- An integrated-loss selector at the sample slope, with valid endpoints
recording the unnormalized discrepancy up to one observation. The selector
is needed only on the complement of the exceptional set. -/
def PilotGraph (b : ℝ) (n : ℕ) (F : Forest (Fin n → ℝ)) : Prop :=
  ∀ X, X ∉ F.bad → b/2 ≤ clippedSlope X ∧
    ∃ (s : GreedyAffine.Selector (clippedSlope X) n)
      (ht : 0 < scale n) (hc : 0 < clippedSlope X),
      F.rule X = s.toRule ht (cube n).symm b hc.ne' ∧
      ∀ e, s.valid e → e.x ∈ Set.Icc (0:ℝ) 1 ∧
        CountKnot (line b) 1 X ⟨scale n * e.x, GreedyAffine.residual b (scale n) n e⟩

/-- It suffices to check the usual prefix counts of the actual endpoints.
A selector need not be specified on samples with a vanishing pilot slope. -/
theorem pilotGraph_of_selector {b : ℝ} {n : ℕ} {F : Forest (Fin n → ℝ)}
    (hb : 0 < b) (hn : 0 < n)
    (hc : ∀ X, X ∉ F.bad → b/2 ≤ clippedSlope X)
    (s : ∀ X, X ∉ F.bad → GreedyAffine.Selector (clippedSlope X) n)
    (hr : ∀ X, ∀ h : X ∉ F.bad, F.rule X = (s X h).toRule (scale_pos hn) (cube n).symm b
      ((half_pos hb).trans_le (hc X h)).ne')
    (hinj : ∀ X, X ∉ F.bad → Function.Injective X)
    (hv : ∀ X, ∀ h : X ∉ F.bad, ∀ e, (s X h).valid e →
      e.x ∈ Set.Icc (0:ℝ) 1 ∧ n * leftCDF X e.x ≤ (e.k:ℝ) ∧
      (e.k:ℝ) ≤ n * rightCDF X e.x) :
    PilotGraph b n F := by
  intro X h
  have ht := scale_pos hn
  refine ⟨hc X h,s X h,ht,(half_pos hb).trans_le (hc X h),hr X h,?_⟩
  intro e he
  obtain ⟨hx,hk,hk'⟩ := hv X h e he
  refine ⟨hx,?_⟩
  have hc' := endpoint_countKnot hb hn (hinj X h) hx hk hk'
  simp only [CountKnot,knot,pilotPath_eq ht (cube n).symm,one_mul] at hc' ⊢
  rw [show b * scale n * (GreedyAffine.residual b (scale n) n e / b) =
      scale n * GreedyAffine.residual b (scale n) n e by field_simp] at hc'
  exact hc'

private theorem pilot_calc {b c T A R S E d : ℝ} (hb : 0 < b) (hbc : b/2 ≤ c)
    (ht : 0 < T) (ha : 0 ≤ A) (hr : 0 ≤ R) (hs : 0 ≤ S)
    (hE : E ≤ R) (hd : d ≤ 3*T*A) (hslope : T^2 * |b-c| ≤ 12*S) :
    (E + T*|b-c|/2*d)/c ≤ (36/b)*(R+A*S) := by
  have h : T*|b-c|/2*d ≤ 18*(A*S) := by
    calc
      _ ≤ T*|b-c|/2*(3*T*A) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (T^2*|b-c|)*(3/2*A) := by ring
      _ ≤ (12*S)*(3/2*A) := mul_le_mul_of_nonneg_right hslope (by positivity)
      _ = _ := by ring
  apply (div_le_iff₀ ((half_pos hb).trans_le hbc)).mpr
  calc
    _ ≤ 18*(R+A*S) := by linarith only [hE,h,hr]
    _ = (36/b)*(R+A*S)*(b/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbc (by positivity)

/-- The same deterministic estimate applies locally and on the whole support.
Here `3*T*A` bounds the distance between any two eligible locations. -/
private theorem pilot_local {b : ℝ} {n : ℕ} {F : Forest (Fin n → ℝ)}
    (hb : 0 < b) (hn : 0 < n) (hg : PilotGraph b n F)
    {X : Fin n → ℝ} (hX : X ∉ F.bad) {L H p q A R S : ℝ}
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hs : 0 ≤ S) (hcount : Counts (line b) X p q R)
    (hslope : scale n ^ 2 * |b - clippedSlope X| ≤ 12 * S)
    (hwin : ∀ t, 0 ≤ t → t ≤ scale n → L ≤ t → t ≤ H →
      p ≤ t / scale n ∧ t / scale n ≤ q)
    (hdiam : ∀ t v, 0 ≤ t → t ≤ scale n → 0 ≤ v → v ≤ scale n →
      L ≤ t → t ≤ H → L ≤ v → v ≤ H → |t-v| ≤ 3*scale n*A) :
    Osc (F.rule X) L H ((36/b)*(R+A*S)) := by
  obtain ⟨hbc,s,ht,hc,hg',hv⟩ := hg X hX
  rw [hg']
  rintro _ _ ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩ h₁ h₂ h₃ h₄
  change L ≤ scale n * e.x at h₁
  change scale n * e.x ≤ H at h₂
  change L ≤ scale n * f.x at h₃
  change scale n * f.x ≤ H at h₄
  obtain ⟨hex,hek⟩ := hv e he
  obtain ⟨hfx,hfk⟩ := hv f hf
  have hwe := hwin _ hek.1 hek.2.1 h₁ h₂
  have hwf := hwin _ hfk.1 hfk.2.1 h₃ h₄
  have hd := hdiam _ _ hek.1 hek.2.1 hfk.1 hfk.2.1 h₁ h₂ h₃ h₄
  have he' : |GreedyAffine.residual b (scale n) n e -
      GreedyAffine.residual b (scale n) n f| ≤ R := by
    rcases le_total (scale n * e.x) (scale n * f.x) with h|h
    · simpa only [div_one,one_mul] using
        countKnot_diff zero_lt_one hn hek hfk hcount hwe.1 h hwf.2
    · rw [abs_sub_comm]
      simpa only [div_one,one_mul] using
        countKnot_diff zero_lt_one hn hfk hek hcount hwf.1 h hwe.2
  exact (pilot_increment_bound (n := n) b hc ht hex hfx).trans
    (pilot_calc hb hbc ht ha hr hs he' hd hslope)

/-- A deterministic window works uniformly over samples and simultaneous
bounds on count error and slope error. -/
theorem pilot_osc {b : ℝ} {n : ℕ} {F : Forest (Fin n → ℝ)}
    (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) (hg : PilotGraph b n F)
    (x u : ℝ) (hu : 512 ≤ u) :
    ∃ p q, Window (line b) n 6 u p q ∧ ∀ X, X ∉ F.bad → ∀ R S : ℝ,
      0 ≤ R → 0 ≤ S → Counts (line b) X p q R →
      scale n ^ 2 * |b - clippedSlope X| ≤ 12 * S →
      Osc (F.rule X) (x-u) (x+2*u) ((36/b)*(R + (min (u/scale n) 1) * S)) := by
  have ht := scale_pos hn
  have hu' : 0 ≤ u := by linarith
  obtain ⟨p,q,hw,hwin⟩ := line_window hb.le hb' hn x u hu'
  refine ⟨p,q,hw,?_⟩
  intro X hX R S hr hs hcount hslope
  refine pilot_local hb hn hg hX (le_min (div_nonneg hu' ht.le) zero_le_one)
    hr hs hcount hslope hwin ?_
  intro t v ht0 ht1 hv0 hv1 hl hlt hlv hvt
  rcases le_total (u / scale n) 1 with h|h
  · rw [min_eq_left h, mul_assoc, mul_div_cancel₀ _ ht.ne', abs_le]
    constructor <;> linarith only [hl,hlt,hlv,hvt]
  · rw [min_eq_right h,mul_one,abs_le]
    constructor <;> linarith only [ht0,ht1,hv0,hv1,ht]

/-- A pointwise bound for all intervals, with no measurability requirement
on the tree or on the selection of valid endpoints. -/
theorem pilot_bounded {b : ℝ} {n : ℕ} {F : Forest (Fin n → ℝ)}
    (hb : 0 < b) (hb' : b ≤ 2) (hn : 0 < n) (hg : PilotGraph b n F) :
    ∀ X, X ∉ F.bad → ∃ B : ℝ, 0 ≤ B ∧ ∀ l r, Osc (F.rule X) l r B := by
  intro X hX
  have ht := scale_pos hn
  let S := scale n ^ 2 * |b - clippedSlope X| / 12
  have hs : 0 ≤ S := by unfold S; positivity
  have hslope : scale n ^ 2 * |b - clippedSlope X| ≤ 12*S := by unfold S; linarith
  refine ⟨(36/b)*(((n:ℝ)+2)/scale n + 1*S),by positivity,?_⟩
  intro l r
  refine pilot_local hb hn hg hX zero_le_one (by positivity) hs
    (counts_unit (GreedyAffine.density hb.le hb') hn X) hslope ?_ ?_
  · exact fun _ h0 h1 _ _ => ⟨div_nonneg h0 ht.le,(div_le_one ht).mpr h1⟩
  · intro t v ht0 ht1 hv0 hv1 _ _ _ _
    rw [mul_one,abs_le]
    constructor <;> linarith only [ht0,ht1,hv0,hv1,ht]

#print axioms pilotGraph_of_selector
#print axioms pilot_osc
#print axioms pilot_bounded

end GreedyEmpirical

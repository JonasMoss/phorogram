module
public import FactorFour.LikeLocal
public import FactorFour.Ratio
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Likelihood: the training gain of the mixed histogram is noise minus the excess population
loss, up to a square of the empirical process and a logarithm on rare samples. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w : ℝ} {s t : Fin (k+1) → ℝ} {f : ℝ → ℝ}

def logRisk (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) :=
  kl f (mix n (fitted X t)) - kl f (average f s)
def logGain (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) :=
  logScore X (average f s) - logScore X (mix n (fitted X t))

/-- The heights of the mixed histogram. -/
def rate (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) : Fin k → ℝ :=
  mixed n fun i => freq X t i / width t i
/-- The log ratio of a mixed height to the bin average. -/
def lift (f : ℝ → ℝ) (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) (i : Fin k) :=
  Real.log (rate X t i) - Real.log (height f t i)

theorem mix_fitted (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) :
    ∀ x ∈ Ico (0:ℝ) 1, mix n (fitted X t) x = step t (rate X t) x :=
  fun _ hx => mix_step hw ht _ hx

theorem share (hn : 0 < n) : 0 < 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1 := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity,(div_le_one (by positivity)).mpr this⟩

theorem rate_bounds (hw : 0 < w) (ht : t ∈ Cuts k w) (hn : 0 < n) (X : Fin n → ℝ) (i : Fin k) :
    1/(n:ℝ) ≤ rate X t i ∧ rate X t i ≤ 1/w+1 := by
  obtain ⟨h1,h2⟩ := share hn
  have h3 : 0 ≤ freq X t i / width t i := div_nonneg (freq_nonneg X t i) (width_pos hw ht i).le
  have h4 : freq X t i / width t i ≤ 1/w :=
    div_le_div₀ zero_le_one ((le_abs_self _).trans (freq_abs hw.le ht X i)) hw (ht.2.2 i)
  unfold rate mixed
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr h2) h3]
  · nlinarith [mul_nonneg h1.le h3]

theorem rate_pos (hw : 0 < w) (ht : t ∈ Cuts k w) (hn : 0 < n) (X : Fin n → ℝ) (i : Fin k) :
    0 < rate X t i := (share hn).1.trans_le (rate_bounds hw ht hn X i).1

theorem kl_mix (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) (hn : 0 < n) (X : Fin n → ℝ) :
    kl f (mix n (fitted X t)) = -∑ i, Real.log (rate X t i) * mass f t i +
      ∫ x in (0:ℝ)..1, f x * Real.log (f x) := by
  rw [kl_step hf hw.le ht (rate_pos hw ht hn X) (mix_fitted hw.le ht X),
    logTest_step hf hw.le ht (mix_fitted hw.le ht X)]

theorem logScore_mix (hw : 0 < w) (ht : t ∈ Cuts k w) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    logScore X (mix n (fitted X t)) = -∑ i, Real.log (rate X t i) * freq X t i :=
  logScore_step hw.le ht fun i => mix_fitted hw.le ht X _ (hX i)

theorem log_profit (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (ht : t ∈ Cuts k w)
    (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (q : ℝ) :
    logGain f s X t - q * logRisk f s X t -
        (noise (likelihood f s) X t - (1+q) * excess (likelihood f s) t) =
      ∑ i, (Real.log (height f t i) - Real.log (height f s i)) * dev f X t i +
        ∑ i, (freq X t i + q * mass f t i) * lift f X t i := by
  have h1 : noise (likelihood f s) X t =
      ∑ i, Real.log (height f s i) * (dev f X t i - dev f X s i) := by
    have h := sum_jump (fun i => Real.log (height f s i)) fun j => G f X (t j) - G f X (s j)
    refine Eq.trans h.symm (Finset.sum_congr rfl fun i _ => ?_)
    unfold dev; ring
  have h2 : logScore X (average f s) = -∑ i, Real.log (height f s i) * freq X s i :=
    logScore_step hw.le hs fun _ => rfl
  unfold logGain logRisk excess likelihood lift
  unfold likelihood at h1
  rw [h1]
  dsimp only
  rw [h2,logScore_mix hw ht hX,kl_mix hf hw ht hn,kl_average hf hw hs,kl_average hf hw ht,
    add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [freq_eq hf hw.le ht,freq_eq hf hw.le hs]
  ring

theorem log_lip {b x y : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y|/b := by
  have key {x y : ℝ} (hx : b ≤ x) (hy : b ≤ y) : Real.log x - Real.log y ≤ |x-y|/b := by
    have hx' := hb.trans_le hx
    have hy' := hb.trans_le hy
    rw [← Real.log_div hx'.ne' hy'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    have : x/y - 1 = (x-y)/y := by field_simp
    rw [this]
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hb hy
  rw [abs_le]
  have := key hy hx
  rw [abs_sub_comm] at this
  exact ⟨by linarith,key hx hy⟩

theorem log_near {z : ℝ} (hz : |z| ≤ 1/2) : |Real.log (1+z) - z| ≤ 2*z^2 := by
  have h := abs_le.mp hz
  have hp : 0 < 1+z := by linarith [h.1]
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 := Real.one_sub_inv_le_log_of_pos hp
  have h3 : z - (1 - (1+z)⁻¹) ≤ 2*z^2 := by
    have : z - (1 - (1+z)⁻¹) = z^2/(1+z) := by field_simp; ring
    rw [this,div_le_iff₀ hp]
    nlinarith [sq_nonneg z,mul_nonneg (sq_nonneg z) (show 0 ≤ 1+2*z by linarith [h.1])]
  rw [abs_le]; constructor <;> linarith [sq_nonneg z]

theorem dev_le (hw : 0 < w) (ht : t ∈ Cuts k w) {X : Fin n → ℝ} {δ : ℝ}
    (hG : ∀ x ∈ Icc (0:ℝ) 1, |G f X x| ≤ δ) (i : Fin k) : |dev f X t i| ≤ 2*δ := by
  have a := abs_le.mp (hG _ (mem01 hw.le ht i.succ))
  have b := abs_le.mp (hG _ (mem01 hw.le ht i.castSucc))
  unfold dev; rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]

/-- The heights are fitted to the sample and not to f. This costs only a square of the empirical
process, and a logarithm on rare samples. -/
theorem lift_bound (hf : Density f) (hw : 0 < w) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (n : ℕ), 0 < n → ∀ (X : Fin n → ℝ) (δ q : ℝ), |q| ≤ 1/2 → (∀ i, X i ∈ Ico (0:ℝ) 1) →
      (∀ x ∈ Icc (0:ℝ) 1, |G f X x| ≤ δ) → ∀ t ∈ Cuts k w,
      |∑ i, (freq X t i + q * mass f t i) * lift f X t i| ≤ K * slack n δ := by
  obtain ⟨b,hb,hh⟩ := height_ge (k := k) hf
  let μ := b*w
  have hμ : 0 < μ := mul_pos hb hw
  let A := |Real.log (1/w+1)| + |Real.log b| + |Real.log (1/w)|
  have hA : 0 ≤ A := by positivity
  refine ⟨k*(5*(3/μ^2+4/μ)) + k*(3/2*(1+A))*(20/μ^2),by positivity,
    fun n hn X δ q hq hX hG t ht => ?_⟩
  obtain ⟨hr0,hr1⟩ := share hn
  let r := 1/(n:ℝ)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hG 0 (by simp))
  let u := 2*δ + r
  have hu : 0 < u := by have : 0 < r := hr0; positivity
  let v := δ^2 + 1/(n:ℝ)^2
  have hv : 0 ≤ v := by positivity
  have hr2 : 1/(n:ℝ)^2 = r^2 := by unfold r; ring
  have huv : u^2 ≤ 5*v := by
    unfold u v; rw [hr2]; nlinarith [sq_nonneg (δ-2*r)]
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hvs : v ≤ slack n δ := by
    change v ≤ (1+Real.log n)*v; nlinarith [mul_nonneg hlog hv]
  have hm (i) : μ ≤ mass f t i := by
    have h1 := (hh hw ht i).1
    rw [height,le_div_iff₀ (width_pos hw ht i)] at h1
    exact (mul_le_mul_of_nonneg_left (ht.2.2 i) hb.le).trans h1
  have hm1 (i) : mass f t i ≤ 1 := (le_abs_self _).trans (mass_abs hf hw.le ht i)
  have hd := dev_le hw ht hG
  have hq' := abs_le.mp hq
  have hK1 : 0 ≤ (k:ℝ)*(5*(3/μ^2+4/μ)) := by positivity
  have hK2 : 0 ≤ (k:ℝ)*(3/2*(1+A))*(20/μ^2) := by positivity
  have hS : 0 ≤ slack n δ := hv.trans hvs
  rw [add_mul]
  rcases le_or_gt (u/μ) (1/2) with hg | hg
  · -- all bins hold about the right number of observations
    let z := fun i => rate X t i * width t i / mass f t i - 1
    have hz (i) : mass f t i * z i = rate X t i * width t i - mass f t i := by
      have := (hμ.trans_le (hm i)).ne'
      unfold z; field_simp
    have hrw (i) : rate X t i * width t i = (1-r)*freq X t i + r*width t i := by
      have := (width_pos hw ht i).ne'
      unfold rate mixed r; field_simp
    have hzu (i) : |z i| ≤ u/μ := by
      have h0 := hμ.trans_le (hm i)
      have h1 : z i = (rate X t i * width t i - mass f t i)/mass f t i := by
        unfold z; field_simp
      rw [h1,abs_div,abs_of_pos h0]
      refine div_le_div₀ hu.le ?_ hμ (hm i)
      rw [hrw,freq_eq hf hw.le ht]
      have h2 := abs_le.mp (hd i)
      have h3 := width_pos hw ht i
      have h4 := width_le hw.le ht i
      have h5 := hm1 i
      have h6 : 0 < r := hr0
      have h7 : r ≤ 1 := hr1
      have h8 : |(1-r)*dev f X t i| ≤ 2*δ := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h7)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hd i)
      have h9 := abs_le.mp h8
      have h10 := mul_le_mul_of_nonneg_left h4 h6.le
      have h11 := mul_le_mul_of_nonneg_left h5 h6.le
      have h12 := mul_nonneg h6.le h3.le
      have h13 := mul_nonneg h6.le h0.le
      unfold u
      rw [abs_le]; constructor <;> linarith [h9.1,h9.2]
    have hzero : ∑ i, mass f t i * z i = 0 := by
      simp only [hz,hrw]
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        freq_sum hw.le ht hn hX,width_sum ht,mass_sum hf hw.le ht]
      ring
    have hy (i) : lift f X t i = Real.log (1 + z i) := by
      have h0 := hμ.trans_le (hm i)
      have h1 := width_pos hw ht i
      unfold lift
      rw [← Real.log_div (rate_pos hw ht hn X i).ne' (height_pos hf hw ht i).ne']
      congr 1
      unfold z height; field_simp; ring
    have he : ∑ i, (freq X t i + q * mass f t i) * lift f X t i =
        ∑ i, ((1+q) * mass f t i * (lift f X t i - z i) + dev f X t i * lift f X t i) := by
      have : ∑ i, (1+q) * (mass f t i * z i) = 0 := by rw [← Finset.mul_sum,hzero,mul_zero]
      rw [← add_zero (∑ i, ((1+q) * mass f t i * (lift f X t i - z i) + _)),← this,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [freq_eq hf hw.le ht]; ring
    have hi (i) : |(1+q) * mass f t i * (lift f X t i - z i) + dev f X t i * lift f X t i| ≤
        (3/μ^2+4/μ)*u^2 := by
      have hu0 : 0 ≤ u/μ := by positivity
      have h1 : z i^2 ≤ (u/μ)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hzu i) 2
      have h2 : |lift f X t i - z i| ≤ 2*(u/μ)^2 := by
        rw [hy]; exact (log_near ((hzu i).trans hg)).trans (by linarith)
      have h3 : |lift f X t i| ≤ 2*(u/μ) := by
        have h4 := abs_add_le (lift f X t i - z i) (z i)
        rw [sub_add_cancel] at h4
        nlinarith [hzu i]
      have h5 : |(1+q) * mass f t i| ≤ 3/2 := by
        rw [abs_mul,abs_of_pos (show 0 < 1+q by linarith),abs_of_pos (hμ.trans_le (hm i))]
        nlinarith [hm1 i,hμ.trans_le (hm i)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul (dev f X t i)]
      have h6 := mul_le_mul h5 h2 (abs_nonneg _) (by norm_num)
      have h7 := mul_le_mul (hd i) h3 (abs_nonneg _) (by positivity)
      have h8 : 2*δ*(2*(u/μ)) ≤ 4/μ*u^2 := by
        have : 4/μ*u^2 - 2*δ*(2*(u/μ)) = 4*(u/μ)*(u-δ) := by field_simp; ring
        have h9 : 0 ≤ u-δ := by have : 0 < r := hr0; unfold u; linarith
        have : 0 ≤ 4*(u/μ)*(u-δ) := by positivity
        linarith
      have h9 : 3/2*(2*(u/μ)^2) = 3/μ^2*u^2 := by field_simp
      linarith
    rw [he]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hi i)
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    have h2 : (3/μ^2+4/μ)*u^2 ≤ (3/μ^2+4/μ)*(5*slack n δ) :=
      mul_le_mul_of_nonneg_left (huv.trans (by linarith)) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)
    have h4 := mul_nonneg hK2 hS
    linarith
  · -- rare samples
    have h1 : 1 ≤ 20/μ^2*v := by
      rw [lt_div_iff₀ hμ] at hg
      have h2 : (1/2*μ)^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) hg.le 2
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    have hl (i) : |lift f X t i| ≤ (1+A)*(1+Real.log n) := by
      obtain ⟨a1,a2⟩ := rate_bounds hw ht hn X i
      obtain ⟨b1,b2,_⟩ := hh hw ht i
      have c1 := Real.log_le_log hr0 a1
      have c2 := Real.log_le_log (rate_pos hw ht hn X i) a2
      have c3 := Real.log_le_log hb b1
      have c4 := Real.log_le_log (hb.trans_le b1) b2
      rw [one_div,Real.log_inv] at c1
      have d1 := le_abs_self (Real.log (1/w+1))
      have d2 := neg_abs_le (Real.log b)
      have d3 := le_abs_self (Real.log (1/w))
      have d4 := abs_nonneg (Real.log (1/w+1))
      have d5 := abs_nonneg (Real.log b)
      have d6 := abs_nonneg (Real.log (1/w))
      have e1 : Real.log n + A ≤ (1+A)*(1+Real.log n) := by nlinarith [mul_nonneg hA hlog]
      refine le_trans ?_ e1
      unfold lift A
      rw [abs_le]; constructor <;> linarith
    have hi (i) : |(freq X t i + q * mass f t i) * lift f X t i| ≤
        3/2*((1+A)*(1+Real.log n)) := by
      have h2 := freq_abs hw.le ht X i
      rw [abs_of_nonneg (freq_nonneg X t i)] at h2
      have h3 : |freq X t i + q * mass f t i| ≤ 3/2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (freq_nonneg X t i),abs_of_pos (hμ.trans_le (hm i))]
        nlinarith [mul_le_mul hq (hm1 i) (hμ.trans_le (hm i)).le (by norm_num)]
      rw [abs_mul]
      exact mul_le_mul h3 (hl i) (abs_nonneg _) (by norm_num)
    have h2 := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hi i)
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
    have h3 : (k:ℝ)*(3/2*((1+A)*(1+Real.log n))) ≤
        (k:ℝ)*(3/2*((1+A)*(1+Real.log n)))*(20/μ^2*v) :=
      le_mul_of_one_le_right (by positivity) h1
    have h4 : (k:ℝ)*(3/2*((1+A)*(1+Real.log n)))*(20/μ^2*v) =
        k*(3/2*(1+A))*(20/μ^2)*slack n δ := by unfold slack v; ring
    have h5 := mul_nonneg hK1 hS
    linarith

/-- Likelihood satisfies the expansion that the limit theorem needs. -/
theorem likelihood_scores (hf : Density f) (hw : 0 < w) (hb : BestLogCuts f k w s) :
    Scores (likelihood f s) w (fun _ X t => logRisk f s X t) (fun _ X t => logGain f s X t) := by
  intro e he
  have hs := hb.mem
  obtain ⟨c,hc⟩ := coercive (P := likelihood f s) hw (log_regular hf hw hb) hb
  obtain ⟨K,hK,hl⟩ := lift_bound (k := k) hf hw
  obtain ⟨b,hb,hh⟩ := height_ge (k := k) hf
  obtain ⟨L,hL,hlip⟩ := height_lip (k := k) hf hw
  let K₁ := 2*(k:ℝ)*(L/b)
  have hp : 0 < e*c := mul_pos he hc.1
  refine ⟨K₁^2/(4*(e*c)) + K,by positivity,(eventually_gt_atTop 0).mono
    fun n hn X δ q hq hX hG t ht => ?_⟩
  change |logGain f s X t - q * logRisk f s X t -
    (noise (likelihood f s) X t - (1+q) * excess (likelihood f s) t)| ≤ _
  rw [log_profit hf hw hs ht hn hX]
  have hr := norm_nonneg (t-s)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hG 0 (by simp))
  have h1 : |∑ i, (Real.log (height f t i) - Real.log (height f s i)) * dev f X t i| ≤
      K₁*‖t-s‖*δ := by
    have := (Finset.abs_sum_le_sum_abs
      (fun i => (Real.log (height f t i) - Real.log (height f s i)) * dev f X t i)
      Finset.univ).trans (Finset.sum_le_card_nsmul _ _ (L*‖t-s‖/b*(2*δ)) fun i _ => by
        rw [abs_mul]
        refine mul_le_mul ((log_lip hb (hh hw ht i).1 (hh hw hs i).1).trans
          (div_le_div_of_nonneg_right (hlip s hs t ht i) hb.le)) (dev_le hw ht hG i)
          (abs_nonneg _) (by positivity))
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    refine this.trans_eq ?_
    unfold K₁; ring
  have h2 : K₁*‖t-s‖*δ ≤ e*(c*‖t-s‖^2) + K₁^2/(4*(e*c))*δ^2 := by
    have h : e*(c*‖t-s‖^2) + K₁^2/(4*(e*c))*δ^2 - K₁*‖t-s‖*δ =
        (2*(e*c)*‖t-s‖-K₁*δ)^2/(4*(e*c)) := by have := hc.1.ne'; field_simp; ring
    have : 0 ≤ (2*(e*c)*‖t-s‖-K₁*δ)^2/(4*(e*c)) := by positivity
    linarith
  have h3 : e*(c*‖t-s‖^2) ≤ _ := mul_le_mul_of_nonneg_left (hc.2 t ht) he.le
  have h4 := hl n hn X δ q hq hX hG t ht
  have h5 := mul_le_mul_of_nonneg_left (slack_ge hn δ) (show 0 ≤ K₁^2/(4*(e*c)) by positivity)
  refine (abs_add_le _ _).trans ?_
  linarith

end OracleCount.FactorFour

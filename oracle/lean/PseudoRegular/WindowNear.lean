module

public import PseudoRegular.WindowProbability
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


/-- Only near-optimal runs require a sharp estimate. The deterministic
penalty has already been dropped from the random variable in this test. -/
def NearScan : Prop :=
  ∀ A a b : ℝ, 0 < A → 0 < a → 0 < b → ∀ᶠ L : ℝ in atTop,
    ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ, j < m →
    ∃ S : Set (ℕ → ℝ), MeasurableSet S ∧ gaussLaw.real S ≤ b ∧
      ∀ᵐ g ∂gaussLaw, g ∉ S → ∀ r : ScanRun m j, L ≤ r.len δ → r.len δ ≤ 2*L →
        r.gap δ ≤ A*√(L*log L) →
        r.noise δ g ≤ √(binRate*r.len δ*log (1+r.len δ)) + a*√(L*log L)

theorem scanProbability_of_near (hm : ScanMoment) (hn : NearScan) : ScanProbability := by
  obtain ⟨C,hC,hM⟩ := hm
  intro a b ha hb
  let M := 1 + 2*C/b
  have hm1 : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hm0 : 0 < M := zero_lt_one.trans_le hm1
  filter_upwards [hM,hn (2*M) a (b/2) (by positivity) ha (by positivity)] with L hl hh
  intro δ hd m j hj
  obtain ⟨V,hi,hv,hg⟩ := hl δ hd m j hj
  obtain ⟨S,hs,hs',hs''⟩ := hh δ hd m j hj
  let T := {g | M ≤ V g ^ 8}
  have ht : gaussLaw.real (toMeasurable gaussLaw T) ≤ b/2 := by
    rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    apply le_of_mul_le_mul_left _ hm0
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hi M
    refine (h.trans hv).trans ?_
    unfold M
    field_simp
    linarith
  refine ⟨S ∪ toMeasurable gaussLaw T,hs.union (measurableSet_toMeasurable _ _),
    (measureReal_union_le _ _).trans (by linarith),?_⟩
  filter_upwards [hg,hs''] with g h h' hgood r hr hu
  by_cases e : r.gap δ ≤ 2*M*√(L*log L)
  · have h0 : 0 ≤ r.gap δ := by
      have := binRate_pos
      unfold ScanRun.gap ScanRun.ratio
      positivity
    exact (sub_le_self _ h0).trans (h' (fun hx => hgood (.inl hx)) r hr hu e)
  have hV : V g ≤ M := by
    by_contra! hgt
    apply hgood
    apply Or.inr
    apply subset_toMeasurable _ _
    exact hgt.le.trans (le_self_pow₀ (hm1.trans hgt.le) (by decide : (8:ℕ) ≠ 0))
  apply le_trans (b := 0) _ (by positivity)
  linarith [h r hr hu,mul_le_mul_of_nonneg_right hV (sqrt_nonneg (L*log L))]

theorem largePrice_of_scan (hm : ScanMoment) (hn : NearScan) : LargePrice :=
  (longScan_of_probability hm (scanProbability_of_near hm hn)).largePrice


variable {m j : ℕ}

theorem ScanRun.ratio_mul (r : ScanRun m j) (δ : ℝ) :
    (r.q:ℝ)*r.ratio δ = binRate*r.len δ := by
  unfold ratio len
  rw [Nat.cast_mul]
  ring

theorem ScanRun.gap_lower (r : ScanRun m j) {δ : ℝ} (_hd : 0 < δ) :
    binRate*r.len δ*(r.ratio δ-1)^2 ≤ 2*r.gap δ := by
  rw [← r.ratio_mul, gap]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.q) (sq_nonneg (r.ratio δ-1))]

/-- The phase cover only needs a frequency band of relative width
O((log L / L)^(1/4)). -/
theorem ScanRun.near_width (r : ScanRun m j) {δ A L : ℝ} (hd : 0 < δ) (hl : 0 < L)
    (hr : L ≤ r.len δ) (hg : r.gap δ ≤ A*√(L*log L)) :
    (r.ratio δ-1)^2 ≤ (2*A/binRate)*√(log L/L) := by
  have hv := binRate_pos
  have he : √(L*log L) = L*√(log L/L) := by
    conv_rhs => lhs; rw [← sqrt_sq hl.le]
    rw [← sqrt_mul (sq_nonneg L)]
    congr 1
    field_simp
  rw [he] at hg
  apply le_of_mul_le_mul_left _ (mul_pos hv hl)
  calc
    _ ≤ binRate*r.len δ*(r.ratio δ-1)^2 := by gcongr
    _ ≤ 2*r.gap δ := r.gap_lower hd
    _ ≤ 2*(A*(L*√(log L/L))) := by linarith
    _ = _ := by field_simp

theorem near_energy {A ε : ℝ} (_ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ, ∀ r : ScanRun m j,
      L ≤ r.len δ → r.gap δ ≤ A*√(L*log L) →
      r.energy δ ≤ (binRate/3+ε)*r.len δ := by
  let e := min (1/3:ℝ) (ε/binRate)
  have hv := binRate_pos
  have he0 : 0 < e := by unfold e; positivity
  have he1 : e ≤ 1/3 := min_le_left _ _
  have he2 : e*binRate ≤ ε := (le_div_iff₀ hv).mp (min_le_right _ _)
  have ht := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt).const_mul (2*A/binRate)
  rw [sqrt_zero,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < e^2 by positivity)),
    eventually_gt_atTop 0] with L hL hl
  intro δ hd m j r hr hg
  have hu : (r.ratio δ-1)^2 ≤ e^2 := (r.near_width hd hl hr hg).trans (le_of_lt hL)
  have h1 : 1-e ≤ r.ratio δ := by nlinarith
  have h2 : r.ratio δ ≤ 4/3 := by nlinarith
  have h3 : 1/3 + 2/3*(r.ratio δ-1)^2 ≤ (1/3+e)*r.ratio δ := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1/3+e)]
  refine (r.energy_sharp hd h2).trans ((mul_le_mul_of_nonneg_left h3
    (Nat.cast_nonneg _)).trans ?_)
  rw [mul_left_comm,r.ratio_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (hl.trans_le hr).le

end OracleCount.PseudoRegular

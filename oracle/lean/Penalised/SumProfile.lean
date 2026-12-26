module
public import Penalised.SumBound
public import Penalised.SumCells
public import Penalised.SumDom
public import Penalised.SumZero
import Mathlib.Tactic

/-! Deterministic consistency of the mean of the optimized costs.
Coverage is only needed eventually at each interior point. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def patchMean (f : ℝ → ℝ) (a b c p q : ℝ) (J : ℕ) :=
  ∫ y in Ioc a b, f y * (mean (localSlope f c y) p q J / J)

def patchLimit (f : ℝ → ℝ) (a b c p q : ℝ) :=
  ∫ y in Ioc a b, f y * H (localSlope f c y) p q

variable {f : ℝ → ℝ} {a b c p q : ℝ} {w : ℕ → ℝ} {J : ℕ}
  {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}

def CoversPatch (a b : ℝ) (w : ℕ → ℝ) (J : ℕ) {k : ℕ → ℕ}
    (x : (n : ℕ) → Fin (k n) → ℝ) :=
  (∀ᶠ n in atTop, (∀ i, a ≤ x n i) ∧ (∀ i, x n i+w n*J ≤ b) ∧
    (∀ i j, i < j → x n i+w n*J ≤ x n j)) ∧
  (∀ y ∈ Ioo a b, ∀ᶠ n in atTop, ∃ i, y ∈ Ioc (x n i) (x n i+w n*J))

def blockMeans (f : ℝ → ℝ) (n : ℕ) {m : ℕ} (x : Fin m → ℝ) (w p q : ℝ) (J : ℕ) :=
  sumMean (f ∘ x) (fun i => blockSlope f n (x i) w J) w p q J

theorem patchMean_limit (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (c : ℝ) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    Tendsto (patchMean f a b c p q) atTop (𝓝 (patchLimit f a b c p q)) := by
  let B := fun x => f x * slopeCap (localSlope f c x) p
  have hB : IntegrableOn B (Ioc a b) := by
    apply IntegrableOn.mono_set _ (Ioc_subset_Ioc ha hb)
    apply weighted_int hf c (F := fun a => slopeCap a p)
      (by unfold slopeCap; fun_prop) (K := p+3600*V)
    intro a
    rw [Real.norm_of_nonneg (slopeCap_nonneg a hp)]
    simp only [slopeCap,add_assoc,le_refl]
  unfold patchMean patchLimit
  apply tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun J => ((finiteProfile_int hf c hp hq J).mono_set (Ioc_subset_Ioc ha hb)).aestronglyMeasurable) _ hB
  · exact Eventually.of_forall fun x => (mean_limit (localSlope f c x) hp hq).const_mul (f x)
  filter_upwards with J
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h := hf.nonneg x (Icc_subset_Icc ha hb (Ioc_subset_Icc_self hx))
  rw [norm_mul,Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (mean_div_bound _ hp hq J) h

def meanStep (f : ℝ → ℝ) (n : ℕ) {m : ℕ} (x : Fin m → ℝ) (w p q : ℝ) (J : ℕ) :=
  piece x (fun i => x i+w*J)
    (fun i _ => f (x i)*(mean (blockSlope f n (x i) w J) p q J / J))

theorem CoversPatch.disjoint (hx : CoversPatch a b w J x) (hc : 0 < c) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, DisjointIntervals a b (x n) (fun i => x n i+w n*J) := by
  filter_upwards [hx.1,width_window hc zero_lt_one hw] with n hn h
  have := h.2.1
  exact ⟨hn.1,fun i => lt_add_of_pos_right _ (by positivity),hn.2.1,
    fun i j hij => (lt_or_gt_of_ne hij).imp (hn.2.2 i j) (hn.2.2 j i)⟩

theorem meanStep_ae (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 < c) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : CoversPatch a b w J x) :
    ∀ᵐ y ∂volume.restrict (Ioc a b), Tendsto
      (fun n => meanStep f n (x n) (w n) p q J y) atTop
      (𝓝 (f y * (mean (localSlope f c y) p q J / J))) := by
  have hmem : ∀ᵐ y ∂volume.restrict (Ioc a b), y ∈ Ioo a b := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem,ae_deriv_patch hf ha hb] with y hy hdy
  let R := fun n (i : Fin (k n)) => y ∈ Ioc (x n i) (x n i+w n*J)
  classical
  let l := fun n => if h : ∃ i, R n i then x n h.choose else 0
  have hl : ∀ᶠ n in atTop, ∃ i, l n = x n i ∧ R n i := by
    filter_upwards [hx.2 y hy] with n hn
    change ∃ i, R n i at hn
    exact ⟨hn.choose,dite_eq_left hn,hn.choose_spec⟩
  have h' : ∀ᶠ n in atTop, 0 ≤ l n ∧ l n < y ∧ y ≤ l n + w n*J ∧ l n+w n*J ≤ 1 := by
    filter_upwards [hl,hx.1] with n hn h
    obtain ⟨i,hi,hiy⟩ := hn
    rw [hi]
    exact ⟨ha.trans (h.1 i),hiy.1,hiy.2,(h.2.1 i).trans hb⟩
  apply (weighted_mean_point_all hf hdy (Ioo_subset_Ioo ha hb hy) hc hw h' hp hq).congr'
  filter_upwards [hl,hx.disjoint hc hJ hw] with n hn hd
  obtain ⟨i,hi,hiy⟩ := hn
  rw [hi,meanStep,piece_eq hd _ hiy]

end OracleCount.Penalised.Local

import MiddleCut.Segment

/-! # The price of the best cut

In units of the noise the score of a cut at the fraction p is |√3 s(p) + Z(p)|, with s(p) = 2√(p(1-p))
and Z = T/s. If the largest score is y, the best cut has noise at least (y - √3)², whatever its place.
`peak_mean`: already for finitely many places the mean of min(3, (y - √3)₊²) is above 1.006. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace MiddleCut
open OracleCount.Penalised.Local (Path wiener)
open OracleCount.Cart OracleCount.BrownianRange

/-- The n-th place. -/
def spot (n : ℕ) : ℝ := frac (clock n)

theorem spot_mem (n : ℕ) : spot n ∈ Icc (1/4:ℝ) (3/4) := frac_bounds _

/-- What a largest score y costs. -/
def toll (y : ℝ) : ℝ := min 3 ((max 0 (y-√3))^2)

theorem toll_mono : Monotone toll := fun a b h => by unfold toll; gcongr

theorem toll_mem (y : ℝ) : toll y ∈ Icc (0:ℝ) 3 := ⟨le_min (by norm_num) (sq_nonneg _), min_le_left _ _⟩

theorem toll_cont : Continuous toll := by unfold toll; fun_prop

theorem toll_ge {u y : ℝ} (hu : u ∈ Ioc (0:ℝ) 3) (h : √3 + √u ≤ y) : u ≤ toll y := by
  refine le_min hu.2 ?_
  have h1 : √u ≤ max 0 (y-√3) := le_max_of_le_right (by linarith)
  calc u = √u^2 := (Real.sq_sqrt hu.1.le).symm
    _ ≤ _ := by gcongr

/-- toll is 4-Lipschitz. -/
theorem toll_lip (x y : ℝ) : |toll x - toll y| ≤ 4*|x-y| := by
  have key (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : min 3 (b^2) - min 3 (a^2) ≤ 4*(b-a) := by
    rcases le_total 3 (a^2) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (by gcongr))]; linarith
    · rw [min_eq_right h]
      have h2 : a ≤ 2 := by nlinarith
      rcases le_total b 2 with hb | hb
      · have := min_le_right 3 (b^2); nlinarith
      · have := min_le_left 3 (b^2); nlinarith
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (le_of_not_ge h)
  rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (toll_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
  refine (key (max 0 (x-√3)) (max 0 (y-√3)) (le_max_left _ _) (by gcongr)).trans ?_
  have : max 0 (y-√3) ≤ max 0 (x-√3) + (y-x) :=
    max_le (add_nonneg (le_max_left _ _) (by linarith)) (by linarith [le_max_right 0 (x-√3)])
  linarith

/-- The largest of the first n+1 numbers. -/
def top (n : ℕ) (y : ℕ → ℝ) : ℝ := (Finset.range (n+1)).sup' Finset.nonempty_range_add_one y

theorem le_top {n i : ℕ} (h : i ≤ n) (y : ℕ → ℝ) : y i ≤ top n y :=
  Finset.le_sup' y (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem top_le {n : ℕ} {y : ℕ → ℝ} {c : ℝ} (h : ∀ i ≤ n, y i ≤ c) : top n y ≤ c :=
  Finset.sup'_le _ _ fun i hi => h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem top_mono (y : ℕ → ℝ) : Monotone fun n => top n y := fun _ _ h =>
  top_le fun _ hi => le_top (hi.trans h) y

theorem top_meas {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) {y : ℕ → Ω → ℝ} (h : ∀ i, Measurable (y i)) :
    Measurable fun ω => top n fun i => y i ω := by
  have : (fun ω => top n fun i => y i ω) = (Finset.range (n+1)).sup' Finset.nonempty_range_add_one y := by
    ext ω; rw [Finset.sup'_apply]; rfl
  rw [this]
  exact Finset.measurable_sup' _ fun i _ => h i

theorem top_diff (n : ℕ) (x y : ℕ → ℝ) : |top n x - top n y| ≤ ∑ i ∈ Finset.range (n+1), |x i - y i| := by
  have key (x y : ℕ → ℝ) : top n x ≤ top n y + ∑ i ∈ Finset.range (n+1), |x i - y i| :=
    top_le fun i hi => by
      have h1 := le_top hi y
      have h2 := Finset.single_le_sum (f := fun i => |x i - y i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      have := le_abs_self (x i - y i)
      linarith
  rw [abs_le]
  have h1 := key x y
  have h2 := key y x
  simp only [abs_sub_comm (y _)] at h2
  constructor <;> linarith

/-- The signed score of the cut at the n-th place. -/
def score (W : Path) (n : ℕ) : ℝ := √3*scale (spot n) + twice (spot n) W / scale (spot n)

theorem twice_meas (p : ℝ) : Measurable (twice p) := by
  unfold twice
  exact ((ContinuousMap.measurable_eval _).sub ((ContinuousMap.measurable_eval _).const_mul _)).const_mul _

theorem score_meas (n : ℕ) : Measurable fun W => score W n :=
  ((twice_meas _).div_const _).const_add _

theorem toll_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {y : Ω → ℝ} (h : Measurable y) :
    Integrable (fun ω => toll (y ω)) μ := by
  refine (integrable_const (3:ℝ)).mono' (toll_cont.measurable.comp h).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (toll_mem _).1]; exact (toll_mem _).2

theorem peak_mean : ∃ n, 1.006 < ∫ W, toll (top n (score W)) ∂wiener := by
  let g (n : ℕ) (W : Path) : ℝ := toll (top n (score W))
  let G (W : Path) : ℝ := ⨆ n, g n W
  have mg (n : ℕ) : Measurable (g n) := toll_cont.measurable.comp (top_meas n score_meas)
  have bd (W : Path) : BddAbove (range fun n => g n W) := ⟨3, by rintro _ ⟨n, rfl⟩; exact (toll_mem _).2⟩
  have mG : Measurable G := Measurable.iSup mg
  have G0 (W : Path) : 0 ≤ G W := (toll_mem _).1.trans (le_ciSup (bd W) 0)
  have G3 (W : Path) : G W ≤ 3 := ciSup_le fun n => (toll_mem _).2
  have iG : Integrable G wiener := (integrable_const (3:ℝ)).mono' mG.aestronglyMeasurable
    (ae_of_all _ fun W => by rw [Real.norm_of_nonneg (G0 W)]; exact G3 W)
  have big : 1.006 < ∫ W, G W ∂wiener := by
    rw [iG.integral_eq_integral_Ioc_meas_le (ae_of_all _ G0) (ae_of_all _ G3)]
    refine numeric.trans_le (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) ?_ ?_)
    · have hmono : Antitone fun t => wiener.real {W | t ≤ G W} :=
        fun _ _ h => measureReal_mono fun _ hv => le_trans h hv
      exact (integrable_const (1:ℝ)).mono' hmono.measurable.aestronglyMeasurable
        (ae_of_all _ fun v => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 3))] with u hu
    have h := bridge_cross √(u+1/6)
    rw [Real.sq_sqrt (by linarith [hu.1])] at h
    refine h.trans (measureReal_mono fun W hW => ?_)
    obtain ⟨n, hn⟩ := hW
    obtain ⟨h1, h2⟩ := scale_bounds (spot_mem n).1 (spot_mem n).2
    exact (toll_ge hu ((barrier h1 h2 hu.1.le hn.le).trans (le_top le_rfl (score W)))).trans (le_ciSup (bd W) n)
  have ht : Tendsto (fun n => ∫ W, g n W ∂wiener) atTop (𝓝 (∫ W, G W ∂wiener)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 3) (fun n => (mg n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun W => by
        rw [Real.norm_of_nonneg (toll_mem _).1]; exact (toll_mem _).2)
      (ae_of_all _ fun W => tendsto_atTop_ciSup (fun a b h => toll_mono (top_mono _ h)) (bd W))
  exact (ht.eventually_const_lt big).exists

end MiddleCut

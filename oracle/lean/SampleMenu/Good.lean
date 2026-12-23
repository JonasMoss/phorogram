module

public import SampleMenu.Lattice
public import SampleMenu.Move

/-! # The good blocks

Block J = [J/N, (J+1)/N]. It is good if the integral of r is nearly linear there, the mean of r is
at most R, and f is nearly linear with slope at most R. Almost every point with r < R and |f'| < R
is in a good block for large n. So the fraction of the other blocks is small. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r s : ℝ → ℝ} {c l x R ϑ θ : ℝ} {T : ℕ} {G : ℕ → ℕ}

/-- Mean of r on the block J. -/
def blockRho (r : ℝ → ℝ) (N J : ℕ) : ℝ := N * (prim r (((J:ℝ)+1)/N) - prim r ((J:ℝ)/N))

/-- f is nearly linear on the block, with slope at most R. -/
def NearLin (f : ℝ → ℝ) (R e u h : ℝ) : Prop :=
  ∃ α β : ℝ, |β| ≤ R ∧ ∀ y ∈ Icc u (u+h), |f y - (α + β*y)| ≤ e

open Classical in
/-- The good blocks. -/
def goodSet (f r : ℝ → ℝ) (R e θ : ℝ) (N G : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun J => Nearly r ((J:ℝ)/N) (1/N) (blockRho r N J) (θ/G) ∧
    blockRho r N J ≤ R ∧ NearLin f R e ((J:ℝ)/N) (1/N)

theorem goodSet_sub {e : ℝ} {N G : ℕ} : goodSet f r R e θ N G ⊆ Finset.range N :=
  by classical exact fun _ hJ => (Finset.mem_filter.1 hJ).1

/-! ### Another placement -/

theorem blocks_l1 (hr : Placement r c) (hs : Placement s c) {N : ℕ} (hN : 0 < N) :
    ∑ J ∈ Finset.range N, ∫ t in ((J:ℝ)/N)..((J:ℝ)/N + 1/N), |s t - r t| = l1 s r := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hin (J : ℕ) (hJ : J ≤ N) : (J:ℝ)/N ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hJ)⟩
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := N) (μ := volume)
    (a := fun J : ℕ => (J:ℝ)/N) (f := fun t => |s t - r t|) fun J hJ =>
      hs.diff_int hr (hin J hJ.le) (hin (J+1) hJ)
  simp only [Nat.cast_zero, zero_div, div_self hN'.ne'] at h
  rw [l1, ← h]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← add_div]; push_cast; rfl

open Classical in
/-- The blocks where s is not close to r. -/
def farSet (r s : ℝ → ℝ) (e : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun J => e < ∫ t in ((J:ℝ)/N)..((J:ℝ)/N + 1/N), |s t - r t|

theorem far_card (hr : Placement r c) (hs : Placement s c) {N : ℕ} (hN : 0 < N) (e : ℝ) :
    (farSet r s e N).card * e ≤ l1 s r := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [← blocks_l1 hr hs hN, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ _ fun J hJ => (Finset.mem_filter.1 hJ).2.le).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun J _ _ =>
    intervalIntegral.integral_nonneg_of_forall ?_ fun _ => abs_nonneg _
  have : 0 < 1/(N:ℝ) := by positivity
  linarith

theorem Nearly.other {u h ρ e e' : ℝ} (hN : Nearly r u h ρ e) (hr : Placement r c)
    (hs : Placement s c) (hu : 0 ≤ u) (hu1 : u + h ≤ 1)
    (h1 : ∫ t in u..u+h, |s t - r t| ≤ e') : Nearly s u h ρ (e + e') := fun x y hx hxy hy => by
  have h2 := hN x y hx hxy hy
  have h3 := hs.mass_diff hr (hu.trans hx) hxy (hy.trans hu1)
  have h4 : ∫ t in x..y, |s t - r t| ≤ ∫ t in u..u+h, |s t - r t| :=
    intervalIntegral.integral_mono_interval hx hxy hy (ae_of_all _ fun _ => abs_nonneg _)
      (hs.diff_int hr ⟨hu, by linarith⟩ ⟨by linarith, hu1⟩)
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ### Blocks near a point -/

/-- The block that contains x. -/
def idx (N : ℕ) (x : ℝ) : ℕ := ⌊N * x⌋₊

theorem idx_spec {N : ℕ} (hN : 0 < N) (hx : x ∈ Ico (0:ℝ) 1) :
    idx N x < N ∧ (idx N x:ℝ)/N ≤ x ∧ x < ((idx N x:ℝ)+1)/N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ N * x := mul_nonneg hN'.le hx.1
  refine ⟨(Nat.floor_lt h0).2 (by nlinarith [hx.2]), ?_, ?_⟩
  · rw [div_le_iff₀ hN', mul_comm]; exact Nat.floor_le h0
  · rw [lt_div_iff₀ hN', mul_comm]; exact Nat.lt_floor_add_one _

theorem inv_blocks (hT : 0 < T) : Tendsto (fun n => 1 / (blocks T n:ℝ)) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp (blocks_atTop hT)).const_div_atTop 1

theorem idx_left (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => (idx (blocks T n) x:ℝ) / blocks T n) atTop (𝓝 x) := by
  have h1 := (inv_blocks hT).const_sub x
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  · have := (idx_spec (blocks_pos hT hn) hx).2.2
    rw [add_div] at this; linarith
  · exact (idx_spec (blocks_pos hT hn) hx).2.1

/-- A function with a derivative at x is nearly linear on the block that contains x. -/
theorem lin_near {F : ℝ → ℝ} {a : ℝ} (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt F a x)
    {e : ℝ} (he : 0 < e) : ∀ᶠ n in atTop, ∀ y ∈ Icc ((idx (blocks T n) x:ℝ) / blocks T n)
      ((idx (blocks T n) x:ℝ) / blocks T n + 1 / blocks T n),
      |F y - F x - a*(y-x)| ≤ e * (1 / blocks T n) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.mp
    (hasDerivAt_iff_isLittleO.mp hd |>.def he)
  filter_upwards [eventually_gt_atTop 0, (inv_blocks hT).eventually_lt_const hδ]
    with n hn h2 y hy
  obtain ⟨-, h3, h4⟩ := idx_spec (blocks_pos hT hn) hx
  rw [add_div] at h4
  have h5 : |y - x| ≤ 1 / (blocks T n:ℝ) := by
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have h6 := h1 (y := y) (by rw [Real.dist_eq]; exact h5.trans_lt h2)
  simp only [Real.norm_eq_abs, smul_eq_mul] at h6
  rw [mul_comm a]
  exact h6.trans (mul_le_mul_of_nonneg_left h5 he.le)

theorem rho_tendsto (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt (prim r) (r x) x) :
    Tendsto (fun n => blockRho r (blocks T n) (idx (blocks T n) x)) atTop (𝓝 (r x)) := by
  have h1 := idx_left hT hx
  have h2 := h1.add (inv_blocks hT)
  rw [add_zero] at h2
  have h3 := straddle hd ((eventually_gt_atTop 0).mono fun n hn => by
    have := idx_spec (blocks_pos hT hn) hx
    rw [add_div] at this
    exact this.2) h1 h2
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  rw [add_sub_cancel_left, blockRho, add_div]
  field_simp

/-- G/N is bounded. -/
theorem ratio_le (hT : 0 < T) (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, (G n:ℝ) / blocks T n ≤ (l+1)*T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  filter_upwards [hG.eventually_le_const (lt_add_one l), eventually_gt_atTop 0] with n h1 hn
  have hc := cb_pos hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  have h2 : cb n ≤ blocks T n * T := blocks_mul_ge hT n
  rw [div_le_iff₀ hc] at h1
  rw [div_le_iff₀ hN]
  have h0 : 0 ≤ l + 1 := by
    by_contra h
    nlinarith [(G n).cast_nonneg (α := ℝ)]
  calc (G n:ℝ) ≤ (l+1) * cb n := h1
    _ ≤ (l+1) * (blocks T n * T) := mul_le_mul_of_nonneg_left h2 h0
    _ = _ := by ring

/-- **Almost every point is in a good block.** -/
theorem idx_good (hT : 0 < T) (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l))
    (hG0 : ∀ᶠ n in atTop, 0 < G n) (hl : 0 < l) (hθ : 0 < θ) (hϑ : 0 < ϑ)
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt (prim r) (r x) x) (hdf : HasDerivAt f (g x) x)
    (hr : r x < R) (hg : |g x| < R) :
    ∀ᶠ n in atTop, idx (blocks T n) x ∈ goodSet f r R (ϑ/cb n) θ (blocks T n) (G n) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hL : 0 < 3*((l+1)*T) := by positivity
  have he : 0 < θ/(3*((l+1)*T)) := by positivity
  have he' : 0 < ϑ/T := by positivity
  have hρ := rho_tendsto hT hx hd
  filter_upwards [lin_near hT hx hd he, lin_near hT hx hdf he', hρ.eventually_lt_const hr,
    (tendsto_iff_dist_tendsto_zero.1 hρ).eventually_le_const he, ratio_le hT hG, hG0,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 h6 hn
  rw [Real.dist_eq] at h4
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  have hGn : (0:ℝ) < G n := by exact_mod_cast h6
  have hc := cb_pos hn
  have hi := idx_spec (blocks_pos hT hn) hx
  set N := blocks T n
  set J := idx N x
  have hh : 0 < 1/(N:ℝ) := by positivity
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hi.1, fun y z hy hyz hz => ?_, h3.le,
    f x - g x * x, g x, hg.le, fun y hy => ?_⟩
  · have a1 := h1 y ⟨hy, hyz.trans hz⟩
    have a2 := h1 z ⟨hy.trans hyz, hz⟩
    have a3 : |(blockRho r N J - r x) * (z-y)| ≤ θ/(3*((l+1)*T)) * (1/N) := by
      rw [abs_mul]
      refine mul_le_mul h4 ?_ (abs_nonneg _) he.le
      rw [abs_of_nonneg (by linarith)]; linarith
    have a4 : 3 * (θ/(3*((l+1)*T)) * (1/N)) ≤ θ/G n := by
      rw [le_div_iff₀ hGn]
      calc 3 * (θ/(3*((l+1)*T)) * (1/N)) * G n = θ/((l+1)*T) * (G n / N) := by field_simp
        _ ≤ θ/((l+1)*T) * ((l+1)*T) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = θ := by field_simp
    refine le_trans ?_ a4
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · have a1 := h2 y hy
    have a2 : ϑ/T * (1/N) ≤ ϑ/cb n := by
      have h7 : cb n ≤ N * T := blocks_mul_ge hT n
      calc ϑ/T * (1/N) = ϑ/(N*T) := by field_simp
        _ ≤ ϑ/cb n := by gcongr
    refine le_trans (le_of_eq ?_) (a1.trans a2)
    congr 1; ring

/-! ### Averages over blocks -/

theorem avg_eq {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (hA : A ⊆ Finset.range N) (F : ℕ → ℝ) :
    ∫ x, blockFn (fun J => (J:ℝ)/N) A F x ∂unitVol = (∑ J ∈ A, F J)/N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [blockFn_integral fun J hJ => ?_, Finset.sum_div]
  · refine Finset.sum_congr rfl fun J _ => ?_
    push_cast
    rw [← sub_div, add_sub_cancel_left]; ring
  · have := Finset.mem_range.1 (hA hJ)
    refine ⟨by positivity, by gcongr; omega, (div_le_one hN').2 (by exact_mod_cast this)⟩

open Classical in
theorem avg_at {N : ℕ} (hN : 0 < N) {A : Finset ℕ} (hA : A ⊆ Finset.range N) (F : ℕ → ℝ)
    (hx : x ∈ Ico (0:ℝ) 1) : blockFn (fun J => (J:ℝ)/N) A F x =
      if idx N x ∈ A then F (idx N x) else 0 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2, h3⟩ := idx_spec hN hx
  have hm : ∀ i j : ℕ, i ≤ j → j ≤ N → (i:ℝ)/N ≤ (j:ℝ)/N := fun i j hij _ => by gcongr
  have hmem : x ∈ Ico ((idx N x:ℝ)/N) (((idx N x+1:ℕ):ℝ)/N) := ⟨h2, by push_cast; exact h3⟩
  split_ifs with h
  · exact blockFn_eq (q := fun J : ℕ => (J:ℝ)/N) hm hA h hmem
  · have h4 := blockFn_eq (q := fun J : ℕ => (J:ℝ)/N) (F := fun J => if J ∈ A then F J else 0) hm
      subset_rfl (Finset.mem_range.2 h1) hmem
    rw [ite_eq_right h] at h4
    rw [← h4]
    unfold blockFn
    refine Finset.sum_subset_zero_on_sdiff hA (fun J hJ => ?_) fun J hJ => ?_
    · dsimp only; rw [ite_eq_right (Finset.mem_sdiff.1 hJ).2]; simp
    · dsimp only; rw [ite_eq_left hJ]

/-- **Averages of bounded numbers that tend to zero at almost every point.** -/
theorem avg_tendsto {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, 0 < N n) {A : ℕ → Finset ℕ}
    (hA : ∀ n, A n ⊆ Finset.range (N n)) {F : ℕ → ℕ → ℝ} {C : ℝ}
    (hF : ∀ᶠ n in atTop, ∀ J ∈ A n, |F n J| ≤ C) {φ : ℝ → ℝ}
    (hx : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 ∧ Tendsto (fun n =>
      blockFn (fun J => (J:ℝ)/N n) (A n) (F n) x) atTop (𝓝 (φ x))) :
    Tendsto (fun n => (∑ J ∈ A n, F n J)/N n) atTop (𝓝 (∫ x, φ x ∂unitVol)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := unitVol) (l := atTop)
    (F := fun n => blockFn (fun J => (J:ℝ)/N n) (A n) (F n)) (f := φ) (fun _ => max C 0)
    (Eventually.of_forall fun n => (blockFn_measurable _ _ _).aestronglyMeasurable) ?_
    (integrable_const _) (hx.mono fun x h => h.2)
  · refine h.congr' ?_
    filter_upwards [hN] with n h1
    exact avg_eq h1 (hA n) _
  · filter_upwards [hN, hF] with n h1 h2
    filter_upwards [hx] with x h3
    classical
    rw [avg_at h1 (hA n) _ h3.1, Real.norm_eq_abs]
    split_ifs with h4
    · exact (h2 _ h4).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _

end OracleCount.SampleMenu

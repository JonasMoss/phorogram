module

public import GridGeneral.PlacedSum

/-! # The risk on a sequence of meshes

`MeshSeq.risk`: the least loss with knots on the meshes, times n^(2/3), has mean converging to the
integral of the grid constant with the local mesh δ(x). The upper bound joins the best chains of the
blocks. For the lower bound the end errors cost at most K √m per block. Blocks with a cell shorter
than 1/n are left out there. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g δ : ℝ → ℝ} {n m K : ℕ} {C l : ℝ} {p : ℕ → ℝ}

theorem meshLoss_integrable (hD : Dens f g) (hn : 0 < n) (h : Mesh p K) :
    Integrable (fun X => knotLoss f X (meshSet p K)) (iidLaw (densLaw f) n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ((meshOpt_integrable hD hn h.win_all).const_mul (n:ℝ)⁻¹).congr (ae_of_all _ fun X => ?_)
  dsimp only
  rw [← mesh_loss_eq hD.cont X h, inv_mul_cancel_left₀ hn']

/-- Upper bound: the complete blocks, and one bin for the rest. -/
theorem mesh_mean_le (hD : Dens f g) (hn : 0 < n) (h : Mesh p K) (m : ℕ) :
    n * ∫ X, knotLoss f X (meshSet p K) ∂iidLaw (densLaw f) n ≤
      ∑ J ∈ Finset.range (K/m), blockV f p m n J +
        (n * (1 - p (K/m*m))^2 * (∫ x in p (K/m*m)..1, g x ^ 2) + supBd g) := by
  have h1 := Nat.div_mul_le_self K m
  have hr : K/m*m + (K - K/m*m) = K := Nat.add_sub_cancel' h1
  have hi (J : ℕ) (hJ : J ∈ Finset.range (K/m)) :=
    meshOpt_integrable hD hn (h.win (block_le (Finset.mem_range.1 hJ)))
  have hw := h.win hr.le
  have h2 := meshOpt_mean_le hD hn hw
  simp only [shiftMesh, add_zero, hr, h.last] at h2
  have hs := integrable_finsetSum _ hi
  have h3 := integral_mono ((meshLoss_integrable hD hn h).const_mul (n:ℝ))
    (hs.add (meshOpt_integrable hD hn hw)) fun X => mesh_le_sum hD.cont X h hr
  rw [integral_const_mul, integral_add' hs (meshOpt_integrable hD hn hw),
    integral_finsetSum _ hi] at h3
  exact h3.trans (add_le_add le_rfl h2)

/-- Lower bound: any blocks without cells shorter than 1/n, up to the end errors. -/
theorem mesh_mean_ge (hD : Dens f g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (n m K : ℕ) (p : ℕ → ℝ) (T : Finset ℕ),
    0 < n → 0 < m → Mesh p K → T ⊆ Finset.range (K/m) →
    (∀ J ∈ T, ∀ i < m, 1 ≤ n * (p (J*m+(i+1)) - p (J*m+i))) →
    ∑ J ∈ T, blockV f p m n J ≤ n * ∫ X, knotLoss f X (meshSet p K) ∂iidLaw (densLaw f) n +
      (K/m:ℕ) * (M * √m) := by
  obtain ⟨M, hM, hE⟩ := winErr_mean hD
  refine ⟨M, hM, fun n m K p T hn hm h hT hc => ?_⟩
  have hw (J : ℕ) (hJ : J ∈ T) := h.win (block_le (Finset.mem_range.1 (hT hJ)))
  have hi (J : ℕ) (hJ : J ∈ T) := meshOpt_integrable hD hn (hw J hJ)
  have h2 (J : ℕ) (hJ : J ∈ T) := hE n m _ hm hn (hw J hJ) (hc J hJ)
  have i2 := integrable_finsetSum _ fun J h => (h2 J h).1
  have i3 := (meshLoss_integrable hD hn h).const_mul (n:ℝ)
  have h3 := integral_mono (integrable_finsetSum _ hi) (i3.add i2) fun X =>
    sum_le_mesh hD.cont X h hm (Nat.div_mul_le_self K m) hT
  rw [integral_add' i3 i2, integral_finsetSum _ hi, integral_finsetSum _ fun J h => (h2 J h).1,
    integral_const_mul] at h3
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J h => (h2 J h).2
  rw [nsmul_eq_mul] at h4
  have h5 : (T.card:ℝ) ≤ (K/m:ℕ) := by
    exact_mod_cast (Finset.card_le_card hT).trans (Finset.card_range _).le
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ M * √m)
  exact h3.trans (add_le_add le_rfl (h4.trans h6))

/-- n^(2/3) a = n a / n^(1/3). -/
theorem scaled_cb (hn : 0 < n) (a : ℝ) : (n:ℝ)^(2/3:ℝ) * a = n * a / cb n := scaled_eq hn a

variable {P : ℕ → ℕ → ℝ} {G : ℕ → ℕ}

/-- The cells after the last complete block do not matter. -/
theorem MeshSeq.rest_tendsto (h : MeshSeq P G δ C l) (hD : Dens f g) (hm : 0 < m) :
    Tendsto (fun n : ℕ => (n * (1 - P n (G n/m*m))^2 * (∫ x in P n (G n/m*m)..1, g x ^ 2) +
      supBd g) / cb n) atTop (𝓝 0) := by
  have c1 : Continuous fun y => ∫ x in (0:ℝ)..y, g x ^ 2 :=
    intervalIntegral.continuous_primitive (fun a b => hD.sq a b) 0
  have h2 : Tendsto (fun n : ℕ => ∫ x in P n (G n/m*m)..1, g x ^ 2) atTop (𝓝 0) := by
    have := ((c1.tendsto 1).comp (h.fill hm)).const_sub (∫ x in (0:ℝ)..1, g x ^ 2)
    rw [sub_self] at this
    exact this.congr fun n => intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _)
  have h3 := (h2.const_mul ((m*C)^2)).add (cb_atTop.const_div_atTop (supBd g))
  rw [mul_zero, add_zero] at h3
  have hS := (supBd_pos g).le
  have hI : ∀ᶠ n in atTop, 0 ≤ ∫ x in P n (G n/m*m)..1, g x ^ 2 := (h.rest hm).mono fun n h1 =>
    intervalIntegral.integral_nonneg_of_forall (sub_nonneg.1 h1.1) fun _ => sq_nonneg _
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [hI] with n h1
    exact div_nonneg (add_nonneg (mul_nonneg (by positivity) h1) hS) (cb_nonneg n)
  · filter_upwards [hI, h.rest hm, cb_eventually] with n h1 h4 hc
    rw [add_div]
    refine add_le_add ?_ le_rfl
    have e : (n:ℝ) * (1 - P n (G n/m*m))^2 * (∫ x in P n (G n/m*m)..1, g x ^ 2) / cb n =
        (cb n * (1 - P n (G n/m*m)))^2 * ∫ x in P n (G n/m*m)..1, g x ^ 2 := by
      rw [← cb_cube n]; field_simp
    rw [e]
    have := mul_nonneg hc.le h4.1
    have := h4.2
    gcongr

/-- **The risk on a sequence of meshes.** -/
theorem MeshSeq.risk (h : MeshSeq P G δ C l) (hD : Dens f g) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (meshSet (P n) (G n)) ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ x, gridC |g x| (f x) (δ x) ∂unitVol)) := by
  classical
  have hlim := h.fn.grid_tendsto hD
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨M, hM0, hM⟩ := mesh_mean_ge hD
    have hs : Tendsto (fun m : ℕ => M * l / √m) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    obtain ⟨m, h1, hm⟩ := ((hs.eventually_lt_const (sub_pos.2 ha)).and
      (eventually_gt_atTop 0)).exists
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h2 := h.fn.grid_le hD hm
    let T (n : ℕ) : Finset ℕ := (Finset.range (G n/m)).filter fun J =>
      ∀ i < m, 1 ≤ n * (P n (J*m+(i+1)) - P n (J*m+i))
    -- near x the cells contain many observations
    have hTx : ∀ x d k, 0 < d → NearCells P G x d m k → ∀ᶠ n in atTop, k n ∈ T n := by
      intro x d k hd hk
      have h3 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range m,
          1 ≤ n * (P n (k n*m+(i+1)) - P n (k n*m+i)) := by
        refine (Finset.eventually_all _).2 fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        have h4 := (hk.win.step (i := i) (j := i+1) (by omega) hi').pos_mul_atTop
          (by push_cast; linarith) ((tendsto_pow_atTop two_ne_zero).comp cb_atTop)
        filter_upwards [h4.eventually_ge_atTop 1] with n h5
        refine h5.trans_eq ?_
        simp only [Function.comp, shiftMesh]
        rw [← cb_cube n]; ring
      filter_upwards [hk.mem, h3] with n h4 h5
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h4.1, fun i hi => h5 i (Finset.mem_range.2 hi)⟩
    have h3 := (h.sum_tendsto hD hm (T := T) (fun n => Finset.filter_subset _ _) hTx).sub
      ((h.blocks_count hm).mul_const (M * √m))
    have e : l / m * (M * √m) = M * l / √m := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hm'.ne' (Real.sqrt_pos.2 hm').ne']
      calc l * (M * √m) * √m = M * l * (√m * √m) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hm'.le]
    rw [e] at h3
    filter_upwards [h3.eventually_const_lt (show a < _ by linarith), h.mesh,
      eventually_gt_atTop 0] with n h4 h5 hn
    rw [scaled_cb hn]
    refine h4.trans_le ?_
    have h6 := hM n m (G n) (P n) (T n) hn hm h5 (Finset.filter_subset _ _)
      fun J hJ => (Finset.mem_filter.1 hJ).2
    rw [div_mul_eq_mul_div, ← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.2 h6) (cb_nonneg n)
  · obtain ⟨m, h1, hm⟩ := ((hlim.eventually_lt_const ha).and (eventually_gt_atTop 0)).exists
    have h2 := (h.sum_tendsto hD hm (T := fun n => Finset.range (G n/m)) (fun _ => subset_rfl)
      fun x d k _ hk => hk.mem.mono fun n h3 => Finset.mem_range.2 h3.1).add
      (h.rest_tendsto hD hm)
    rw [add_zero] at h2
    filter_upwards [h2.eventually_lt_const h1, h.mesh, eventually_gt_atTop 0] with n h3 h4 hn
    rw [scaled_cb hn]
    refine lt_of_le_of_lt ?_ h3
    rw [← add_div]
    exact div_le_div_of_nonneg_right (mesh_mean_le hD hn h4 m) (cb_nonneg n)

end OracleCount.GridGeneral

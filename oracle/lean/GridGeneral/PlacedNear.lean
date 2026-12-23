module

public import GridGeneral.Placed
public import GridGeneral.Risk

/-! # Local mesh widths of placed grids

The placements R n have L¹ distances to r with a finite sum, and G n ~ l n^(1/3). Then the meshes
form a `MeshSeq` with δ(x) = 1/(l r(x)). The averages of |R n - r| over the blocks of m cells tend
to zero at almost every x, and the integral of r is differentiable at almost every x. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {r : ℝ → ℝ} {R : ℕ → ℝ → ℝ} {G : ℕ → ℕ} {P : ℕ → ℕ → ℝ} {c l x : ℝ} {m : ℕ}

/-- Meshes P n of the placements R n. -/
structure PlacedSeq (r : ℝ → ℝ) (R : ℕ → ℝ → ℝ) (G : ℕ → ℕ) (P : ℕ → ℕ → ℝ) (c l : ℝ) : Prop where
  c_pos : 0 < c
  l_pos : 0 < l
  lim : Placement r c
  seq : ∀ n, Placement (R n) c
  conv : Tendsto (fun n => l1 (R n) r) atTop (𝓝 0)
  count : Tendsto (fun n => (G n:ℝ) / cb n) atTop (𝓝 l)
  mesh : ∀ᶠ n in atTop, Mesh (P n) (G n)
  mass : ∀ᶠ n in atTop, ∀ i ≤ G n, prim (R n) (P n i) = i / G n

section
variable (h : PlacedSeq r R G P c l)
include h

theorem PlacedSeq.G_atTop : Tendsto (fun n => (G n:ℝ)) atTop atTop := crit_atTop h.l_pos h.count

theorem PlacedSeq.scale : Tendsto (fun n => cb n / G n) atTop (𝓝 (1 / l)) := by
  simpa only [inv_div, one_div] using h.count.inv₀ h.l_pos.ne'

/-- No cell is longer than C n^(-1/3) with C = 2/(c l). -/
theorem PlacedSeq.gap : ∀ᶠ n in atTop, ∀ i < G n, cb n * (P n (i+1) - P n i) ≤ 2 / (c * l) := by
  have h1 := h.scale.div_const c
  have hc := h.c_pos
  have hl := h.l_pos
  have e : 1 / l / c < 2 / (c * l) := by
    rw [div_div, mul_comm l c]; exact div_lt_div_of_pos_right one_lt_two (by positivity)
  filter_upwards [h.mesh, h.mass, h1.eventually_lt_const e, cb_eventually] with n h2 h3 h4 hcb i hi
  refine le_trans ?_ h4.le
  have h5 := (h.seq n).sub_ge (h2.win_all.mem hi.le).1 (h2.lt i (i+1) (by omega) hi).le
    (h2.win_all.mem hi).2
  rw [h3 _ hi, h3 _ hi.le, ← sub_div] at h5
  push_cast at h5
  rw [add_sub_cancel_left] at h5
  rw [le_div_iff₀ hc]
  calc cb n * (P n (i+1) - P n i) * c = cb n * (c * (P n (i+1) - P n i)) := by ring
    _ ≤ cb n * (1 / G n) := mul_le_mul_of_nonneg_left h5 hcb.le
    _ = _ := by ring

/-- The local width is a mesh function. -/
theorem PlacedSeq.meshFn : MeshFn (fun x => 1 / (l * r x)) (2 / (c * l)) := by
  have hc := h.c_pos
  have hl := h.l_pos
  have h1 : Integrable r unitVol := h.lim.int.1
  refine ⟨(h1.aestronglyMeasurable.aemeasurable.const_mul l).const_div 1, ?_, ?_⟩
  · filter_upwards [h.lim.low] with x hx
    have h2 : c * l ≤ l * r x := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hx hl.le
    have h3 : 0 < c * l := by positivity
    refine ⟨one_div_pos.2 (h3.trans_le h2), (one_div_le_one_div_of_le h3 h2).trans ?_⟩
    exact div_le_div_of_nonneg_right one_le_two h3.le
  · simpa only [one_div_one_div] using h1.const_mul l

theorem PlacedSeq.total : ∫ x, 1 / (1 / (l * r x)) ∂unitVol = l := by
  have := h.lim.mass
  rw [intervalIntegral.integral_of_le zero_le_one] at this
  simp only [one_div_one_div]
  rw [integral_const_mul, unitVol, this, mul_one]

/-- The block that contains x. -/
theorem PlacedSeq.block (hm : 0 < m) (hx : x ∈ Ico (0:ℝ) 1) : ∀ᶠ n in atTop,
    ⌊G n * prim (R n) x / m⌋₊ < G n / m ∧
      x ∈ Ico (P n (⌊G n * prim (R n) x / m⌋₊ * m))
        (P n ((⌊G n * prim (R n) x / m⌋₊ + 1) * m)) := by
  have hc := h.c_pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' : x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hx
  have h1 : 0 < 1 - prim r x := by
    have := h.lim.sub_ge hx.1 hx.2.le le_rfl
    rw [show prim r 1 = 1 from h.lim.mass] at this
    exact (mul_pos hc (sub_pos.2 hx.2)).trans_le this
  have h2 := (h.G_atTop.const_div_atTop (m:ℝ)).add h.conv
  rw [add_zero] at h2
  filter_upwards [h2.eventually_lt_const h1, h.mesh, h.mass] with n h3 h4 h5
  have hG : (0:ℝ) < G n := by exact_mod_cast h4.pos
  have h6 := abs_le.1 ((h.seq n).prim_diff h.lim hx')
  have h0 : 0 ≤ prim (R n) x := by
    have := (h.seq n).sub_ge le_rfl hx.1 hx.2.le
    rw [prim_zero, sub_zero, sub_zero] at this
    exact (mul_nonneg hc.le hx.1).trans this
  set k := ⌊G n * prim (R n) x / m⌋₊
  have h7 : (k:ℝ) * m ≤ G n * prim (R n) x := (le_div_iff₀ hm').1 (Nat.floor_le (by positivity))
  have h8 : G n * prim (R n) x < ((k:ℝ)+1) * m := (div_lt_iff₀ hm').1 (Nat.lt_floor_add_one _)
  have h9 : ((k:ℝ)+1) * m ≤ G n := by
    have : (m:ℝ) / G n < 1 - prim (R n) x := by linarith [h6.2]
    rw [div_lt_iff₀ hG] at this
    linarith
  have h10 : (k+1) * m ≤ G n := by exact_mod_cast h9
  have h11 : k * m ≤ G n := (Nat.mul_le_mul_right m (Nat.le_succ k)).trans h10
  refine ⟨(Nat.le_div_iff_mul_le hm).2 h10, ?_, ?_⟩
  · rw [← (h.seq n).le_iff hc (h4.win_all.mem h11) hx', h5 _ h11, div_le_iff₀ hG]
    push_cast; linarith
  · rw [← (h.seq n).lt_iff hc hx' (h4.win_all.mem h10), h5 _ h10, lt_div_iff₀ hG]
    push_cast; linarith

/-- The widths of the cells near a good point x. -/
theorem PlacedSeq.near (hm : 0 < m) (hx : x ∈ Ico (0:ℝ) 1) (hr : c ≤ r x)
    (hd : HasDerivAt (prim r) (r x) x)
    (he : Tendsto (fun n => blockErr (R n) r (P n) m (G n / m) x) atTop (𝓝 0)) :
    ∃ k, NearCells P G x (1 / (l * r x)) m k := by
  have hc := h.c_pos
  have hl := h.l_pos
  have hr0 : 0 < r x := hc.trans_le hr
  obtain ⟨k, hb⟩ : ∃ k : ℕ → ℕ, ∀ᶠ n in atTop, k n < G n / m ∧
      x ∈ Ico (P n (k n * m)) (P n ((k n + 1) * m)) := ⟨_, h.block hm hx⟩
  let A : ℝ := m * (2 / (c * l))
  have hA : 0 ≤ A := by positivity
  let u (n : ℕ) : ℝ := P n (k n * m)
  let w (n : ℕ) : ℝ := P n (k n * m + m) - u n
  -- the block is short
  have hw : ∀ᶠ n in atTop, 0 ≤ w n ∧ cb n * w n ≤ A := by
    filter_upwards [h.mesh, h.gap, hb] with n h1 h2 h3
    have h4 := block_le h3.1
    exact ⟨sub_nonneg.2 (h1.win_all.le (by omega) h4), gap_sum h2 _ _ h4⟩
  have hin : ∀ᶠ n in atTop, ∀ i ≤ m, |P n (k n * m + i) - x| ≤ w n := by
    filter_upwards [h.mesh, hb] with n h1 h3 i hi
    have h4 := block_le h3.1
    have h5 := h1.win_all.le (i := k n*m) (j := k n*m+i) (by omega) (by omega)
    have h6 := h1.win_all.le (i := k n*m+i) (j := k n*m+m) (by omega) h4
    have h7 := h3.2
    rw [Nat.succ_mul] at h7
    rw [abs_le]
    constructor <;> simp only [w, u] <;> linarith [h7.1, h7.2.le]
  have hmon (n : ℕ) (h1 : Mesh (P n) (G n)) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ G n / m) :
      P n (i*m) ≤ P n (j*m) := h1.win_all.le (Nat.mul_le_mul_right m hij)
    ((Nat.mul_le_mul_right m hj).trans (Nat.div_mul_le_self _ _))
  refine ⟨k, hb, ⟨?_, ?_, fun i hi => ?_⟩⟩
  · filter_upwards [h.mesh, hb] with n h1 h3 using h1.win (block_le h3.1)
  · filter_upwards [hb] with n h3
    simp only [shiftMesh, add_zero]
    have := h3.2
    rw [Nat.succ_mul] at this
    exact Ico_subset_Icc_self this
  · -- masses of the first i cells
    let v (n : ℕ) : ℝ := P n (k n * m + i)
    have h1 : Tendsto (fun n => cb n * (prim (R n) (v n) - prim (R n) (u n))) atTop
        (𝓝 (i * (1 / l))) := by
      refine (h.scale.const_mul (i:ℝ)).congr' ?_
      filter_upwards [h.mass, hb] with n h2 h3
      have h4 := block_le h3.1
      simp only [v, u]
      rw [h2 _ (show k n * m + i ≤ G n by omega), h2 _ (show k n * m ≤ G n by omega)]
      push_cast; ring
    have h2 : Tendsto (fun n => cb n * ((prim (R n) (v n) - prim (R n) (u n)) -
        (prim r (v n) - prim r (u n)))) atTop (𝓝 0) := by
      have hlim := he.const_mul A
      rw [mul_zero] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [h.mesh, hb, hw, cb_eventually] with n h3 h4 h5 hcb
      have h7 := block_le h4.1
      have h8 := h3.win_all.mem (i := k n*m) (by omega)
      have h9 := h3.win_all.le (i := k n*m) (j := k n*m+i) (by omega) (by omega)
      have h10 := h3.win_all.le (i := k n*m+i) (j := k n*m+m) (by omega) h7
      have h11 := h3.win_all.mem h7
      have hw0 : 0 < w n := sub_pos.2 (h3.lt _ _ (by omega) h7)
      have h12 := (h.seq n).mass_diff h.lim h8.1 h9 (h10.trans h11.2)
      have h13 : ∫ t in u n..v n, |R n t - r t| ≤ ∫ t in u n..P n (k n*m+m), |R n t - r t| :=
        intervalIntegral.integral_mono_interval le_rfl h9 h10 (ae_of_all _ fun _ => abs_nonneg _)
          ((h.seq n).diff_int h.lim h8 h11)
      have h14 : blockErr (R n) r (P n) m (G n / m) x =
          (∫ t in u n..P n (k n*m+m), |R n t - r t|) / w n := by
        refine (blockFn_eq (hmon n h3) subset_rfl (Finset.mem_range.2 h4.1) h4.2).trans ?_
        simp only [Nat.succ_mul, u, w]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hcb, h14]
      have h15 : 0 ≤ (∫ t in u n..P n (k n*m+m), |R n t - r t|) / w n :=
        div_nonneg (intervalIntegral.integral_nonneg_of_forall (h9.trans h10)
          fun _ => abs_nonneg _) hw0.le
      calc _ ≤ cb n * ∫ t in u n..P n (k n*m+m), |R n t - r t| :=
            mul_le_mul_of_nonneg_left (h12.trans h13) hcb.le
        _ = cb n * w n * ((∫ t in u n..P n (k n*m+m), |R n t - r t|) / w n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h5.2 h15
    -- the integral of r is nearly linear
    have h3 : Tendsto (fun n => cb n * ((prim r (v n) - prim r (u n)) -
        r x * (v n - u n))) atTop (𝓝 0) := by
      refine tendsto_zero_of_small (A := 2 * A) (by positivity) fun ϑ h0 _ => ?_
      obtain ⟨e, he0, he1⟩ := Metric.eventually_nhds_iff.mp
        (hasDerivAt_iff_isLittleO.mp hd |>.def h0)
      filter_upwards [hin, hw, cb_eventually, cb_atTop.eventually_gt_atTop (A/e)]
        with n h4 h5 hcb h6
      have h7 : w n < e := by
        rw [div_lt_iff₀ he0] at h6
        by_contra h8
        have := mul_le_mul_of_nonneg_left (not_lt.1 h8) hcb.le
        linarith [h5.2]
      have key (j : ℕ) (hj : j ≤ m) : |prim r (P n (k n*m+j)) - prim r x -
          (P n (k n*m+j) - x) * r x| ≤ ϑ * w n := by
        have h8 := he1 (y := P n (k n*m+j)) ((h4 j hj).trans_lt h7)
        simp only [Real.norm_eq_abs, smul_eq_mul] at h8
        exact h8.trans (mul_le_mul_of_nonneg_left (h4 j hj) h0.le)
      have h8 := key i hi
      have h9 := key 0 (Nat.zero_le m)
      rw [add_zero] at h9
      rw [abs_mul, abs_of_pos hcb]
      have h10 : |(prim r (v n) - prim r (u n)) - r x * (v n - u n)| ≤ 2 * (ϑ * w n) := by
        simp only [v, u]
        rw [abs_le] at h8 h9 ⊢
        constructor <;> linarith [h8.1, h8.2, h9.1, h9.2]
      calc _ ≤ cb n * (2 * (ϑ * w n)) := mul_le_mul_of_nonneg_left h10 hcb.le
        _ = 2 * ϑ * (cb n * w n) := by ring
        _ ≤ 2 * ϑ * A := mul_le_mul_of_nonneg_left h5.2 (by positivity)
        _ = _ := by ring
    have h4 := ((h1.sub h2).sub h3).div_const (r x)
    have e : ((i:ℝ) * (1 / l) - 0 - 0) / r x = i * (1 / (l * r x)) := by
      rw [sub_zero, sub_zero]; field_simp
    rw [e] at h4
    refine h4.congr fun n => ?_
    simp only [shiftMesh, add_zero, v, u]
    field_simp; ring

end
end OracleCount.GridGeneral

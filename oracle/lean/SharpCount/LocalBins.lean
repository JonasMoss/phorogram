module

public import SharpCount.Osc

/-! # Local facts for nearly optimal partitions

(L1) `short_bin`: a bin near z is not longer than a multiple of the growth constant at z.
(L2) `energy_bound`: the cost between two knots is bounded by the cost of a single bin.
`cell_slope` combines them: the integral of the absolute slope over a short interval at z has a
bound that depends on the growth constant only. -/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

variable {δ : ℝ} {W : ℕ → ℝ} {π : Finset ℕ} {i j p q m z x : ℕ}

/-- The interpolation stays between the values at the knots. -/
theorem itp_near (hδ : 0 < δ) (h : i < j) (h1 : i ≤ x) (h2 : x ≤ j) {w B : ℝ}
    (hi : |W i - w| ≤ B) (hj : |W j - w| ≤ B) : |itp δ W i j x - w| ≤ B := by
  have hw := wid_pos hδ h
  have a1 := wid_nonneg hδ h1
  have a2 := wid_nonneg hδ h2
  have e : itp δ W i j x - w =
      (wid δ x j * (W i - w) + wid δ i x * (W j - w)) / wid δ i j := by
    rw [itp, slp, ← wid_add δ i x j] at *
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  calc _ ≤ wid δ x j * |W i - w| + wid δ i x * |W j - w| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg a1, abs_of_nonneg a2]
    _ ≤ wid δ x j * B + wid δ i x * B := by gcongr
    _ = _ := by rw [← wid_add δ i x j]; ring

/-- A long bin whose values stay close to one number can be split with a gain above one. -/
theorem long_bin (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : i < j) {Y w : ℝ} (hY : 0 ≤ Y)
    (hW : ∀ x, i ≤ x → x ≤ j → |W x - w| ≤ Y * (2 + wid δ i j))
    (hex : stepOf (cst δ W) i j ≤ best (cst δ W) i j + 1) : wid δ i j ≤ 72 * (1+Y) := by
  by_contra hc
  rw [not_le] at hc
  set v := wid δ i j with hv
  have hv72 : 72 < v := by linarith
  have hd : (2:ℝ) ≤ (j:ℝ) - i := by
    have h1 : v = ((j:ℝ)-i)*δ := rfl
    have h2 : (0:ℝ) < (j:ℝ)-i := sub_pos.2 (Nat.cast_lt.2 h)
    nlinarith
  have hij : i + 2 ≤ j := by
    have : ((i+2 : ℕ):ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  set k := (i+j)/2 with hk
  have k1 : i < k := by omega
  have k2 : k < j := by omega
  have k3 : (2*k : ℝ) ≤ i + j := by exact_mod_cast (show 2*k ≤ i+j by omega)
  have k4 : (i + j : ℝ) ≤ 2*k+1 := by exact_mod_cast (show i+j ≤ 2*k+1 by omega)
  have hs := stepOf_split (W := W) hδ k1 k2
  have hb := (best_add (cst δ W) k1.le k2.le).trans
    (add_le_add (best_le_step _ k1) (best_le_step _ k2))
  have ha := wid_add δ i k j
  have a0 := wid_pos hδ k1
  have b0 := wid_pos hδ k2
  have a1 : wid δ i k ≤ wid δ k j := by unfold wid; gcongr ?_ * _; linarith
  have a2 : wid δ k j ≤ wid δ i k + δ := by
    have : wid δ k j - wid δ i k = (i+j-2*k)*δ := by unfold wid; ring
    nlinarith
  rw [← hv] at hs ha
  set α := wid δ i k
  set β := wid δ k j
  set D := W k - itp δ W i j k with hD
  have hD1 : |D| ≤ 4*Y*v := by
    have h1 := hW k k1.le k2.le
    have h2 := itp_near hδ h k1.le k2.le (hW i le_rfl h.le) (hW j h.le le_rfl)
    have h3 : D = (W k - w) - (itp δ W i j k - w) := by rw [hD]; ring
    rw [h3]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith
  have hD2 : D^2 ≤ 16*Y^2*v^2 := by
    rw [← sq_abs]
    calc |D|^2 ≤ (4*Y*v)^2 := by gcongr
      _ = _ := by ring
  have hab : v^2/9 ≤ α*β := by
    have h1 : v/3 ≤ α := by linarith
    have h2 : v/3 ≤ β := by linarith
    calc v^2/9 = v/3*(v/3) := by ring
      _ ≤ _ := by gcongr
  have h1 : D^2 * v / (α*β) ≤ 144*Y^2*v := by
    rw [div_le_iff₀ (by positivity)]
    calc D^2*v ≤ 16*Y^2*v^2*v := by gcongr
      _ = 144*Y^2*v*(v^2/9) := by ring
      _ ≤ _ := by gcongr
  have h2 : v^2/9*v/4 ≤ α*β*v/4 := by gcongr
  have h3 : (72*(1+Y))^2 ≤ v^2 := by gcongr
  have h4 : v*(72*(1+Y))^2 ≤ v*v^2 := by gcongr
  nlinarith [mul_nonneg hY (by linarith : 0 ≤ v)]

/-- Growth around z controls a bin that meets the interval of length one after z. -/
theorem Grow.bin {Y : ℝ} (hg : Grow δ W m z Y) (hδ : 0 < δ) (hY : 0 ≤ Y) {u : ℕ}
    (hu : u*δ ≤ 1) (h1 : i ≤ z+u) (h2 : z ≤ j) (hj : j ≤ m) (hi : i ≤ x)
    (hx : x ≤ j) : |W x - W z| ≤ Y * (2 + wid δ i j) := by
  refine (hg x (hx.trans hj)).trans (mul_le_mul_of_nonneg_left ?_ hY)
  have c1 : (i:ℝ) ≤ z + u := by exact_mod_cast h1
  have c2 : (z:ℝ) ≤ j := by exact_mod_cast h2
  have c3 : (i:ℝ) ≤ x := by exact_mod_cast hi
  have c4 : (x:ℝ) ≤ j := by exact_mod_cast hx
  have : |(x:ℝ) - z| ≤ (j:ℝ) - i + u :=
    abs_le.2 ⟨by linarith [(Nat.cast_nonneg u : (0:ℝ) ≤ u)], by linarith⟩
  have := mul_le_mul_of_nonneg_right this hδ.le
  unfold wid
  linarith

/-- (L1): bins near z are short. -/
theorem short_bin {Y : ℝ} (hg : Grow δ W m z Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 0 ≤ Y) {u : ℕ}
    (hu : u*δ ≤ 1) (hp : p ∈ π) (hq : q ∈ π) (hqm : q ≤ m)
    (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + 1) (h1 : p ≤ x) (h2 : x < q) (hz : z ≤ x)
    (hx : x ≤ z+u) : wid δ (lo π x) (hi π x) ≤ 72 * (1+Y) := by
  have a1 := lo_le π x
  have a2 := lt_hi hq h2
  have a3 := (hi_le hq h2)
  have h3 := local_excess hp hq (lo_mem hp h1) (hi_mem hq h2) (le_lo hp h1) (by omega) a3 hex
  rw [tot_at hp hq h1 h2] at h3
  exact long_bin hδ hδ1 (by omega) hY (fun y hy hy' =>
    hg.bin hδ hY hu (by omega) (by omega) (by omega) hy hy') h3

/-- (L2): compare with a single bin. -/
theorem energy_bound (hδ : 0 < δ) (hpq : p < q) {B r w : ℝ}
    (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + 1) (hB : |W q - W p| ≤ B) (hr : 0 < r)
    (h1 : r ≤ wid δ p q) (h2 : wid δ p q ≤ w) :
    tot (cst δ W) π p q ≤ B^2/r + w^3/12 + 1 := by
  have h3 := best_le_step (cst δ W) hpq
  rw [stepOf_cst hδ hpq] at h3
  have h4 : (W q - W p)^2 ≤ B^2 := by rw [← sq_abs]; gcongr
  have h5 : (W q - W p)^2 / wid δ p q ≤ B^2/r := by gcongr
  have h6 : wid δ p q ^ 3 ≤ w^3 := by have := hr.trans_le h1; gcongr
  linarith

/-- The slope over a short interval at z. The bound does not depend on the partition, the chain or
the mesh. -/
theorem cell_slope {Y : ℝ} (hg : Grow δ W m z Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 0 ≤ Y) {H : ℕ}
    (hH : 0 < H) (hr : H*δ ≤ 1) (hp : p ∈ π) (hq : q ∈ π) (hqm : q ≤ m) (h1 : p ≤ z)
    (h2 : z+H ≤ q) (hex : tot (cst δ W) π p q ≤ best (cst δ W) p q + 1) :
    (∑ x ∈ Finset.Ico z (z+H), δ * |Slp δ W π x|)^2 ≤ 4000000 * (1+Y)^4 := by
  set P := lo π z
  set Q := hi π (z+H-1)
  have hzH : z+H-1 < q := by omega
  have hP := lo_mem hp h1
  have hQ := hi_mem hq hzH
  have a1 := lo_le π z
  have a2 := lt_hi hq hzH
  have a3 := hi_le hq hzH
  have a4 := le_lo hp h1
  have hHq : (0:ℝ) < H * δ := by positivity
  have s1 := short_bin hg hδ hδ1 hY hr hp hq hqm hex h1 (by omega) le_rfl (by omega)
  have s2 := short_bin hg hδ hδ1 hY hr hp hq hqm hex (x := z+H-1) (by omega) hzH (by omega)
    (by omega)
  have b1 := lt_hi hq (show z < q by omega)
  have b2 := lo_le π (z+H-1)
  have w1 : wid δ P z ≤ 72*(1+Y) := (wid_le hδ le_rfl b1.le).trans s1
  have w2 : wid δ z Q ≤ 72*(1+Y) + 1 := by
    have h3 : wid δ (z+H-1) Q ≤ 72*(1+Y) := (wid_le hδ b2 le_rfl).trans s2
    have h4 : wid δ z (z+H-1) ≤ 1 := by
      refine le_trans ?_ hr
      unfold wid
      gcongr
      have : ((z+H-1 : ℕ):ℝ) ≤ (z:ℝ)+H := by exact_mod_cast Nat.sub_le _ _
      linarith
    linarith [wid_add δ z (z+H-1) Q]
  have w3 : wid δ P Q ≤ 146*(1+Y) := by linarith [wid_add δ P z Q]
  have w4 : H*δ ≤ wid δ P Q := by
    have : H*δ = wid δ z (z+H) := by unfold wid; push_cast; ring
    rw [this]; exact wid_le hδ a1 (by omega)
  have hB : |W Q - W P| ≤ 148*(1+Y)^2 := by
    have h3 := hg Q (a3.trans hqm)
    have h4 := hg P (by omega)
    have c1 : |(Q:ℝ) - z| * δ = wid δ z Q := by
      rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 (by omega)))]; rfl
    have c2 : |(P:ℝ) - z| * δ = wid δ P z := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 a1))]; rfl
    rw [c1] at h3
    rw [c2] at h4
    have h5 : |W Q - W P| ≤ |W Q - W z| + |W P - W z| := by
      rw [show W Q - W P = (W Q - W z) - (W P - W z) by ring]; exact abs_sub _ _
    have h6 : Y*(1 + wid δ z Q) ≤ Y*(1+(72*(1+Y)+1)) := by gcongr
    have h7 : Y*(1 + wid δ P z) ≤ Y*(1+72*(1+Y)) := by gcongr
    nlinarith
  have he := energy_bound hδ (by omega) (local_excess hp hq hP hQ a4 (by omega) a3 hex) hB hHq
    w4 w3
  have h3 := slope_sum_sq hδ (Slp δ W π) (show z ≤ z+H by omega)
  have h4 : ∑ x ∈ Finset.Ico z (z+H), δ * Slp δ W π x ^ 2 ≤ tot (cst δ W) π P Q := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico a1 (by omega)) fun _ _ _ => by positivity) (energy_le hδ π P Q)
  have h5 : wid δ z (z+H) = H*δ := by unfold wid; push_cast; ring
  rw [h5] at h3
  have h6 : (1:ℝ) ≤ 1+Y := by linarith
  have h7 : (1+Y)^3 ≤ (1+Y)^4 := pow_le_pow_right₀ h6 (by norm_num)
  have h8 : 1 ≤ (1+Y)^4 := one_le_pow₀ h6
  calc _ ≤ H*δ * tot (cst δ W) π P Q := h3.trans (by gcongr)
    _ ≤ H*δ * ((148*(1+Y)^2)^2/(H*δ) + (146*(1+Y))^3/12 + 1) := by gcongr
    _ = (148*(1+Y)^2)^2 + H*δ*((146*(1+Y))^3/12 + 1) := by field_simp; ring
    _ ≤ (148*(1+Y)^2)^2 + 1*((146*(1+Y))^3/12 + 1) := by gcongr
    _ = 21904*(1+Y)^4 + 3112136/12*(1+Y)^3 + 1 := by ring
    _ ≤ _ := by linarith

end OracleCount.SharpCount.Mesh

import CountCurve.UnitGrid

/-! # The packed end of the curve

When every bin is paid P and P grows, the limiting least cost plus P tends to the mean cost of a
bin of length one. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local HistogramAIC

variable {q θ : ℝ}

theorem shift_shift (i k : ℕ) (W : Path) : shift i (shift k W) = shift (k+i) W := by
  ext x
  have h : (0:ℝ) ≤ max x 0 + i := by positivity
  have h' : (0:ℝ) ≤ (i:ℝ) := by positivity
  simp only [shift, ContinuousMap.coe_mk, max_eq_left h, max_eq_left h']
  push_cast
  rw [show max x 0 + (i:ℝ) + k = max x 0 + (k+i) by ring, add_comm (i:ℝ) k]
  ring

/-- The squared oscillations on [a,a+k]. -/
def osc2 (k : ℕ) (W : Path) : ℝ := account W k - account W 0

theorem osc2_shift (n0 a k : ℕ) (W : Path) :
    account W ((n0+a+k:ℕ):ℝ) - account W ((n0+a:ℕ):ℝ) =
      account (shift n0 W) ((a+k:ℕ):ℝ) - account (shift n0 W) (a:ℝ) := by
  have h : ∀ j, prefixSq W (n0+j) = prefixSq W n0 + prefixSq (shift n0 W) j := fun j => by
    unfold prefixSq
    rw [Finset.sum_range_add]
    simp only [stepOsc, shift_shift]
  simp only [account, Nat.floor_natCast]
  rw [add_assoc n0 a k, h, h, add_assoc n0 (a+k) 1, h, add_assoc n0 a 1, h]
  ring

/-- Unit costs at phase α. -/
def gridCost (θ q : ℝ) (m : ℕ) (α : ℝ) (W : Path) : ℝ :=
  ∑ i ∈ Finset.range m, cost W θ 0 q ((i:ℝ)+α, (i:ℝ)+α+1)

/-- A lower bound for the cost of m bins that follow a unit grid, at any phase. -/
def floorCost (θ q δ : ℝ) (m M : ℕ) (W : Path) : ℝ :=
  m*unit θ q - ∑ l ∈ Finset.range (M+1), |gridCost θ q m (l/M) W - m*unit θ q| -
    ∑ i ∈ Finset.range m, shake θ δ (shift i W)

theorem floor_le {δ γ : ℝ} {m M : ℕ} (hq : |q| ≤ 1/2) (hM : 0 < M) (hγ : 0 ≤ γ) (hδ1 : δ ≤ 1)
    (hδ : 2*γ + 1/M ≤ δ) (W : Path) {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) {x y : ℝ} {v : List Bin}
    (hv : Tiles x y v) (hl : v.length = m) (n0 : ℕ) (ht : Packed.tracks (n0+α) (2*γ) v) :
    floorCost θ q δ m M (shift n0 W) ≤ total (cost W θ 0 q) v := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  let l := ⌊α*M⌋₊
  have hl1 : (l:ℝ) ≤ α*M := Nat.floor_le (mul_nonneg hα.1 hM'.le)
  have hl2 : α*M < l+1 := Nat.lt_floor_add_one _
  have hlM : l ≤ M := by
    have : (l:ℝ) ≤ M := hl1.trans (mul_le_of_le_one_left hM'.le hα.2)
    exact_mod_cast this
  set β : ℝ := (l:ℝ)/M
  have b1 : β ≤ α := (div_le_iff₀ hM').mpr hl1
  have b2 : α ≤ β + 1/M := by rw [← add_div, le_div_iff₀ hM']; exact hl2.le
  have b0 : 0 ≤ β := by positivity
  have hβ : β ∈ Icc (0:ℝ) 1 := ⟨b0, b1.trans hα.2⟩
  have ht' : Packed.tracks (n0+β) δ v := fun i e he => by
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := ht i e he
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key := grid_lower (F := cost W θ 0 q) (ω := fun i => shake θ δ (shift (n0+i) W)) hv ht'
    fun i _ e he h1 h2 => by
      have e1 : ((n0+i:ℕ):ℝ) = (n0:ℝ)+i := by push_cast; ring
      let e' : Bin := (e.1-(n0+i:ℕ), e.2-(n0+i:ℕ))
      have c1 : cost W θ 0 q e = cost (shift (n0+i) W) θ 0 q e' := by
        rw [← translate_cost (n0+i) W θ 0 q (by
          simp only [e1]; linarith [h1.1]) (by linarith)]
        simp [translate]
      have c2 : cost W θ 0 q (n0+β+i, n0+β+i+1) = cost (shift (n0+i) W) θ 0 q (β,β+1) := by
        rw [← translate_cost (n0+i) W θ 0 q b0 (by linarith)]
        congr 1
        simp only [translate, e1, Prod.mk.injEq]
        constructor <;> ring
      rw [c1, c2]
      refine near_cost hβ hδ0 hδ1 hq _ e' (by simp only [e']; linarith) ?_ ?_
      · simp only [e', e1]; constructor <;> linarith [h1.1, h1.2]
      · simp only [e', e1]; constructor <;> linarith [h2.1, h2.2]
  refine le_trans ?_ key
  rw [hl, Finset.sum_sub_distrib]
  have g1 : gridCost θ q m β (shift n0 W) =
      ∑ i ∈ Finset.range m, cost W θ 0 q (n0+β+i, n0+β+i+1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← translate_cost n0 W θ 0 q (by positivity) (by linarith)]
    congr 1
    simp only [translate, Prod.mk.injEq]
    constructor <;> ring
  rw [← g1]
  unfold floorCost
  have h1 : |gridCost θ q m β (shift n0 W) - m*unit θ q| ≤
      ∑ l ∈ Finset.range (M+1), |gridCost θ q m (l/M) (shift n0 W) - m*unit θ q| :=
    Finset.single_le_sum (f := fun l : ℕ => |gridCost θ q m (l/M) (shift n0 W) - m*unit θ q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hlM))
  simp only [shift_shift]
  linarith [(abs_le.mp h1).1]

theorem floor_int {δ : ℝ} (hq : |q| ≤ 1/2) (hi : Integrable (shake θ δ) wiener) (m M : ℕ) :
    Integrable (floorCost θ q δ m M) wiener := by
  obtain ⟨K, -, hK⟩ := grid_mean θ hq
  refine ((integrable_const _).sub (integrable_finsetSum _ fun l _ => ?_)).sub
    (integrable_finsetSum _ fun i _ => (stationary_shift i).integrable_comp_of_integrable hi)
  exact (hK m (l/M) (by positivity)).1

/-- A lower bound for the mean of floorCost, linear in m up to the root of m. -/
theorem floor_mean (θ : ℝ) (hq : |q| ≤ 1/2) : ∃ K, 0 < K ∧ ∀ (δ ε : ℝ) (m M : ℕ),
    Integrable (shake θ δ) wiener → ∫ W, shake θ δ W ∂wiener ≤ ε →
    m*unit θ q - (M+1)*√(K*m) - m*ε ≤ ∫ W, floorCost θ q δ m M W ∂wiener := by
  obtain ⟨K, hK0, hK⟩ := grid_mean θ hq
  refine ⟨K, hK0, fun δ ε m M hi he => ?_⟩
  have i1 : ∀ l ∈ Finset.range (M+1),
      Integrable (fun W => |gridCost θ q m (l/M) W - m*unit θ q|) wiener :=
    fun l _ => (hK m (l/M) (by positivity)).1
  have i2 : ∀ i ∈ Finset.range m, Integrable (fun W => shake θ δ (shift i W)) wiener :=
    fun i _ => (stationary_shift i).integrable_comp_of_integrable hi
  have j1 := integrable_finsetSum _ i1
  have j2 := integrable_finsetSum _ i2
  have e : ∫ W, floorCost θ q δ m M W ∂wiener = m*unit θ q -
      ∑ l ∈ Finset.range (M+1), (∫ W, |gridCost θ q m (l/M) W - m*unit θ q| ∂wiener) -
      ∑ i ∈ Finset.range m, ∫ W, shake θ δ (shift i W) ∂wiener := by
    unfold floorCost
    have j3 : Integrable (fun W => (m:ℝ)*unit θ q -
      ∑ l ∈ Finset.range (M+1), |gridCost θ q m (l/M) W - m*unit θ q|) wiener :=
        (integrable_const _).sub j1
    rw [integral_sub j3 j2, integral_sub (integrable_const _) j1, integral_finsetSum _ i1,
      integral_finsetSum _ i2]
    simp
  rw [e]
  have h1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.range (M+1)) =>
    (hK m ((l:ℝ)/M) (by positivity)).2
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) => (integral_shift i hi).le.trans he
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  push_cast at h1
  unfold gridCost
  linarith

/-- The cost of a block of length m + 2 when every bin is paid P. -/
def blockFloor (θ q δ γ P : ℝ) (m M : ℕ) (W : Path) : ℝ :=
  min (floorCost θ q δ m M W - 600*(osc2 (m+2) W - (account W m - account W 2)))
    (P*γ/4 - 600*osc2 (m+2) W)

theorem osc2_int (k : ℕ) : Integrable (osc2 k) wiener := by
  have h0 : Integrable (fun W => account W 0) wiener := by simpa using account_int 0
  exact (account_int k).sub h0

theorem osc2_nonneg (k : ℕ) (W : Path) : 0 ≤ osc2 k W :=
  sub_nonneg.mpr (account_mono W (Nat.cast_nonneg k))

theorem packed_block {δ γ P : ℝ} {m M : ℕ} (hq : |q| ≤ 1/2) (hM : 0 < M) (hm : 2 ≤ m)
    (hγ : 0 < γ) (hγ1 : γ < 1/2) (hδ1 : δ ≤ 1) (hδ : 2*γ + 1/M ≤ δ) (hP : 0 ≤ P)
    (hi : Integrable (shake θ δ) wiener) :
    (∫ W, blockFloor θ q δ γ P m M W ∂wiener)/(m+2) ≤ H θ (-P) q + P := by
  have ib : Integrable (blockFloor θ q δ γ P m M) wiener := by
    have a1 := account_int m
    have a2 : Integrable (fun W => account W 2) wiener := by simpa using account_int 2
    have a3 := osc2_int (m+2)
    refine Integrable.inf ((floor_int hq hi m M).sub ((a3.sub (a1.sub a2)).const_mul 600))
      ((integrable_const _).sub (a3.const_mul 600))
  have key : ∀ N : ℕ, N*(∫ W, blockFloor θ q δ γ P m M W ∂wiener) ≤
      mean θ (-P) q (N*(m+2)) + P*(N*((m:ℝ)+2)) := by
    intro N
    have i2 : ∀ j ∈ Finset.range N,
        Integrable (fun W => blockFloor θ q δ γ P m M (shift (j*(m+2)) W)) wiener :=
      fun j _ => (stationary_shift _).integrable_comp_of_integrable ib
    have h := integral_mono (integrable_finsetSum _ i2)
      ((value_int_signed θ (-P) hq (N*(m+2))).add (integrable_const (P*(N*((m:ℝ)+2))))) fun W => by
        obtain ⟨l, hl, he⟩ := attained θ (-P) q (N*(m+2)) W
        simp only [Pi.add_apply, he]
        have hl' : Tiles 0 (N*((m:ℝ)+2)) l := by simpa using hl
        have := path_lower (θ := θ) (W := W) (P := P) (γ := γ) hm hq hγ1 hγ hP
          (Φ := fun j => floorCost θ q δ m M (shift (j*(m+2)) W)) hl' fun i _ α hα x y v hv _ hlen ht =>
            floor_le hq hM hγ.le hδ1 hδ W hα hv hlen (i*(m+2)) (by push_cast; exact ht)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) this
        have o1 := osc2_shift (j*(m+2)) 0 (m+2) W
        have o2 := osc2_shift (j*(m+2)) 2 (m-2) W
        have o3 : 2+(m-2) = m := by omega
        rw [add_assoc, o3] at o2
        push_cast at o1 o2
        rw [add_zero, zero_add] at o1
        have e1 : (((j+1:ℕ):ℝ))*((m:ℝ)+2) = (j:ℝ)*((m:ℝ)+2) + ((m:ℝ)+2) := by push_cast; ring
        beta_reduce
        rw [e1, o1, o2]
        simp only [blockFloor, osc2]
        push_cast; rfl
    simp only [Pi.add_apply] at h
    rw [integral_finsetSum _ i2, integral_add (value_int_signed θ (-P) hq _) (integrable_const _)]
      at h
    simp only [integral_shift _ ib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul] at h
    exact h
  have hm2 : (0:ℝ) < (m:ℝ)+2 := by positivity
  have ht : Tendsto (fun N : ℕ => N*(m+2)) atTop atTop :=
    tendsto_id.atTop_mul_const' (by omega)
  refine ge_of_tendsto (((mean_limit_signed θ (-P) hq).comp ht).add_const P) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have := key N
  simp only [Function.comp]
  push_cast
  rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ hm2 (by positivity)]
  calc _ = N*(∫ W, blockFloor θ q δ γ P m M W ∂wiener)*(m+2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this hm2.le

/-- **The packed end.** -/
theorem packed_low (θ : ℝ) (hq : |q| ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀, 0 ≤ P₀ ∧ ∀ P, P₀ ≤ P → unit θ q - ε ≤ H θ (-P) q + P := by
  obtain ⟨δ, hδ, hδ1, hi, he⟩ := shake_mean θ (show 0 < ε/8 by positivity)
  obtain ⟨K, hK, hf⟩ := floor_mean θ hq
  obtain ⟨M, hM⟩ := exists_nat_gt (2/δ)
  have hM' : (0:ℝ) < M := lt_trans (by positivity) hM
  have hM1 : 1/(M:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ hM']
    rw [div_lt_iff₀ hδ] at hM; linarith
  let γ := δ/8
  -- the ends of a block cost a constant
  let c := 600*(8*V) + 2*|unit θ q|
  have hV := V_nonneg
  have hc : 0 ≤ c := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (max 2 (max (8*c/ε) (K*(8*(M+1)/ε)^2)))
  have m1 : (2:ℝ) ≤ m := (le_max_left _ _).trans hm
  have m2 : 8*c/ε ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have m3 : K*(8*(M+1)/ε)^2 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hm2 : 2 ≤ m := by exact_mod_cast m1
  have hm0 : (0:ℝ) < m := by linarith
  have r1 : c ≤ ε/8*m := by rw [div_le_iff₀ hε] at m2; linarith
  have r2 : ((M:ℝ)+1)*√(K*m) ≤ ε/8*m := by
    rw [← abs_of_nonneg (show 0 ≤ ((M:ℝ)+1)*√(K*m) by positivity)]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : K*(8*((M:ℝ)+1)/ε)^2*m ≤ m*m := mul_le_mul_of_nonneg_right m3 hm0.le
    have e : K*(8*((M:ℝ)+1)/ε)^2*m = (((M:ℝ)+1)^2*(K*m))*(64/ε^2) := by field_simp; norm_num
    rw [e] at this
    have p : (0:ℝ) < 64/ε^2 := by positivity
    rw [← le_div_iff₀ p] at this
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  let L := fun W => floorCost θ q δ m M W - 600*(osc2 (m+2) W - (account W m - account W 2))
  have ia : Integrable (fun W => account W 2) wiener := by simpa using account_int 2
  have ga : Integrable (fun W => account W m - account W 2) wiener := (account_int m).sub ia
  have gb : Integrable (fun W => osc2 (m+2) W - (account W m - account W 2)) wiener :=
    (osc2_int _).sub ga
  have iL : Integrable L wiener := (floor_int hq hi m M).sub (gb.const_mul 600)
  have mean_acc : ∫ W, osc2 (m+2) W - (account W m - account W 2) ∂wiener = 8*V := by
    rw [integral_sub (osc2_int _) ga, integral_sub (account_int m) ia]
    have h2 := account_mean 2
    have h0 := account_mean 0
    have i0 := account_int 0
    push_cast at h2 h0 i0
    unfold osc2
    rw [integral_sub (account_int (m+2)) i0, account_mean, account_mean, h2, h0]
    push_cast; ring
  have mL : (m:ℝ)*unit θ q - 3*(ε/8*m) + 2*|unit θ q| ≤ ∫ W, L W ∂wiener := by
    simp only [L]
    rw [integral_sub (floor_int hq hi m M) (gb.const_mul 600), integral_const_mul, mean_acc]
    have := hf δ (ε/8) m M hi he
    simp only [c] at r1
    linarith
  -- the second member of the minimum does not matter for large P
  have hlim : Tendsto (fun P : ℝ => ∫ W, blockFloor θ q δ γ P m M W ∂wiener) atTop
      (𝓝 (∫ W, L W ∂wiener)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun W => |L W| + 600*osc2 (m+2) W) ?_ ?_ (iL.abs.add ((osc2_int _).const_mul 600)) ?_
    · exact Eventually.of_forall fun P =>
        (iL.inf ((integrable_const _).sub ((osc2_int _).const_mul 600))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with P hP
      refine ae_of_all _ fun W => ?_
      have o := osc2_nonneg (m+2) W
      have p : 0 ≤ P*γ/4 := by positivity
      change |min (L W) (P*γ/4 - 600*osc2 (m+2) W)| ≤ _
      rw [abs_le]
      constructor
      · refine le_min ?_ ?_ <;> linarith [neg_abs_le (L W), abs_nonneg (L W)]
      · exact (min_le_left _ _).trans (by linarith [le_abs_self (L W)])
    · refine ae_of_all _ fun W => tendsto_const_nhds.congr' ?_
      have : Tendsto (fun P : ℝ => P*γ/4 - 600*osc2 (m+2) W) atTop atTop := by
        refine tendsto_atTop_add_const_right _ _ ?_
        exact (tendsto_id.atTop_mul_const (show 0 < γ by positivity)).atTop_div_const (by norm_num)
      filter_upwards [this.eventually_ge_atTop (L W)] with P hP
      exact (min_eq_left hP).symm
  have hev := hlim.eventually (lt_mem_nhds (show (∫ W, L W ∂wiener) - ε/8*m <
    ∫ W, L W ∂wiener by linarith [show 0 < ε/8*m by positivity]))
  obtain ⟨P₀, hP₀⟩ := (hev.and (eventually_ge_atTop 0)).exists
  refine ⟨P₀, hP₀.2, fun P hP => ?_⟩
  have h1 := packed_block (θ := θ) (P := P₀) (M := M) (γ := γ) hq (by exact_mod_cast hM') hm2
    (by positivity) (by simp only [γ]; linarith) hδ1 (by simp only [γ]; linarith) hP₀.2 hi
  have h2 := H_price_le θ (-P₀) (-P) hq
  rw [show -P₀ - -P = P-P₀ by ring, abs_of_nonneg (sub_nonneg.mpr hP)] at h2
  have h3 : unit θ q - ε ≤ (∫ W, blockFloor θ q δ γ P₀ m M W ∂wiener)/(m+2) := by
    rw [le_div_iff₀ (by positivity)]
    have := le_abs_self (unit θ q)
    have : 0 ≤ ε*m := by positivity
    linarith [hP₀.1]
  linarith

theorem packed_high (θ P : ℝ) (hq : |q| ≤ 1/2) : H θ (-P) q + P ≤ unit θ q := by
  have := H_le_mean θ (-P) hq one_pos
  rw [mean_unit θ (-P) hq] at this
  norm_num at this
  linarith

end OracleCount.CountCurve

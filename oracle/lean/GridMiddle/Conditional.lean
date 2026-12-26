module

public import GridMiddle.Active
public import GridMiddle.Scale
public import GridFine.VisitedFine
public import GridFine.FineReward
public import GridCounts.LowerCoarse

/-! Conditional lower bound for the linear oracle. The event in ActiveSupply
is the remaining probabilistic input, not a postulate. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- A measurable high-probability event on which strict least-count fits
supply enough active sites in bins with nonexceptional heights. -/
def ActiveSupply (n G : ℕ) (l κ ε : ℝ) : Prop :=
  let T := (n:ℝ)^(1/3:ℝ)
  let Q := window n G l
  let ok := fun v => ¬ BadHeight (strip n G Q) Q v
  ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
    ∀ X ∈ E, ∀ B, GridMinimizer X G B → Strict X B → gridMinCount G X = occupied X B →
      ∀ m g, GridSeq B G m g →
        κ*(Q*√(T*G/Q)) ≤ ((okActive X B G m g ok (√((n:ℝ)/G)*√(Q:ℝ))).card:ℝ)

/-- It suffices to supply sites for fits with few bins. -/
def SmallFitSupply (n G : ℕ) (l κ ε : ℝ) : Prop :=
  let T := (n:ℝ)^(1/3:ℝ)
  let Q := window n G l
  let ok := fun v => ¬ BadHeight (strip n G Q) Q v
  ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
    ∀ X ∈ E, ∀ B, GridMinimizer X G B → Strict X B → gridMinCount G X = occupied X B →
      ∀ m g, GridSeq B G m g → (m:ℝ) < κ*√(T*G/Q) →
        κ*(Q*√(T*G/Q)) ≤ ((okActive X B G m g ok (√((n:ℝ)/G)*√(Q:ℝ))).card:ℝ)

set_option maxHeartbeats 1600000 in
/-- Uniform constants for individual deterministic grids. The threshold may
depend on δ. No simultaneous probability bound over grids is assumed. -/
theorem grid_min_lower_of_small_fit {l κ δ : ℝ} (hl6 : 6 ≤ l) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      SmallFitSupply n G l κ (δ/2) →
      (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨A₁,hA₁,hcomp⟩ := common_comparator
  obtain ⟨c₂,hc₂,hmean⟩ := fine_reward_mean
  obtain ⟨A₃,hA₃,hvis⟩ := visited_grid_fine
  have hl0 : 0 < l := by linarith
  obtain ⟨A₂,hA₂,hcharged⟩ := fine_charged_bound_sq c₂ (224*l^6) hc₂ (by
    have : 1 ≤ l^6 := one_le_pow₀ (by linarith)
    linarith)
  obtain ⟨k₀,hk₀⟩ : ∃ k₀ : ℕ, 16*A₂*A₃*(3/4:ℝ)^k₀ ≤ δ*κ/8 := by
    have h1 : Tendsto (fun k : ℕ => 16*A₂*A₃*(3/4:ℝ)^k) atTop (nhds (16*A₂*A₃*0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually_le_const (show (0:ℝ) < δ*κ/8 by positivity)).exists
  let C₄ := 2*A₁ + 6*A₂ + 48*A₂*A₃
  have hC₄ : 0 < C₄ := by unfold C₄; positivity
  let lam := max 4 (16*C₄/(δ*κ))
  have hl3 : 4 ≤ lam := le_max_left _ _
  have hlC : C₄ ≤ δ*κ/16*lam := by
    have : 16*C₄/(δ*κ) ≤ lam := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  clear_value lam
  let b₀ := 2*A₂+8+4*A₂*k₀
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  obtain ⟨N,hscale⟩ := middle_scale hl6 (by linarith : 1 ≤ lam)
  refine ⟨κ/(8*b₀*l),by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max (max 16 N) (16*b₀*l/κ))]
      with n hn' G hG hGn supply
  obtain ⟨E,_,hEp,hE⟩ := supply
  obtain ⟨hT,hTb⟩ := max_le_iff.mp hn'
  obtain ⟨hT,hTN⟩ := max_le_iff.mp hT
  obtain ⟨_,hn,_⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (n:ℝ)^3 ≤ (G:ℝ)^4 := by exact_mod_cast hG
  have w := hscale n G T hTN hn (by rw [hn] at hG'; convert hG' using 1; ring)
    hGn
  let Q := window n G l
  let h := strip n G Q
  change Scale n G Q T h l lam at w
  have hlamG := w.coarse
  have h4TG : 4*T ≤ G := (mul_le_mul_of_nonneg_right hl3 hT'.le).trans hlamG
  have hTG : T ≤ G := by linarith
  have hGpos : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hGpos
  have hQ : 0 < Q := w.pos
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hsq : G ≤ n^2 := hGn.1
  let ok (v : ℝ) : Prop := ¬ BadHeight h Q v
  let d : WalkData := ⟨n,G,Q,√((n:ℝ)/G)*√(Q:ℝ),h,ENNReal.ofReal c₂⟩
  have hd : FineGood d ok := ⟨hn1,hG0,hQ,ENNReal.one_le_ofReal.mpr hc₂.le,
    fun dir o y z U v hv h1 h2 => hmean n G Q dir o y z U _ h v hn1 hG0 hQ h1 h2 w.h0 w.hh
      (by linarith [w.width]) w.one w.high (by linarith [w.height]) le_rfl hv⟩
  let K := 6*⌈T⌉₊
  have hK1 : (K:ℝ) ≤ 12*T := by
    have := (Nat.ceil_lt_add_one hT'.le).le
    unfold K; push_cast; linarith
  have hKG : G ≤ Q*2^K := by
    have h1 : (T:ℝ) ≤ 2^⌈T⌉₊ := (Nat.le_ceil T).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    have h2 : (n:ℝ)^2 ≤ 2^K := by
      unfold K
      rw [hn,← pow_mul,mul_comm 6,pow_mul (2:ℝ) ⌈T⌉₊ 6]
      exact pow_le_pow_left₀ hT'.le h1 6
    have h3 : n^2 ≤ 2^K := by exact_mod_cast h2
    exact hsq.trans (h3.trans (Nat.le_mul_of_pos_left _ hQ))
  obtain ⟨D₀,_,hD0,hDi,hDm,hDa⟩ := hcomp n T hT hn
  obtain ⟨Z,hZi,hZ0,hZm,hZa⟩ := hcharged d ok hd rfl w.hle hsq K hKG w.sum
  have hv (k : ℕ) := hvis n T hT hn G h4TG (Q*2^k) (by positivity)
    (w.mass.trans (by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
  choose V hVi hV0 hVm hVa using hv
  set R := √(T*G/Q)
  have hR : 0 < R := by unfold R; positivity
  let Φ (X : Fin n → ℝ) := 2*Z X/Q + 2*D₀ X + 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X
  have i3 : Integrable (fun X => 2*Z X/(Q:ℝ)) (iidLaw linearLaw n) := (hZi.const_mul 2).div_const _
  have i4 : Integrable (fun X => 2*D₀ X) (iidLaw linearLaw n) := hDi.const_mul 2
  have i5 : Integrable (fun X => 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X) (iidLaw linearLaw n) :=
    (integrable_finsetSum _ fun k _ => hVi k).const_mul _
  have hΦi : Integrable Φ (iidLaw linearLaw n) := (i3.add i4).add i5
  have hΦ0 (X) : 0 ≤ Φ X := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico k₀ K) => hV0 k X
    have h3 := hD0 X
    have h4 := hZ0 X
    unfold Φ; positivity
  have hΦe : ∫ X, Φ X ∂iidLaw linearLaw n =
      2*(∫ X, Z X ∂iidLaw linearLaw n)/Q + 2*(∫ X, D₀ X ∂iidLaw linearLaw n) +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n := by
    refine (integral_add (i3.add i4) i5).trans ?_
    refine (congrArg (· + _) (integral_add i3 i4)).trans ?_
    rw [integral_div,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_finsetSum _ fun k _ => hVi k]
  have hΦm : ∫ X, Φ X ∂iidLaw linearLaw n ≤ δ/2*(κ*R/2) := by
    rw [hΦe]
    have hlog : 1+log n ≤ 3*T := by
      have : log n ≤ 3*(T-1) := by
        rw [hn,log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      linarith
    have a3 : 2*(∫ X, Z X ∂iidLaw linearLaw n)/(Q:ℝ) ≤ 6*A₂*T := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : ∫ X, Z X ∂iidLaw linearLaw n ≤ A₂*Q*(1+log n) := hZm
      have h3 : A₂*Q*(1+log n) ≤ A₂*Q*(3*T) := by gcongr
      linarith
    have a4 : 2*(∫ X, D₀ X ∂iidLaw linearLaw n) ≤ 2*A₁*T := by linarith
    have a5 : ∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n ≤ A₃*(R*(4*(3/4:ℝ)^k₀)+12*T) :=
        by
      calc _ ≤ ∑ k ∈ Finset.Ico k₀ K, A₃*(R*(1/√((2:ℝ)^k))+1) := by
            refine Finset.sum_le_sum fun k _ => (hVm k).trans (le_of_eq ?_)
            push_cast
            rw [← div_div,sqrt_div (by positivity),mul_one_div]
        _ = A₃*(R*∑ k ∈ Finset.Ico k₀ K, 1/√((2:ℝ)^k)+(K-k₀:ℕ)) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
          simp
        _ ≤ _ := by
          have h2 := root_tail k₀ K
          have h3 : ((K-k₀:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.sub_le _ _
          have h4 : ((K-k₀:ℕ):ℝ) ≤ 12*T := h3.trans hK1
          gcongr
    have a6 : 4*A₂*∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n ≤ δ*κ/8*R + 48*A₂*A₃*T :=
        by
      calc _ ≤ 4*A₂*(A₃*(R*(4*(3/4:ℝ)^k₀)+12*T)) := by gcongr
        _ = 16*A₂*A₃*(3/4:ℝ)^k₀*R + 48*A₂*A₃*T := by ring
        _ ≤ _ := by gcongr
    have hl0 : 0 < lam := by linarith
    have h7 : C₄*(R/lam) ≤ δ*κ/16*R := by
      calc C₄*(R/lam) ≤ (δ*κ/16*lam)*(R/lam) := by gcongr
        _ = _ := by field_simp
    have h8 : T ≤ R/lam := by rw [le_div_iff₀ hl0]; linarith [w.time]
    have h11 : C₄*T ≤ C₄*(R/lam) := by gcongr
    have h12 : C₄*T = 2*A₁*T + 6*A₂*T + 48*A₂*A₃*T := by unfold C₄; ring
    linarith only [a3,a4,a6,h7,h11,h12,show 0 < δ*κ*R by positivity]
  refine lower_of_markov hEp hΦi hΦ0 (by positivity : 0 < κ*R/2) hΦm ?_
  filter_upwards [hDa,hZa,ae_all_iff.mpr hVa,linearLaw_pi_interior n]
    with X hD hZX hV hX hXE hΦX
  obtain ⟨B,hB,hcount,hstrict⟩ := gridMin_strict X hG0
  obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG0
  have hm := s.le_occupied hn1 hG0 hstrict
  have hm' : (m:ℝ) ≤ gridMinCount G X + 1 := by rw [hcount]; exact_mod_cast hm
  obtain ⟨C,hC,hCl⟩ := hD G h4TG
  have hloss : (n:ℝ)*totalLoss X B ≤ D₀ X := by
    have := hB.bound C hC
    rw [add_zero] at this
    exact (mul_le_mul_of_nonneg_left this hn0.le).trans hCl
  have hp' : κ*R ≤ Φ X + b₀*(m+1) := by
    by_cases hsmall : (m:ℝ) < κ*R
    · exact active_path (k₀ := k₀) (K := K) (T := T) hd rfl rfl rfl rfl hA₂ hX hB.valid s
        (hE X hXE B hB hstrict hcount m g s hsmall) hloss (fun dir => hZX B hB hstrict m g s dir)
        (fun k => hV k B hB m g s)
    · have hb : 1 ≤ b₀ := by
        unfold b₀
        linarith only [hA₂,show 0 ≤ 4*A₂*k₀ by positivity]
      exact (le_of_not_gt hsmall).trans ((le_add_of_nonneg_right zero_le_one).trans
        ((le_mul_of_one_le_left (by positivity) hb).trans (le_add_of_nonneg_left (hΦ0 X))))
  have h1 : κ*R/2 ≤ b₀*(gridMinCount G X + 2) := by
    have : b₀*((m:ℝ)+1) ≤ b₀*(gridMinCount G X + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hb₀.le
    linarith
  have h2 := w.order
  have hTJ := le_gridOrder hn1 hG0 hT' hn hTG
  have h3 : 16*b₀*l ≤ κ*gridOrder n G := by
    rw [div_le_iff₀ hκ] at hTb
    nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h4 : κ*gridOrder n G ≤ κ*(2*l*R) := by gcongr
  have h5 : κ*R/2*(4*l) ≤ b₀*(gridMinCount G X + 2)*(4*l) := by gcongr
  linarith

/-- The original supply condition implies the small-fit version. -/
theorem grid_min_lower_of_active {l κ δ : ℝ} (hl6 : 6 ≤ l) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      ActiveSupply n G l κ (δ/2) →
      (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨c,hc,h⟩ := grid_min_lower_of_small_fit hl6 hκ hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn G hg hg' hs
  obtain ⟨E,hm,hp,he⟩ := hs
  exact hn G hg hg' ⟨E,hm,hp,fun X hx B hb ht hcount m g s _ => he X hx B hb ht hcount m g s⟩

end OracleCount.GridMiddle

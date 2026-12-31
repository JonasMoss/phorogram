import OneFraction.Below
import NearZero.Power
import Mathlib.Tactic

/-! # The critical price decides the rate of a tree with one prescribed cut per bin

`above` and `below` are the two halves, `critical_rate` puts them together. `linear_example`, `zero_example` (least
squares with a zero of f) and `thin_example` (tiny least widths) are cases
that meet every hypothesis. The proof on paper is oracle/note/priced-trees.tex, Theorem 1. The price
at the critical value itself is not covered. -/
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree

variable {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {η m w : ℝ} {n : ℕ}

theorem finite_uses (hF : Away F η) (N : ℕ) : ∀ l r : ℝ, l < r →
    {t : CutTree | t.Uses (one F) l r ∧ (t.bins l r).card ≤ N}.Finite := by
  induction N with
  | zero =>
    refine fun l r _ => Set.finite_empty.subset ?_
    rintro t ⟨-, h⟩
    exact absurd (card_pos (t := t) (l := l) (r := r)) (by omega)
  | succ N ih =>
    intro l r hlr
    obtain ⟨h1, h2, -⟩ := hF.halves hlr
    refine ((Set.finite_singleton leaf).union (((ih l _ h1).prod (ih _ r h2)).image
      fun x : CutTree × CutTree => CutTree.node (F l r) x.1 x.2)).subset ?_
    rintro t ⟨hu, hc⟩
    have hb := hu.balanced hF.one
    cases t with
    | leaf => exact .inl rfl
    | node p t u =>
      right
      have hp : p = F l r := hu.1
      subst hp
      have hd := Finset.card_union_of_disjoint (bins_disjoint hF.pos hb hlr)
      change ((CutTree.node (F l r) t u).bins l r).card = _ at hd
      have c1 := card_pos (t := t) (l := l) (r := l+F l r*(r-l))
      have c2 := card_pos (t := u) (l := l+F l r*(r-l)) (r := r)
      exact ⟨(t, u), ⟨⟨hu.2.1, by simp only [cut]; omega⟩, ⟨hu.2.2, by simp only [cut]; omega⟩⟩, rfl⟩

/-- A best tree exists. -/
theorem exists_fit (s : Score) (price : ℝ) (hF : Away F η) (h0 : 0 < w) (h1 : w ≤ 1) :
    ∃ fit : (Fin n → ℝ) → Bins, Fits s price w (fun _ => one F) fit := by
  have hfin : (treeMenu (one F) w).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_ge (1/w)
    refine ((finite_uses hF N 0 1 one_pos).image fun t => t.bins 0 1).subset ?_
    rintro _ ⟨t, h1, h2, rfl⟩
    have h3 := wide_card (bins_free hF.pos (h1.balanced hF.one)) subset_rfl h2
    rw [← le_div_iff₀ h0] at h3
    exact ⟨t, ⟨h1, by exact_mod_cast h3.trans hN⟩, rfl⟩
  have hne : (treeMenu (one F) w).Nonempty :=
    ⟨_, leaf, trivial, fun e he => by rw [Finset.mem_singleton.1 he]; simpa using h1, rfl⟩
  choose fit h1 h2 using fun X : Fin n → ℝ => Set.exists_max_image _ (fun P => s.value X P - price*P.card) hfin hne
  exact ⟨fit, .best fun X => ⟨h1 X, fun P hP => (h2 X P hP).trans (by linarith)⟩⟩

/-- **The critical price decides the rate.** The density is in H¹[0,1] and largest at x₀. For likelihood it is
at least m > 0. For least squares it may have zeros. Every bin [l,r) has one prescribed cut, at the share F l r of
its width, and the shares stay between η and 1-η. The least width satisfies n w_n / log n → ∞ and
n^(1/3) w_n → 0. A fit is a best tree, or a best pruning of a fully grown tree. Then the mean loss is
O(n^(-2/3)) if the price per bin is above `critical` (times the maximum of the density for least squares), and
not if it is below. By `below` the second half needs only n^(1/3) w_n → 0. -/
theorem critical_rate (s : Score) (hf : H1Density f) (hm0 : 0 < m) (hm : s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0:ℝ) 1) (hmax : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ f x₀)
    (hF : Away F η) {price : ℝ} (hp0 : 0 ≤ price) (hp : price ≠ critical*size s (f x₀)) {w : ℕ → ℝ}
    (hw1 : Tendsto (fun n : ℕ => n*w n/log n) atTop atTop)
    (hw2 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0)) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins, Fits s price (w n) (fun _ => one F) fit →
      ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂GeneralPilot.sampleLaw f n ≤
        ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ))) ↔
    critical*size s (f x₀) < price := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    have hlt := lt_of_le_of_ne (not_lt.1 h) hp
    have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, h1, h2, h3, h4, h5, h6⟩ := (hC.and ((below s hf hm0 hm hF hx₀ hp0 hlt hw2 (max C 0+1)).and
      ((hw1.eventually_gt_atTop 0).and ((hw2.eventually_le_const one_pos).and
      ((hT.eventually_ge_atTop 1).and (eventually_ge_atTop 2)))))).exists
    have hn : (2:ℝ) ≤ n := by exact_mod_cast h6
    have hn' : (0:ℝ) < n := by linarith
    have w0 : 0 < w n := by
      rw [lt_div_iff₀ (log_pos (by linarith)), zero_mul] at h3
      exact pos_of_mul_pos_right h3 hn'.le
    obtain ⟨fit, hfit⟩ := exists_fit (n := n) s price hF w0 (by nlinarith)
    have h7 := (h2 fit hfit).trans (h1 fit hfit)
    have q : 0 < (n:ℝ)^(-(2/3):ℝ) := by positivity
    have h8 : C*(n:ℝ)^(-(2/3):ℝ) < (max C 0+1)*(n:ℝ)^(-(2/3):ℝ) :=
      mul_lt_mul_of_pos_right (by linarith [le_max_left C 0]) q
    exact absurd h7 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h8))
  · intro h
    obtain ⟨C, hC⟩ := above s hf hm0 ⟨hmax, hm⟩ hF h
    exact ⟨C, hC w hw1 hw2⟩

theorem root_width : Tendsto (fun n : ℕ => n*(n:ℝ)^(-(1/2):ℝ)/log n) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/2):ℝ)) atTop (𝓝 0) := by
  constructor
  · have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun x : ℝ => log x/x^(1/2:ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h, by
        filter_upwards [eventually_gt_atTop 1] with x hx
        exact div_pos (log_pos hx) (rpow_pos_of_pos (by linarith) _)⟩
    refine (h1.inv_tendsto_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have e : (n:ℝ)*(n:ℝ)^(-(1/2):ℝ) = (n:ℝ)^(1/2:ℝ) := by
      rw [mul_comm, ← rpow_add_one hn'.ne']; norm_num
    simp only [Function.comp_apply, Pi.inv_apply, inv_div]
    rw [e]
  · refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [← rpow_add hn']; norm_num

/-- **The example.** For f = 1/2 + x, cuts at 2/5 of the width of a bin, least width n^(-1/2) and
likelihood, the price 9/2 per bin gives the usual rate and the price 17/4 does not. For least squares the prices
are 27/4 and 51/8. -/
theorem linear_example :
    let rate := fun (s : Score) (price : ℝ) => ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins,
      Fits s price ((n:ℝ)^(-(1/2):ℝ)) (fun _ => one fun _ _ => 2/5) fit →
      ∫⁻ X, ENNReal.ofReal (histLoss density X (fit X)) ∂GeneralPilot.sampleLaw density n ≤
        ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ))
    rate .likelihood (9/2) ∧ ¬rate .likelihood (17/4) ∧ rate .squares (27/4) ∧ ¬rate .squares (51/8) := by
  have hF : Away (fun _ _ => (2/5:ℝ)) (2/5) := ⟨by norm_num, fun _ _ => le_rfl, fun _ _ => by norm_num⟩
  have h := fun s price h0 h1 => critical_rate s density_h1 (m := 1/2) (by norm_num)
    (fun _ x hx => by unfold density; linarith [hx.1]) (x₀ := 1) (by simp) (fun x hx => by unfold density; linarith [hx.2])
    hF (price := price) h0 h1 root_width.1 root_width.2
  have e : density 1 = 3/2 := by unfold density; norm_num
  rw [e] at h
  obtain ⟨c1, c2⟩ := critical_bounds
  refine ⟨(h .likelihood _ (by norm_num) ?_).2 ?_, fun k => ?_, (h .squares _ (by norm_num) ?_).2 ?_, fun k => ?_⟩
  · simp only [size]; intro q; linarith
  · simp only [size]; linarith
  · have := (h .likelihood _ (by norm_num) (by simp only [size]; intro q; linarith)).1 k
    simp only [size] at this; linarith
  · simp only [size]; intro q; linarith
  · simp only [size]; linarith
  · have := (h .squares _ (by norm_num) (by simp only [size]; intro q; linarith)).1 k
    simp only [size] at this; linarith

/-- **A density with a zero.** For f = 2x, cuts at 2/5 of the width of a bin and least width n^(-1/2), least
squares has the usual rate at the price 9 per bin and not at the price 8. -/
theorem zero_example :
    let rate := fun (price : ℝ) => ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins,
      Fits .squares price ((n:ℝ)^(-(1/2):ℝ)) (fun _ => one fun _ _ => 2/5) fit →
      ∫⁻ X, ENNReal.ofReal (histLoss (NearZero.powDens 1) X (fit X)) ∂GeneralPilot.sampleLaw (NearZero.powDens 1) n ≤
        ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ))
    rate 9 ∧ ¬rate 8 := by
  have hF : Away (fun _ _ => (2/5:ℝ)) (2/5) := ⟨by norm_num, fun _ _ => le_rfl, fun _ _ => by norm_num⟩
  have h := fun price h0 h1 => critical_rate .squares (NearZero.powDens_h1 1) one_pos (fun h => nomatch h) (x₀ := 1) (by simp)
    (fun x hx => NearZero.powDens_mono hx.1 hx.2) hF (price := price) h0 h1 root_width.1 root_width.2
  have e : NearZero.powDens 1 1 = 2 := by norm_num [NearZero.powDens]
  simp only [e, size] at h
  obtain ⟨c1, c2⟩ := critical_bounds
  exact ⟨(h 9 (by norm_num) (by intro q; linarith)).2 (by linarith),
    fun k => by have := (h 8 (by norm_num) (by intro q; linarith)).1 k; linarith⟩

/-- **Very small least widths.** For f = 1/2 + x, likelihood and the price 17/4, the rate is lost also with
the least width n^(-2), where many bins are empty. Best trees exist by `exists_fit`. -/
theorem thin_example (C : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins,
    Fits .likelihood (17/4) ((n:ℝ)^(-2:ℝ)) (fun _ => one fun _ _ => 2/5) fit →
      ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) ≤
        ∫⁻ X, ENNReal.ofReal (histLoss density X (fit X)) ∂GeneralPilot.sampleLaw density n := by
  have hF : Away (fun _ _ => (2/5:ℝ)) (2/5) := ⟨by norm_num, fun _ _ => le_rfl, fun _ _ => by norm_num⟩
  refine below .likelihood density_h1 (m := 1/2) (by norm_num) (fun _ x hx => by unfold density; linarith [hx.1])
    hF (x₀ := 1) (by simp) (by norm_num) (by simp only [size]; linarith [critical_bounds.1]) ?_ C
  refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 5/3 by norm_num)).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [← rpow_add hn']; norm_num
end OracleCount.OneFraction

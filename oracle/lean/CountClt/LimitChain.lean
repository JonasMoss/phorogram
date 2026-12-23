module

public import CountClt.LimitMesh
public import CountClt.LimitCount
public import SharpRisk.Window
import Mathlib.Tactic

/-! # From a nearly optimal partition to the mesh

Sections 4.1 and 4.6 of `oracle/notes/variance-limit-lean.md`. The tilted model cost of the window
is at most the model cost plus the tilt of the partition, up to a small error. The number of cells
does not depend on the density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {n k : ℕ} {X : Fin n → ℝ} {B : Bins} {L : ℝ} {u v : ℕ → ℝ}

/-! ### The extension by constants -/

theorem prim_ext {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : prim (ext f) x = prim f x := by
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le h0] at hz
  exact ext_eq ⟨hz.1, hz.2.trans h1⟩

theorem massErr_ext {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    massErr (ext f) X l r = massErr f X l r := by
  rw [massErr, massErr, prim_ext hl (hlr.trans hr), prim_ext (hl.trans hlr) hr]

theorem sqErr_ext {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    sqErr (ext f) X B l r = sqErr f X B l r := by
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hlr] at hz
  simp only [ext_eq (f := f) ⟨hl.trans hz.1, hz.2.trans hr⟩]

theorem binLoss_ext {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    binLossOf (ext f) X l r = binLossOf f X l r := by
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le hlr] at hz
  simp only [ext_eq (f := f) ⟨hl.trans hz.1, hz.2.trans hr⟩]

/-- The energy of the extension. -/
theorem Smooth.energy (h : Smooth f g) {p q G : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hG : ∀ x ∈ Icc p q, |g x| ≤ G) :
    (∫ x in p..q, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2) ≤ G^2*(q-p) := by
  have h1 : (∫ _ in p..q, G^2) = G^2*(q-p) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hpq (h.dens.1.sq p q)
    intervalIntegrable_const fun x hx => ?_
  have hx0 : 0 < x := hp.trans_lt hx.1
  have hx1 : x < 1 := hx.2.trans_le hq
  have h2 : HasDerivAt f (g x) x := by
    have h3 : HasDerivAt (fun y => f 0 + ∫ z in (0:ℝ)..y, g z) (g x) x :=
      (intervalIntegral.integral_hasDerivAt_right (h.deriv_cont.intervalIntegrable _ _)
        (h.deriv_cont.stronglyMeasurableAtFilter _ _) h.deriv_cont.continuousAt).const_add _
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hx0 hx1] with y hy using h.prim y hy
  rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx0, hx1.le⟩), h2.deriv, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hG x (Ioo_subset_Icc_self hx)) 2

/-! ### Count errors in the window -/

/-- Large count errors in an interval are rare. The constant does not depend on the density. -/
theorem window_tail : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Smooth f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 → ∀ μ, 0 < μ →
    (iidLaw (densLaw f) n).real {X | ¬ ∀ l r, p ≤ l → l ≤ r → r ≤ q →
      |n*massErr f X l r| ≤ μ} ≤ M*(n*(prim f q - prim f p) + 1)^2/μ^4 := by
  obtain ⟨M, hM, hmax⟩ := window_pairs
  refine ⟨M, hM, fun f g h n hn p q hp hpq hq hF μ hμ => ?_⟩
  have := h.prob
  obtain ⟨hd, hlaw⟩ := h.dens
  have hF' : prim (ext f) q - prim (ext f) p = prim f q - prim f p := by
    rw [prim_ext hp (hpq.trans hq), prim_ext (hp.trans hpq) hq]
  obtain ⟨K, -, hK0, hKi, hKm, hK⟩ := hmax _ _ hd n hn p q hp hpq hq (hF'.trans_le hF)
  rw [hlaw] at hKi hKm hK
  rw [hF'] at hKm
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hK0) hKi (μ^4)).trans
    hKm)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hK] with X hX hbad
  change ¬ ∀ l r, _ at hbad
  push Not at hbad
  obtain ⟨l, r, h1, h2, h3, h4⟩ := hbad
  refine le_trans ?_ (hX l r h1 h2 h3)
  rw [massErr_ext (hp.trans h1) h2 (h3.trans hq),
    ← (by decide : Even 4).pow_abs (n*massErr f X l r)]
  exact pow_le_pow_left₀ hμ.le h4.le 4

/-- The mass of an interval of the window. -/
theorem WinSeq.mass_le (h : Smooth f g) (hs : WinSeq f g L u v) :
    ∀ᶠ n in atTop, ∀ p q, u n ≤ p → p ≤ q → q ≤ v n →
      prim f q - prim f p ≤ 2*f (u n)*(q-p) := by
  obtain ⟨s, c, C, -, hc, -, hb⟩ := h.bounds
  filter_upwards [hs.mass_near h hc] with n hn p q hp hpq hq
  have h1 := (abs_le.mp (hn p q hp hpq hq)).2
  have h2 := (hb _ (hs.mem_left n)).1
  rw [prim_sub h.cont]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hpq)]

/-- **The cost of one bin on the window.** -/
theorem winFit_cost {L ϑ : ℝ} (hL : 0 < L) (hϑ : 0 < ϑ) : ∃ Λ : ℝ, 0 < Λ ∧
    ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v → ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real
        {X | Λ*f (u n) < binCost f n (draw n X) (u n, v n)} ≤ ϑ := by
  obtain ⟨M, hM, htail⟩ := window_tail
  let R := 9*M/ϑ + 1
  have hR : 1 ≤ R := by simp only [R]; linarith [show 0 ≤ 9*M/ϑ by positivity]
  have hR2 : 9*M/R^2 ≤ ϑ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 9*M ≤ ϑ*R := by simp only [R]; rw [mul_add, mul_div_cancel₀ _ hϑ.ne']; linarith
    nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg hϑ.le (by linarith : 0 ≤ R))]
  refine ⟨L^3/6 + R, by positivity, fun f g h u v hs => ?_⟩
  obtain ⟨s, c, C, -, hc, hC, hb⟩ := h.bounds
  have hNL := (h.unitMass_tendsto hs.mem_left).atTop_mul_pos hL hs.len
  filter_upwards [mesh_bias h hs hL one_pos one_pos, hs.mass_le h,
    hNL.eventually_ge_atTop 1, eventually_ge_atTop 2,
    (hs.width h).eventually_lt_const (show 0 < 1/(4*C) by positivity)]
    with n hbias hmass hN1 hn2 hwidth
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hm := hs.mem_left n
  have hf0 := h.pos hm
  have hvu := sub_pos.mpr huv
  have hℓ := h.unitLen_pos hn hm
  have hNL' : unitMass f g n (u n)*((v n - u n)/unitLen f g n (u n)) = n*f (u n)*(v n - u n) := by
    rw [unitMass]; field_simp
  rw [hNL'] at hN1
  set T := n*f (u n)*(v n - u n)
  have hT : 0 < T := by positivity
  have hm1 := hmass (u n) (v n) le_rfl huv.le le_rfl
  have hhalf : prim f (v n) - prim f (u n) ≤ 1/2 := by
    refine hm1.trans ?_
    have h1 : (v n - u n)*(4*C) < 1 := (lt_div_iff₀ (by positivity)).mp hwidth
    nlinarith [mul_le_mul_of_nonneg_right (hb _ hm).2.1 hvu.le]
  have hF0 : 0 ≤ prim f (v n) - prim f (u n) := by
    rw [prim_sub h.cont]
    exact intervalIntegral.integral_nonneg huv.le fun x hx => (h.pos (hs.sub n hx)).le
  have hμ : 0 < √(R*T) := by positivity
  have hμ4 : √(R*T)^4 = R^2*T^2 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity), mul_pow]
  have key := htail f g h n hn2 (u n) (v n) (hs.low n) huv.le (hs.high n) hhalf _ hμ
  have := h.prob
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (key.trans ?_)
  · intro X hX hall
    change _ < binCost f n (draw n X) (u n, v n) at hX
    refine absurd hX (not_lt.mpr ?_)
    have h1 := hall (u n) (v n) le_rfl huv.le le_rfl
    have h2 := hbias 0 1 one_pos le_rfl
    simp only [pt, wid, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, div_one,
      sub_zero, add_sub_cancel] at h2
    have h3 : n*bias f (u n) (v n) ≤ L^3/6*f (u n) := by
      rw [← div_le_iff₀ hf0]; linarith [(abs_le.mp h2).2]
    have h4 : (n*massErr f X (u n) (v n))^2 ≤ R*T := by
      rw [← sq_abs, ← Real.sq_sqrt (show 0 ≤ R*T by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h5 : n*(massErr f X (u n) (v n)^2/(v n - u n)) ≤ R*f (u n) := by
      rw [mul_div_assoc', div_le_iff₀ hvu]
      refine le_of_mul_le_mul_left ?_ hn'
      calc _ = (n*massErr f X (u n) (v n))^2 := by ring
        _ ≤ R*T := h4
        _ = _ := by simp only [T]; ring
    rw [binCost_draw hn, binLossOf_bias h.cont X huv, mul_add]
    linarith
  · refine le_trans ?_ hR2
    rw [hμ4]
    have h1 : n*(prim f (v n) - prim f (u n)) + 1 ≤ 3*T := by
      have : n*(prim f (v n) - prim f (u n)) ≤ n*(2*f (u n)*(v n - u n)) := by gcongr
      simp only [T] at hN1 ⊢; linarith
    calc _ ≤ M*(3*T)^2/(R^2*T^2) := by gcongr
      _ = _ := by field_simp; norm_num

/-! ### The best mesh chain -/

/-- A chain of cells is a partition. -/
theorem mesh_partition (f : ℝ → ℝ) (hn : 0 < n) (X : Fin n → ℝ) {u D : ℝ} (hD : 0 < D) (j : ℕ) :
    ∃ Q, PartOn u (pt u D j) Q ∧ winCost f n (draw n X) Q = opt (cellCost f X u D) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨∅, ?_, by simp [winCost, opt_zero]⟩
      have : pt u D 0 = u := by simp [pt]
      rw [this]; exact .empty u
    · obtain ⟨i, hi, he⟩ := opt_eq (cellCost f X u D) hj
      obtain ⟨Q, hQ, hl⟩ := ih i hi
      have hlt := pt_strict (u := u) hD hi
      have hs := PartOn.single hlt
      refine ⟨_, hQ.union hs (le_pt hD i) hlt.le, ?_⟩
      rw [winCost, Finset.sum_union (hQ.disjoint hs), he, ← hl, winCost, Finset.sum_singleton,
        binCost_draw hn, cellCost]

/-- Bounds on the cells give a bound on the least total. -/
theorem opt_scale {c c' : ℕ → ℕ → ℝ} {A : ℝ} (m : ℕ)
    (h : ∀ i j, i < j → j ≤ m → c i j ≤ A*c' i j) : opt c m ≤ A*opt c' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c' hm
      have h1 := ih i hi fun p q h1 h2 => h p q h1 (h2.trans hi.le)
      have h2 := h i m hi le_rfl
      rw [he, mul_add]
      exact (opt_le c hi).trans (add_le_add h1 h2)

/-! ### The sum over the steps -/

/-- The scaled tube mass of the histogram. -/
def tubeMass (f g : ℝ → ℝ) (a : ℝ) (X : Fin n → ℝ) (B : Bins) (x p q : ℝ) : ℝ :=
  (∫ y in p..q, tri a (gap X B y/√(unitMass f g n x)))/unitLen f g n x

/-- The error term of the tube mass. -/
def tubeErr (E τ : ℝ) : ℝ := 2*τ^2 + 3*√(2*τ*E) + τ

theorem tubeMass_add {a : ℝ} (ha : 0 < a) (x p q r : ℝ) :
    tubeMass f g a X B x p q + tubeMass f g a X B x q r = tubeMass f g a X B x p r := by
  have hi (s t : ℝ) : IntervalIntegrable (fun y => tri a (gap X B y/√(unitMass f g n x)))
      volume s t := by
    refine (intervalIntegrable_const (c := 1/a)).mono_fun
      ((tri_continuous a).measurable.comp
        ((gap_measurable X B).div_const _)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (tri_nonneg ha _), Real.norm_of_nonneg (by positivity)]
    exact tri_le ha _
  rw [tubeMass, tubeMass, tubeMass, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hi p q) (hi q r)]

set_option maxHeartbeats 1000000 in
/-- **One sample.** The conditions hold for large samples with large probability. -/
theorem chain_sample (h : Smooth f g) (hn : 0 < n) (hL : 0 < L) (hk : 0 < k) {u v a η Λ τ : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ha : 0 < a) (hτ : 0 < τ) (hτ1 : τ ≤ 1/4)
    (hΛ : 0 < Λ) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B) (ku : SharpRisk.IsKnot B u)
    (kv : SharpRisk.IsKnot B v) (hL1 : |(v-u)/unitLen f g n u - L| ≤ τ) (hLτ : 2*τ ≤ L)
    (hkL : (L+1)/k ≤ τ^2) (hg : ∀ x ∈ Icc u v, |g x| ≤ 2*|g u|)
    (hcell : ∀ i < k, ∀ y ∈ Icc (pt u ((v-u)/k) i) (pt u ((v-u)/k) (i+1)),
      |n*massErr f X (pt u ((v-u)/k) i) y| ≤ τ^2*√(unitMass f g n u))
    (hcost : ∀ i j, i < j → j ≤ k →
      stepOf (cst (L/k) (path (L/k) (winNoise f g n u v k (draw n X)))) i j ≤
        (1+τ)*(cellCost f X u ((v-u)/k) i j/f u))
    (hgap : ∀ i l j, i ≤ l → l < j → j ≤ k →
      |(SignType.sign (g u) : ℝ)*(n*(sampleMass X (pt u ((v-u)/k) i) (pt u ((v-u)/k) l) -
          (pt u ((v-u)/k) l - pt u ((v-u)/k) i)*
            sampleHeight X (pt u ((v-u)/k) i) (pt u ((v-u)/k) j)))/√(unitMass f g n u) -
        (path (L/k) (winNoise f g n u v k (draw n X)) l -
          itp (L/k) (path (L/k) (winNoise f g n u v k (draw n X))) i j l -
          wid (L/k) i l*wid (L/k) l j/2)| ≤ τ)
    (hKB : n*sqErr f X B u v ≤ (Λ+1)*f u) {η' : ℝ} (hη : |η'| ≤ η) :
    best (til a (L/k) η' (path (L/k) (winNoise f g n u v k (draw n X)))) 0 k ≤
      (1+τ)*((1+3*τ)*(n*sqErr f X B u v/f u) + 8*τ*(L+1) + 12*τ*(L+1)^2) +
        η'*tubeMass f g a X B u u v +
        η*(τ/a + (L+1)/a^2*tubeErr (2*(Λ+1) + 8*(L+1) + 12*(L+1)^2) τ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm : u ∈ Icc (0:ℝ) 1 := ⟨hu, huv.le.trans hv⟩
  have hf0 := h.pos hm
  have hℓ := h.unitLen_pos hn hm
  have hN := h.unitMass_pos hn hm
  have hcube := h.unit_cube hn hm
  have hNdef : unitMass f g n u = n*f u*unitLen f g n u := rfl
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  obtain ⟨hd, -⟩ := h.dens
  set D := (v-u)/k
  have hD : 0 < D := div_pos (sub_pos.mpr huv) hk'
  set W := path (L/k) (winNoise f g n u v k (draw n X))
  have hvk : v = pt u D k := by simp only [pt, D]; field_simp; ring
  have hTube (p q : ℝ) : tubeMass f g a X B u p q =
    (∫ y in p..q, tri a (gap X B y/√(unitMass f g n u)))/unitLen f g n u := rfl
  set ℓ := unitLen f g n u
  set N := unitMass f g n u
  set E := 2*(Λ+1) + 8*(L+1) + 12*(L+1)^2
  have hE : 0 < E := by positivity
  set γ := |g u|
  have hγ : γ^2 = g u^2 := sq_abs _
  have hs0 : 0 < √N := Real.sqrt_pos.mpr hN
  have hsN : √N^2 = N := Real.sq_sqrt hN.le
  set L' := (v-u)/ℓ
  have hL'0 : 0 < L' := div_pos (sub_pos.mpr huv) hℓ
  obtain ⟨l1, l2⟩ := abs_le.mp hL1
  have hL'1 : L' ≤ L+1 := by linarith
  have hvu : v - u = L'*ℓ := by simp only [L']; field_simp
  have hDℓ : D = L'/k*ℓ := by simp only [D]; rw [hvu]; ring
  let ρ := τ*ℓ
  have hρ : 0 < ρ := by positivity
  have hDρ : D ≤ τ*ρ := by
    have : L'/k ≤ τ^2 := le_trans (by gcongr) hkL
    rw [hDℓ]
    calc _ ≤ τ^2*ℓ := by gcongr
      _ = _ := by simp only [ρ]; ring
  have hDρ' : D < ρ := by nlinarith
  have hρv : u + ρ ≤ v := by
    have : τ*ℓ ≤ L'*ℓ := by gcongr; linarith
    simp only [ρ]; linarith
  -- count errors in the cells
  set μ := τ^2*√N
  have hμ : 0 < μ := by positivity
  have p0 (i : ℕ) : 0 ≤ pt u D i := hu.trans (le_pt hD i)
  have hcell' (i : ℕ) (hi : i ≤ k) (y : ℝ) (h1 : pt u D i ≤ y) (h2 : y ≤ pt u D (i+1))
      (h3 : y ≤ v) : |n*massErr (ext f) X (pt u D i) y| ≤ μ := by
    rw [massErr_ext (p0 i) h1 (h3.trans hv)]
    rcases hi.lt_or_eq with h4 | rfl
    · exact hcell i h4 y ⟨h1, h2⟩
    · rw [← hvk] at h1 ⊢
      rw [le_antisymm h3 h1]
      simp [massErr, sampleMass, hμ.le, ← not_lt]
  -- the two terms of the cost
  let A₁ := 8*μ^2/(τ*n*ρ^2)
  let A₂ := 3*n*ρ*(2*γ)^2*(v-u)
  have hA1 : A₁*(v-u) = 8*τ*L'*f u := by
    simp only [A₁, μ, ρ]
    rw [mul_pow τ, mul_pow (τ^2), hsN, hNdef, hvu]
    field_simp
  have hA2 : A₂*(v-u) = 12*τ*L'^2*f u := by
    simp only [A₂, ρ]
    rw [hvu, mul_pow 2 γ, hγ]
    linear_combination 12*τ*L'^2*hcube
  have hA1' : 0 ≤ A₁ := by positivity
  have hA2' : 0 ≤ A₂ := by have := sub_pos.mpr huv; positivity
  set S := 2*τ^2 + 3*√(2*τ*E) + τ
  have hS : 0 ≤ S := by positivity
  let e := |L/k - D/ℓ|/a + D/ℓ*(S/a^2)
  have he : 0 ≤ e := by positivity
  let Ψ (t : ℝ) : ℝ := (1+τ)*((1+3*τ)*(n*sqErr f X B u t) + A₁*t)/f u
  let Γ (j : ℕ) : ℝ := (1+τ)*(A₂*pt u D j)/f u + η'*tubeMass f g a X B u u (pt u D j) + η*(j*e)
  have hstep : ∀ s t i j, SharpRisk.IsKnot B s → SharpRisk.IsKnot B t → u ≤ s → s + ρ ≤ t →
      t ≤ v → (∀ y ∈ Ioo (s+ρ) (t-ρ), ¬ SharpRisk.IsKnot B y) → i < j → j ≤ k →
      s ∈ Ico (pt u D i) (pt u D (i+1)) → t ∈ Ico (pt u D j) (pt u D (j+1)) →
      stepOf (til a (L/k) η' W) i j ≤ Ψ t - Ψ s + (Γ j - Γ i) := by
    intro s t i j ks kt hus hst htv hno hij hj hsi htj
    have hpij := pt_strict (u := u) hD hij
    have hpj : pt u D j ≤ v := htj.1.trans htv
    have hsv : s ≤ v := by linarith
    have hst' : s ≤ t := by linarith
    have c1 := step_cost hd hn hX hB (G := 2*γ) (u := u) (v := v) hD hτ (by linarith) hDρ hρ
      (fun p q hp hpq hq => h.energy (hu.trans hp) hpq (hq.trans hv)
        fun x hx => hg x ⟨hp.trans hx.1, hx.2.trans hq⟩)
      ks kt hst htv hno hij hsi htj (hcell' i (hij.le.trans hj) s hsi.1 hsi.2.le hsv)
      (hcell' j hj t htj.1 htj.2.le htv)
    rw [sqErr_ext (hu.trans hus) hst' (htv.trans hv)] at c1
    have hcc : cellCost (ext f) X u D i j = cellCost f X u D i j := by
      rw [cellCost, cellCost, binLoss_ext (p0 i) hpij.le (hpj.trans hv)]
    -- the total cost of the step is bounded
    have hq0 : 0 ≤ n*sqErr f X B s t := mul_nonneg hn'.le (sqErr_nonneg hst')
    have c2 : n*sqErr f X B s t ≤ (Λ+1)*f u := (mul_le_mul_of_nonneg_left
      (sqErr_mono h.cont hB hu hus hst' htv hv) hn'.le).trans hKB
    have c3 : cellCost (ext f) X u D i j ≤ E*f u := by
      have b1 : 8*μ^2/(τ*n*ρ^2)*(t-s) ≤ A₁*(v-u) := by
        change A₁*(t-s) ≤ _
        gcongr
      have b2 : 3*n*ρ*(2*γ)^2*(v-u)*(pt u D j - pt u D i) ≤ A₂*(v-u) := by
        change A₂*(pt u D j - pt u D i) ≤ _
        have := le_pt (u := u) hD i
        gcongr
      rw [hA1] at b1
      rw [hA2] at b2
      have b3 : (1+3*τ)*(n*sqErr f X B s t) ≤ 2*((Λ+1)*f u) :=
        mul_le_mul (by linarith) c2 hq0 (by norm_num)
      have b4 : 8*τ*L'*f u ≤ 8*(L+1)*f u := by
        have : τ*L' ≤ 1*(L+1) := by gcongr; linarith
        nlinarith
      have b5 : 12*τ*L'^2*f u ≤ 12*(L+1)^2*f u := by
        have : τ*L'^2 ≤ 1*(L+1)^2 := by gcongr; linarith
        nlinarith
      simp only [E]
      linarith
    -- tube mass
    have tube : ∀ l ∈ Finset.Ico i j,
        η'*tub a (L/k) W i j l ≤ η'*tubeMass f g a X B u (pt u D l) (pt u D (l+1)) + η*e := by
      intro l hl
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hl
      have hσ : |(SignType.sign (g u) : ℝ)| = 1 := by
        rcases lt_or_gt_of_ne (h.ne hm) with h3 | h3
        · simp [sign_neg h3]
        · simp [sign_pos h3]
      have hsi2 := hsi.2
      have htj2 := htj.2
      rw [pt_succ] at hsi2 htj2
      have hpl1 := pt_mono (u := u) hD h2
      have key := mesh_tube (a := a) (δ := L/k) (ℓ := ℓ) (D := D)
        (T := (SignType.sign (g u) : ℝ)) (σ := S)
        (M := W l - itp (L/k) W i j l - wid (L/k) i l*wid (L/k) l j/2)
        (w := fun y => gap X B y/√N) ha hℓ hD (pt u D l) ((gap_measurable X B).div_const _) hσ
        fun x hx => by
          rw [← pt_succ] at hx
          have hxj : x ≤ pt u D j := hx.2.trans hpl1
          have hx2 := hx.2
          rw [pt_succ] at hx2
          have q1 := step_point (μ := μ) (r := 2*n*ρ) (E := E*f u) hd hX hB (p0 i)
            (pt_mono hD h1) hx.1 hxj (by linarith) hpij hsi.1 (by linarith)
            (hsi.2.le.trans (pt_mono hD hij)) htj.1 (by linarith) hDρ'.le ks kt hno
            (by
              rw [sqErr_ext (p0 i) (hsi.1.trans hst') (htv.trans hv)]
              refine (mul_le_mul_of_nonneg_left (sqErr_mono h.cont hB hu (le_pt hD i)
                (hsi.1.trans hst') htv hv) hn'.le).trans (hKB.trans ?_)
              have : Λ+1 ≤ E := by
                simp only [E]; nlinarith [sq_nonneg (L+1)]
              gcongr) c3 (by nlinarith)
            (hcell' i (hij.le.trans hj) s hsi.1 hsi.2.le hsv) (hcell' j hj t htj.1 htj.2.le htv)
            (hcell' l (h2.le.trans hj) x hx.1 hx.2 (hxj.trans hpj))
          have q2 := hgap i l j h1 h2 hj
          have q3 : √(2*n*ρ*(E*f u)) = √N*√(2*τ*E) := by
            rw [← Real.sqrt_mul hN.le, hNdef]; congr 1; simp only [ρ]; ring
          rw [q3] at q1
          set Y := n*(sampleMass X (pt u D i) (pt u D l) -
            (pt u D l - pt u D i)*sampleHeight X (pt u D i) (pt u D j))
          have q4 : |(SignType.sign (g u) : ℝ)*(gap X B x/√N) - (SignType.sign (g u) : ℝ)*Y/√N| ≤
              2*τ^2 + 3*√(2*τ*E) := by
            have r1 : (SignType.sign (g u) : ℝ)*(gap X B x/√N) - (SignType.sign (g u) : ℝ)*Y/√N =
                -(SignType.sign (g u) : ℝ)*(Y - gap X B x)/√N := by ring
            rw [r1, abs_div, abs_mul, abs_neg, hσ, one_mul, abs_of_pos hs0, div_le_iff₀ hs0]
            refine q1.trans_eq ?_
            simp only [μ]; ring
          exact (abs_sub_le _ _ _).trans (add_le_add q4 q2)
      rw [← pt_succ, ← hTube] at key
      have k1 := le_abs_self (η'*(tub a (L/k) W i j l -
        tubeMass f g a X B u (pt u D l) (pt u D (l+1))))
      have k2 : |η'*(tub a (L/k) W i j l - tubeMass f g a X B u (pt u D l) (pt u D (l+1)))| ≤
          η*e := by
        rw [abs_mul]
        exact mul_le_mul hη key (abs_nonneg _) hη0
      linarith
    have tubes := Finset.sum_le_sum tube
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij.le] at tubes
    have hsum : ∑ l ∈ Finset.Ico i j, tubeMass f g a X B u (pt u D l) (pt u D (l+1)) =
        tubeMass f g a X B u u (pt u D j) - tubeMass f g a X B u u (pt u D i) := by
      rw [← Finset.sum_Ico_sub (fun l => tubeMass f g a X B u u (pt u D l)) hij.le]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← tubeMass_add ha u u (pt u D l) (pt u D (l+1))]; ring
    rw [hsum] at tubes
    have htil : stepOf (til a (L/k) η' W) i j =
        stepOf (cst (L/k) W) i j + η'*∑ l ∈ Finset.Ico i j, tub a (L/k) W i j l := by
      simp only [stepOf, til, Finset.sum_add_distrib, Finset.mul_sum]
    have c4 := hcost i j hij hj
    rw [hcc] at c1
    have c5 : (1+τ)*(cellCost f X u D i j/f u) ≤
        (1+τ)*(((1+3*τ)*(n*sqErr f X B s t) + A₁*(t-s) + A₂*(pt u D j - pt u D i))/f u) := by
      gcongr
    have hadd := sqErr_add (X := X) h.cont hB hu hus hst' (htv.trans hv)
    rw [htil]
    have e1 : Ψ t - Ψ s + (Γ j - Γ i) =
        (1+τ)*(((1+3*τ)*(n*sqErr f X B s t) + A₁*(t-s) + A₂*(pt u D j - pt u D i))/f u) +
        (η'*(tubeMass f g a X B u u (pt u D j) - tubeMass f g a X B u u (pt u D i)) +
          ((j:ℝ)-i)*(η*e)) := by
      simp only [Ψ, Γ]
      rw [← hadd]; ring
    rw [e1]
    linarith
  have main := knot_chain hD hvk hDρ' hρv ku kv hstep
  rw [← best_zero] at main
  refine main.trans ?_
  have z1 : sqErr f X B u u = 0 := by simp [sqErr]
  have z2 : tubeMass f g a X B u u u = 0 := by simp [tubeMass]
  have z3 : pt u D 0 = u := by simp [pt]
  have hke : k*e = |L - L'|/a + L'/a^2*S := by
    have r1 : (k:ℝ)*|L/k - D/ℓ| = |L - L'| := by
      rw [← abs_of_pos hk', ← abs_mul, abs_of_pos hk', hDℓ]; congr 1; field_simp
    simp only [e]
    rw [mul_add, mul_div_assoc', r1, hDℓ]; field_simp
  have e2 : Ψ v - Ψ u + (Γ k - Γ 0) =
      (1+τ)*((1+3*τ)*(n*sqErr f X B u v/f u) + 8*τ*L' + 12*τ*L'^2) +
        η'*tubeMass f g a X B u u v + η*(|L - L'|/a + L'/a^2*S) := by
    have r1 : 8*τ*L' = A₁*(v-u)/f u := by rw [hA1]; field_simp
    have r2 : 12*τ*L'^2 = A₂*(v-u)/f u := by rw [hA2]; field_simp
    simp only [Ψ, Γ]
    rw [r1, r2, ← hke, z3, z1, z2, ← hvk]
    push_cast; ring
  rw [e2, tubeErr]
  have hLL : |L - L'| ≤ τ := by rw [abs_sub_comm]; exact hL1
  gcongr

/-! ### The event and the choice of constants -/

/-- The error of `winFit_chain` as a function of the small parameter. -/
def chainErr (L a η Λ τ : ℝ) : ℝ :=
  ((1+τ)*(1+3*τ)*(1+τ) - 1)*(2*Λ) + (1+τ)*((1+3*τ)*τ + 8*τ*(L+1) + 12*τ*(L+1)^2) +
    η*(τ/a + (L+1)/a^2*tubeErr (2*(Λ+1) + 8*(L+1) + 12*(L+1)^2) τ)

theorem chainErr_small {L a η Λ z : ℝ} (hL : 0 < L) (hz : 0 < z) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/4 ∧ 2*τ ≤ L ∧ chainErr L a η Λ τ ≤ z := by
  have hc : Continuous (chainErr L a η Λ) := by unfold chainErr tubeErr; fun_prop
  have h0 : chainErr L a η Λ 0 = 0 := by simp [chainErr, tubeErr]
  have h1 : ∀ᶠ τ in 𝓝 (0:ℝ), chainErr L a η Λ τ < z :=
    hc.continuousAt.eventually_lt_const (by rwa [h0])
  have h2 : ∀ᶠ τ in 𝓝[>] (0:ℝ), chainErr L a η Λ τ < z := h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT (show 0 < min (1/4) (L/2) by positivity))).exists
  have h5 := h4.2.le.trans (min_le_left _ _)
  have h6 := h4.2.le.trans (min_le_right _ _)
  exact ⟨τ, h4.1, h5, by linarith, h3.le⟩

/-- Small count errors in every cell of the mesh. -/
theorem cell_event (hL : 0 < L) {τ ϑ : ℝ} (hτ : 0 < τ) (hϑ : 0 < ϑ) :
    ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v →
      ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real {X | ¬ ∀ i < k,
        ∀ y ∈ Icc (pt (u n) ((v n - u n)/k) i) (pt (u n) ((v n - u n)/k) (i+1)),
          |n*massErr f X (pt (u n) ((v n - u n)/k) i) y| ≤ τ^2*√(unitMass f g n (u n))} ≤ ϑ := by
  obtain ⟨M, hM, htail⟩ := window_tail
  have hbig : ∀ᶠ k : ℕ in atTop, 9*M*(L+1)^2/(τ^8*ϑ) ≤ k :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hbig, eventually_gt_atTop 0] with k hkM hk f g h u v hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨s, c, C, -, hc, hC, hb⟩ := h.bounds
  filter_upwards [hs.mass_le h, (h.unitMass_tendsto hs.mem_left).eventually_ge_atTop (k/(L+1)),
    eventually_ge_atTop 2, (hs.width h).eventually_lt_const (show 0 < 1/(4*C) by positivity),
    hs.len.eventually_lt_const (show L < L+1 by linarith)]
    with n hmass hNk hn2 hwidth hL1
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hm := hs.mem_left n
  have hf0 := h.pos hm
  have hvu := sub_pos.mpr huv
  have hℓ := h.unitLen_pos hn hm
  have hN := h.unitMass_pos hn hm
  have hNdef : unitMass f g n (u n) = n*f (u n)*unitLen f g n (u n) := rfl
  set ℓ := unitLen f g n (u n)
  set N := unitMass f g n (u n)
  set D := (v n - u n)/k
  have hD : 0 < D := by positivity
  have hvk : v n = pt (u n) D k := by simp only [pt, D]; field_simp; ring
  have := h.prob
  let A (i : ℕ) : Set (Fin n → ℝ) := {X | ¬ ∀ l r, pt (u n) D i ≤ l → l ≤ r →
    r ≤ pt (u n) D (i+1) → |n*massErr f X l r| ≤ τ^2*√N}
  have hA : ∀ i ∈ Finset.range k, (iidLaw (densLaw f) n).real (A i) ≤ ϑ/k := by
    intro i hi
    have hi' : i + 1 ≤ k := Finset.mem_range.mp hi
    have p1 := le_pt (u := u n) hD i
    have p2 : pt (u n) D i ≤ pt (u n) D (i+1) := pt_mono hD (Nat.le_succ i)
    have p3 : pt (u n) D (i+1) ≤ v n := (pt_mono hD hi').trans_eq hvk.symm
    have hq : pt (u n) D (i+1) - pt (u n) D i = D := by rw [pt_succ]; ring
    have hDv : D ≤ v n - u n := by linarith
    have hm1 := hmass _ _ p1 p2 p3
    rw [hq] at hm1
    have hF0 : 0 ≤ prim f (pt (u n) D (i+1)) - prim f (pt (u n) D i) := by
      rw [prim_sub h.cont]
      exact intervalIntegral.integral_nonneg p2 fun x hx =>
        (h.pos (hs.sub n ⟨p1.trans hx.1, hx.2.trans p3⟩)).le
    have hhalf : prim f (pt (u n) D (i+1)) - prim f (pt (u n) D i) ≤ 1/2 := by
      refine hm1.trans ?_
      have h1 : (v n - u n)*(4*C) < 1 := (lt_div_iff₀ (by positivity)).mp hwidth
      nlinarith [mul_le_mul (hb _ hm).2.1 hDv hD.le hC.le]
    refine (htail f g h n hn2 _ _ ((hs.low n).trans p1) p2 (p3.trans (hs.high n)) hhalf
      (τ^2*√N) (by positivity)).trans ?_
    have hμ4 : (τ^2*√N)^4 = τ^8*N^2 := by
      rw [mul_pow, ← pow_mul, show √N^4 = (√N^2)^2 by ring, Real.sq_sqrt hN.le]
    have hDℓ : D ≤ (L+1)*ℓ/k := by
      have : v n - u n ≤ (L+1)*ℓ := ((div_lt_iff₀ hℓ).mp hL1).le
      simp only [D]; gcongr
    have h1 : n*(prim f (pt (u n) D (i+1)) - prim f (pt (u n) D i)) + 1 ≤ 3*(N*(L+1)/k) := by
      have e1 : 1 ≤ N*(L+1)/k := by
        rw [div_le_iff₀ (by positivity)] at hNk
        rwa [le_div_iff₀ hk', one_mul]
      have e2 : n*(prim f (pt (u n) D (i+1)) - prim f (pt (u n) D i)) ≤
          n*(2*f (u n)*((L+1)*ℓ/k)) := by
        gcongr; exact hm1.trans (by gcongr)
      have e3 : n*(2*f (u n)*((L+1)*ℓ/k)) = 2*(N*(L+1)/k) := by rw [hNdef]; ring
      linarith
    rw [hμ4]
    calc _ ≤ M*(3*(N*(L+1)/k))^2/(τ^8*N^2) := by gcongr
      _ = 9*M*(L+1)^2/(τ^8*ϑ)*(ϑ/k^2) := by field_simp; norm_num
      _ ≤ k*(ϑ/k^2) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ (iidLaw (densLaw f) n).real (⋃ i ∈ Finset.range k, A i) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro X hX
        change ¬ ∀ i < k, _ at hX
        push Not at hX
        obtain ⟨i, hi, y, hy, h1⟩ := hX
        refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, fun hall => ?_⟩
        exact absurd (hall _ y le_rfl hy.1 hy.2) (not_le.mpr h1)
    _ ≤ ∑ i ∈ Finset.range k, (iidLaw (densLaw f) n).real (A i) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range k, ϑ/k := Finset.sum_le_sum hA
    _ = ϑ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- The path at the mesh points, from the errors in the cells. -/
theorem path_bound {u D μ : ℝ} (hD : 0 < D) (hcell : ∀ i < k,
    ∀ y ∈ Icc (pt u D i) (pt u D (i+1)), |n*massErr f X (pt u D i) y| ≤ μ) (i : ℕ) (hi : i ≤ k) :
    |n*massErr f X u (pt u D i)| ≤ i*μ := by
  induction i with
  | zero => simp [pt, massErr, sampleMass, ← not_lt]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 : pt u D i ≤ pt u D (i+1) := pt_mono hD (Nat.le_succ i)
    have h3 := hcell i (by omega) _ (right_mem_Icc.mpr h2)
    rw [← massErr_join (f := f) (X := X) (le_pt hD i) h2, mul_add]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- **Step 3 of the window theorem.** The tilted model cost is at most the model cost plus the
tilt of a nearly optimal partition. -/
theorem winFit_chain {L a η z ϑ : ℝ} (hL : 0 < L) (ha : 0 < a) (hz : 0 < z)
    (hϑ : 0 < ϑ) : ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
    WinSeq f g L u v → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ),
      (iidLaw (densLaw f) n).real Eᶜ ≤ ϑ ∧
      ∀ X ∈ E, ∀ B, WinFit f X (u n) (v n) ((n:ℝ)⁻¹^3) B → ∀ η', |η'| ≤ η →
        let W := path (L/k) (winNoise f g n (u n) (v n) k (draw n X))
        best (til a (L/k) η' W) 0 k ≤ best (cst (L/k) W) 0 k + η'*
          ((∫ x in (u n)..(v n), tri a (gap X B x/√(unitMass f g n (u n))))/
            unitLen f g n (u n)) + z := by
  obtain ⟨Λ, hΛ, hcost⟩ := winFit_cost hL (half_pos hϑ)
  obtain ⟨τ, hτ, hτ1, hτL, hR⟩ := chainErr_small (L := L) (a := a) (η := η) (Λ := Λ) hL hz
  have hkL : ∀ᶠ k : ℕ in atTop, (L+1)/τ^2 ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [cell_event hL hτ (half_pos hϑ), hkL, eventually_gt_atTop 0]
    with k hcell hkL hk f g h u v hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkL' : (L+1)/k ≤ τ^2 := by
    rw [div_le_iff₀ (by positivity)] at hkL ⊢; linarith
  obtain ⟨s, c, C, hss, hc, hC, hb⟩ := h.bounds
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)⁻¹^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
  filter_upwards [hcell f g h u v hs, hcost f g h u v hs, mesh_cost h hs hL hk hτ (by linarith),
    mesh_gap h hs hL hk hτ (show 0 ≤ k*τ^2 by positivity),
    Metric.tendsto_nhds.mp hs.len τ hτ, hs.near_deriv h hc,
    hsmall.eventually_lt_const (show 0 < τ*c by positivity), eventually_gt_atTop 0]
    with n hcell hcost hmc hmg hlen hg hsm hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  have hm := hs.mem_left n
  obtain ⟨b1, -, b3, -⟩ := hb _ hm
  have hf0 := h.pos hm
  have hD : 0 < (v n - u n)/k := div_pos (sub_pos.mpr huv) hk'
  have hga : c ≤ |g (u n)| := b3.trans ((le_abs_self _).trans_eq (by
    rcases hss with rfl | rfl <;> simp))
  have := h.prob
  let P : Set (Fin n → ℝ) := {X | ∀ i, X i ∈ Ioo (0:ℝ) 1}
  let G : Set (Fin n → ℝ) := {X | ∀ i < k,
    ∀ y ∈ Icc (pt (u n) ((v n - u n)/k) i) (pt (u n) ((v n - u n)/k) (i+1)),
      |n*massErr f X (pt (u n) ((v n - u n)/k) i) y| ≤ τ^2*√(unitMass f g n (u n))}
  let H : Set (Fin n → ℝ) := {X | binCost f n (draw n X) (u n, v n) ≤ Λ*f (u n)}
  refine ⟨P ∩ (G ∩ H), ?_, ?_⟩
  · have hP : (iidLaw (densLaw f) n).real Pᶜ = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      exact (h.obs n 0).mono fun X hX => hX.1
    have hH : (iidLaw (densLaw f) n).real Hᶜ ≤ ϑ/2 := by
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hcost
      intro X hX
      change ¬ _ ≤ _ at hX
      exact not_le.mp hX
    rw [compl_inter, compl_inter]
    have h1 := measureReal_union_le (μ := iidLaw (densLaw f) n) Pᶜ (Gᶜ ∪ Hᶜ)
    have h2 := measureReal_union_le (μ := iidLaw (densLaw f) n) Gᶜ Hᶜ
    have h3 : (iidLaw (densLaw f) n).real Gᶜ ≤ ϑ/2 := hcell
    linarith
  · rintro X ⟨hXP, hXG, hXH⟩ B hB η' hη' W
    have hcell' : ∀ i < k, ∀ y ∈ Icc (pt (u n) ((v n - u n)/k) i)
        (pt (u n) ((v n - u n)/k) (i+1)), |n*massErr f X (pt (u n) ((v n - u n)/k) i) y| ≤
          τ^2*√(unitMass f g n (u n)) := hXG
    have hH : binCost f n (draw n X) (u n, v n) ≤ Λ*f (u n) := hXH
    have hsm' : (n:ℝ)⁻¹^3 ≤ τ*f (u n) := hsm.le.trans (by gcongr)
    have hKB : n*sqErr f X B (u n) (v n) ≤ (Λ+1)*f (u n) := by
      have h1 := hB.single huv
      have h2 : τ*f (u n) ≤ 1*f (u n) := by gcongr; linarith
      linarith
    have hpath : ∀ i ≤ k, |n*massErr f X (u n) (pt (u n) ((v n - u n)/k) i)| ≤
        k*τ^2*√(unitMass f g n (u n)) := fun i hi => by
      refine (path_bound hD hcell' i hi).trans ?_
      rw [mul_assoc]
      have : (i:ℝ) ≤ k := by exact_mod_cast hi
      gcongr
    have main := chain_sample h hn hL hk (hs.low n) huv (hs.high n) ha hτ hτ1 hΛ
      (fun i => (hXP i).1.le) hB.part hB.left hB.right (by rw [← Real.dist_eq]; exact hlen.le)
      hτL hkL' (fun x hx => by
        have h1 := hg x hx
        have h2 := abs_sub_abs_le_abs_sub (g x) (g (u n))
        linarith) hcell' (fun i j hij hj => (hmc X i j hij hj).1)
      (fun i l j h1 h2 h3 => hmg X hpath i l j h1 h2 h3) hKB hη'
    -- the least total of the mesh
    set V := best (cst (L/k) W) 0 k
    obtain ⟨Q, hQ, hQ'⟩ := mesh_partition f hn X (u := u n) hD k
    have hvk : pt (u n) ((v n - u n)/k) k = v n := by simp only [pt]; field_simp; ring
    rw [hvk] at hQ
    have hVe : V = opt (stepOf (cst (L/k) W)) k := best_zero _ _
    have h1 : opt (cellCost f X (u n) ((v n - u n)/k)) k ≤ f (u n)*(1+τ)*V := by
      rw [hVe]
      refine opt_scale k fun i j hij hj => ?_
      have := (hmc X i j hij hj).2
      rw [div_le_iff₀ hf0] at this
      linarith
    have hK : n*sqErr f X B (u n) (v n)/f (u n) ≤ (1+τ)*V + τ := by
      rw [div_le_iff₀ hf0]
      have h2 := hB.near Q hQ
      rw [hQ'] at h2
      linarith
    have hV : V ≤ 2*Λ := by
      have h2 := opt_le (stepOf (cst (L/k) W)) hk
      rw [opt_zero, zero_add, ← hVe] at h2
      have h3 := (hmc X 0 k hk le_rfl).1
      have h4 : cellCost f X (u n) ((v n - u n)/k) 0 k = binCost f n (draw n X) (u n, v n) := by
        rw [cellCost, hvk, binCost_draw hn]; simp [pt]
      rw [h4] at h3
      have h5 : binCost f n (draw n X) (u n, v n)/f (u n) ≤ Λ := (div_le_iff₀ hf0).mpr hH
      have h6 : (1+τ)*(binCost f n (draw n X) (u n, v n)/f (u n)) ≤ (1+τ)*Λ := by gcongr
      have h7 : (1+τ)*Λ ≤ 2*Λ := by gcongr; linarith
      exact h2.trans (h3.trans (h6.trans h7))
    have e1 : (1+τ)*((1+3*τ)*(n*sqErr f X B (u n) (v n)/f (u n)) + 8*τ*(L+1) + 12*τ*(L+1)^2) ≤
        (1+τ)*((1+3*τ)*((1+τ)*V + τ) + 8*τ*(L+1) + 12*τ*(L+1)^2) := by gcongr
    have e2 : ((1+τ)*(1+3*τ)*(1+τ) - 1)*V ≤ ((1+τ)*(1+3*τ)*(1+τ) - 1)*(2*Λ) := by
      have : 0 ≤ (1+τ)*(1+3*τ)*(1+τ) - 1 := by nlinarith [mul_pos hτ hτ, pow_pos hτ 3]
      gcongr
    change _ ≤ V + η'*tubeMass f g a X B (u n) (u n) (v n) + z
    unfold chainErr at hR
    linarith

end OracleCount.CLT

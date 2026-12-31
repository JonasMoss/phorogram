module
public import WidthPower.Global
import Mathlib.Tactic

/-! Deterministic cuts at points of positive density, for all near-maximisers at once. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c ε κ m : ℝ}

theorem separated (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z ∧ z < 1) (hw : ∀ᶠ n in atTop, 0 < w n)
    (hw0 : Tendsto w atTop (𝓝 0)) : ∀ᶠ n in atTop, SeparatedCuts (w n) Z := by
  have h1 : ∀ᶠ n in atTop, ∀ z ∈ Z, w n ≤ z ∧ z ≤ 1-w n := by
    rw [Filter.eventually_all_finset]
    intro z hz
    obtain ⟨h0,h1⟩ := hZ z hz
    filter_upwards [hw0.eventually_le_const h0,hw0.eventually_le_const (sub_pos.mpr h1)] with n h2 h3
    exact ⟨h2,by linarith⟩
  have h2 : ∀ᶠ n in atTop, ∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → 6*w n ≤ |z-y| := by
    rw [Filter.eventually_all_finset]
    intro z hz
    rw [Filter.eventually_all_finset]
    intro y hy
    by_cases hne : z = y
    · exact Eventually.of_forall fun n h => (h hne).elim
    · have h3 : 0 < |z-y|/6 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
      filter_upwards [hw0.eventually_le_const h3] with n h4 _
      linarith
  exact h1.and h2

/-- Near a near-maximiser B there is a partition D with the prescribed cuts. It loses o(1/w) in
the criterion, and on {f ≥ m} the two histograms differ by o(n^(-2/3)) in squared distance. -/
def Cuttable (f : ℝ → ℝ) (a p w ε κ m r Δ : ℝ) (Z : Finset ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∀ B, NearMax w Δ (Extreme.Fast.criterion a p X) B → ∃ D Δ', State f a p w ε X Δ' D ∧
    0 ≤ Δ' ∧ w*Δ' ≤ κ ∧ HasCuts Z D ∧
    r*(∫ x in big f m, (histogram X D x-histogram X B x)^2) ≤ κ

theorem whp_cuts (hf : H1Density f) (h : Regime a p c w Δ) (hm : 0 < m) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, 0 < z ∧ z < 1 ∧ m ≤ ext f z) (hε : 0 < ε) (hεm : 8*ε ≤ m) (hκ : 0 < κ) :
    Whp f (fun n X => Cuttable f a p (w n) ε κ m ((n:ℝ)^(2/3:ℝ)) (Δ n) Z X) := by
  obtain ⟨U,hU,hUb⟩ := dens_top hf
  obtain ⟨A,hA,hsc⟩ := h.scales
  obtain ⟨K,hK,hins⟩ := insert_many hf h.a0 h.p0 hm (U := max U m)
    (fun x => (hUb x).trans (le_max_left _ _)) (le_max_right _ _) Z fun z hz => (hZ z hz).2.2
  let ν := κ/(4*(K*(A+1)))
  have hν : 0 < ν := by unfold ν; positivity
  have hlocal := whp_forall hf Z fun z hz => whp_local hf h.c0 hν (hZ z hz).1 (hZ z hz).2.1 h.width
  refine (((whp_flat hf h.c0 hε h.width).and hf hlocal).and hf (whp_osc hf h hε)).mono hf ?_
  filter_upwards [hsc,h.slow hf hε,separated Z (fun z hz => ⟨(hZ z hz).1,(hZ z hz).2.1⟩) h.pos
    h.width_zero,h.tol_zero.eventually_le_const hν,
    h.tol_zero.eventually_le_const (by positivity : 0 < κ/4),
    h.width_zero.eventually_le_const hν] with n hn hsl hsep ht ht' hwν X hX B hB
  obtain ⟨⟨hflat,hloc⟩,hosc⟩ := hX
  obtain ⟨hs,-,-,-⟩ := hn
  have hw := hs.w0
  choose! L hL using hloc
  have hR : 0 ≤ ν/w n := by positivity
  obtain ⟨D,hD,hDc,hDi⟩ := hins hw hR hsep hs.D0 hεm hflat hsl hL (hosc B hB)
  have hD0 := hs.D0
  have e1 : w n*(ν/w n) = ν := by field_simp
  have e2 : K*(A+1)*ν = κ/4 := by unfold ν; field_simp
  have hKA : 0 ≤ K*A*ν := by positivity
  have hKn : K*ν ≤ κ/4 := by linarith
  refine ⟨D,_,hD,by positivity,?_,hDc,?_⟩
  · have h1 : w n*(Δ n+K*(1+ν/w n)) = w n*Δ n+K*w n+K*(w n*(ν/w n)) := by ring
    rw [h1,e1]
    have := mul_le_mul_of_nonneg_left hwν hK.le
    linarith
  · let I := ∫ x in big f m, (histogram X D x-histogram X B x)^2
    have hn' : (0:ℝ) < n := by exact_mod_cast hs.n0
    have h2 : (n:ℝ)^(2/3:ℝ)*I = (n:ℝ)^(2/3:ℝ)/(n*w n)*(w n*(n*I)) := by field_simp
    change (n:ℝ)^(2/3:ℝ)*I ≤ κ
    rw [h2]
    have hI : 0 ≤ I := setIntegral_nonneg (big_meas hf m) fun _ _ => sq_nonneg _
    have h3 : w n*(n*I) ≤ 3*(K*ν) := by
      refine (mul_le_mul_of_nonneg_left hDi hw.le).trans ?_
      have h4 : w n*(K*(1+Δ n+ν/w n)) = K*(w n+w n*Δ n+w n*(ν/w n)) := by ring
      rw [h4,e1]
      have := mul_le_mul_of_nonneg_left (by linarith : w n+w n*Δ n+ν ≤ 3*ν) hK.le
      linarith
    have h5 := mul_le_mul hs.inv h3 (by positivity) hA.le
    have hKn0 : 0 < K*ν := by positivity
    linarith

end OracleCount.WidthPower

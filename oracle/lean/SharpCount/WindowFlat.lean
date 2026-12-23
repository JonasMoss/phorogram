module

public import SharpCount.Window
public import SharpCount.WindowChoice

/-! # Long cells

Lemma 2 with A = 1 on cells of length about β, for one interval of times. Long cells make the
constant term small, and the energy is paid by a factor √β. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

/-- Equal cells cover their interval. -/
theorem SubCount.cells {N : Set ℝ → ℝ} (hN : SubCount N) {h : ℝ} (hh : 0 < h) (t : ℝ) (m : ℕ) :
    N (Ioc t (t+m*h)) ≤ ∑ j ∈ Finset.range m, N (Ioc (t+j*h) (t+j*h+h)) := by
  induction m with
  | zero => simp [hN.empty]
  | succ m ih =>
    have h1 : Ioc t (t+(m+1:ℕ)*h) = Ioc t (t+m*h) ∪ Ioc (t+m*h) (t+m*h+h) := by
      rw [Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right (by positivity)) (by linarith)]
      congr 1; push_cast; ring
    rw [h1, Finset.sum_range_succ]
    exact (hN.union _ _).trans (add_le_add ih le_rfl)

theorem flat_window : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ t₀ t₁ β : ℝ, 0 ≤ t₀ → t₁ ≤ 1 → 1 ≤ β → β ≤ T/2 → β ≤ (t₁-t₀)*T →
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C*T^2*(t₁-t₀)/√β ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ E : ℝ,
        HasEnergyOn (timeCurve f X B T) t₀ t₁ E →
        upsTime f X B (Ioc t₀ t₁) ≤ V X + C*T*√β*E ∧
        ∀ a, 1/T ≤ a → tubeTime a T f X B (Ioc t₀ t₁) ≤ V X + C*T*√β*E := by
  obtain ⟨C, hC, hwin⟩ := window_charge
  refine ⟨4*C, by linarith, ?_⟩
  intro f g hD n T hT hn t₀ t₁ β h0 h1 hβ hβT hlen
  have hT0 : 0 < T := by linarith
  have := hD.prob
  obtain ⟨N, h, hh, hNh, hb1, hb2⟩ := exists_cells hT0 (by linarith : 0 < β) hlen
  have hTh : 0 < T*h := by positivity
  have hnh : (n:ℝ)*h = T^2*(T*h) := by rw [hn]; ring
  have hnh1 : 1 ≤ (n:ℝ)*h := by rw [hnh]; nlinarith
  have hh2 : h ≤ 1/2 := by nlinarith
  have hend (j : ℕ) (hj : j < N) : t₀+j*h+h ≤ 1 := by
    have : (j:ℝ) + 1 ≤ N := by exact_mod_cast hj
    nlinarith
  have hex (j : ℕ) (hj : j < N) := hwin f g hD n T hT0 hn (t₀+j*h) h (by positivity) hh
    (hend j hj) hh2 hnh1
  choose! Q U _ _ hpos hQ hU hU1 _ _ hall using hex
  let R := √((n:ℝ)*h)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR : R = T*√(T*h) := by
    unfold R; rw [hnh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT0.le]
  have hRβ : R ≤ T*√β := by rw [hR]; gcongr
  let V (X : Fin n → ℝ) := R*∑ j ∈ Finset.range N, (Q j X + U j X)
  have hQ1 (j) (hj : j ∈ Finset.range N) : Integrable (Q j) (iidLaw (densLaw f) n) ∧
      (∫ X, Q j X ∂iidLaw (densLaw f) n) ≤ C := by
    have := hQ j (Finset.mem_range.mp hj) 1 (by norm_num)
    simpa only [pow_one] using this
  have hU' (j) (hj : j ∈ Finset.range N) := hU j (Finset.mem_range.mp hj)
  have hQU (j) (hj : j ∈ Finset.range N) :
      Integrable (fun X => Q j X + U j X) (iidLaw (densLaw f) n) := (hQ1 j hj).1.add (hU' j hj)
  refine ⟨V, fun X => mul_nonneg hR0 (Finset.sum_nonneg fun j hj => add_nonneg
    (hpos j (Finset.mem_range.mp hj) X).1 (hpos j (Finset.mem_range.mp hj) X).2),
    (integrable_finsetSum _ hQU).const_mul R, ?_, ?_⟩
  · have e1 : (∫ X, V X ∂iidLaw (densLaw f) n) ≤ R*(N*(2*C)) := by
      unfold V
      rw [integral_const_mul, integral_finsetSum _ hQU]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun _ => 2*C)
        fun j hj => ?_).trans_eq (by simp)) hR0
      rw [integral_add (hQ1 j hj).1 (hU' j hj)]
      linarith [(hQ1 j hj).2, hU1 j (Finset.mem_range.mp hj)]
    refine e1.trans ?_
    have hs := Real.sq_sqrt hTh.le
    have hr := Real.sq_sqrt (show 0 ≤ β by linarith)
    have hs0 : 0 < √(T*h) := Real.sqrt_pos.mpr hTh
    have hr0 : 0 < √β := Real.sqrt_pos.mpr (by linarith)
    have hrs : √β ≤ 2*√(T*h) := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, hs, hr]; linarith
    rw [le_div_iff₀ hr0, hR]
    calc T*√(T*h)*(N*(2*C))*√β ≤ T*√(T*h)*(N*(2*C))*(2*√(T*h)) := by gcongr
      _ = 4*C*T*N*(√(T*h)^2) := by ring
      _ = 4*C*T^2*(N*h) := by rw [hs]; ring
      _ = _ := by rw [← hNh]; ring
  · filter_upwards [(Finset.range N).eventually_all.mpr fun j hj =>
      hall j (Finset.mem_range.mp hj)] with X hX B hB E hE
    have hE0 : 0 ≤ E := hE.nonneg
    rw [← hNh] at hE ⊢
    obtain ⟨e, he, hes⟩ := energy_cells hh hE
    have key {M : Set ℝ → ℝ} (hM : SubCount M) (hb : ∀ j < N, M (Ioc (t₀+j*h) (t₀+j*h+h)) ≤
        R*((if e j ≤ 1 then Q j X else C*1*e j) + U j X/1^2)) :
        M (Ioc t₀ (t₀+N*h)) ≤ V X + 4*C*T*√β*E := by
      refine (hM.cells hh t₀ N).trans ?_
      have h2 (j) (hj : j ∈ Finset.range N) : M (Ioc (t₀+j*h) (t₀+j*h+h)) ≤
          R*(Q j X + U j X) + R*C*e j := by
        have hj := Finset.mem_range.mp hj
        refine (hb j hj).trans ?_
        have h3 := (hpos j hj X).1
        have h4 : 0 ≤ C*e j := mul_nonneg (by linarith) (he j hj).nonneg
        rw [mul_assoc R, ← mul_add, mul_one, one_pow, div_one]
        refine mul_le_mul_of_nonneg_left ?_ hR0
        split_ifs <;> linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine add_le_add le_rfl ?_
      calc _ ≤ R*C*E := by gcongr
        _ ≤ T*√β*C*E := by gcongr
        _ ≤ 4*(T*√β*C*E) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    have hbd (j) (hj : j < N) := hX j (Finset.mem_range.mpr hj) B hB 1 (e j) le_rfl (he j hj)
    exact ⟨key (upsTime_sub f X B) fun j hj => (hbd j hj).1, fun a ha =>
      key (tubeTime_sub hD (lt_of_lt_of_le (by positivity) ha) T X B) fun j hj =>
        (hbd j hj).2 a ha⟩

end OracleCount.SharpCount

module

public import GridGeneral.BlockLower
public import SharpRisk.Errors

/-! # The mean of the end errors

Lemma A4 of the note: the mean of `endErr` on a block of m cells is at most K √m. The fourth moment
of a bin count is at most a constant times the square of its mean, and the maximum of m variables
is bounded by the sum of their squares. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m G k : ℕ} {D : ℝ}

/-! ### Fourth moments -/

theorem sampleMass_mem (X : Fin n → ℝ) (l r : ℝ) : sampleMass X l r ∈ Icc (0:ℝ) 1 := by
  rw [sampleMass_card]
  refine ⟨by positivity, div_le_one_of_le₀ ?_ n.cast_nonneg⟩
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem massErr_abs_le (hD : Dens f g) (X : Fin n → ℝ) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : |massErr f X l r| ≤ 1 := by
  have h1 := sampleMass_mem X l r
  have h2 := hD.mono hlr
  have h3 := (prim_zero (f := f)).symm.trans_le (hD.mono hl)
  have h4 := (hD.mono hr).trans_eq hD.prim_one
  unfold massErr
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- The fourth moment of the count error of one bin. The mass of the bin is arbitrary. -/
theorem mass4 : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 0 < n → ∀ l r : ℝ,
    0 ≤ l → l ≤ r → r ≤ 1 →
    Integrable (fun X : Fin n → ℝ => (n * massErr f X l r)^4) (iidLaw (densLaw f) n) ∧
    ∫ X, (n * massErr f X l r)^4 ∂iidLaw (densLaw f) n ≤
      M * (n * (prim f r - prim f l) + 1)^2 := by
  obtain ⟨M, hM, h⟩ := window_pairs
  refine ⟨16*M, by linarith, fun f g hD n hn l r hl hlr hr => ?_⟩
  have := hD.prob
  have hP : 0 ≤ prim f r - prim f l := sub_nonneg.2 (hD.mono hlr)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmeas : Measurable fun X : Fin n → ℝ => (n * massErr f X l r)^4 :=
    ((measurable_massErr_left f n l r).const_mul _).pow_const 4
  have hb (X : Fin n → ℝ) : (n * massErr f X l r)^4 ≤ (n:ℝ)^4 := by
    rw [mul_pow]
    have h1 : massErr f X l r ^ 4 ≤ 1 := by
      rw [← Even.pow_abs (by decide : Even 4)]
      exact pow_le_one₀ (abs_nonneg _) (massErr_abs_le hD X hl hlr hr)
    nlinarith [pow_pos hn' 4]
  have hi : Integrable (fun X : Fin n → ℝ => (n * massErr f X l r)^4) (iidLaw (densLaw f) n) :=
    Integrable.of_bound hmeas.aestronglyMeasurable ((n:ℝ)^4) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hb X)
  refine ⟨hi, ?_⟩
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    refine (integral_mono hi (integrable_const _) hb).trans ?_
    simp only [integral_const, probReal_univ, one_smul]
    push_cast
    nlinarith [sq_nonneg (prim f r - prim f l)]
  -- cut the bin into two halves of equal mass
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc hlr (prim_cont hD.cont).continuousOn
    (show (prim f l + prim f r)/2 ∈ Icc (prim f l) (prim f r) by constructor <;> linarith)
  have hF : prim f r - prim f l ≤ 1 := by
    linarith [(prim_zero (f := f)).symm.trans_le (hD.mono hl), (hD.mono hr).trans_eq hD.prim_one]
  obtain ⟨K₁, -, -, i1, e1, b1⟩ := h f g hD n h2 l c hl hc.1 (hc.2.trans hr) (by linarith)
  obtain ⟨K₂, -, -, i2, e2, b2⟩ := h f g hD n h2 c r (hl.trans hc.1) hc.2 hr (by linarith)
  have h3 : (∫ X, (n * massErr f X l r)^4 ∂iidLaw (densLaw f) n) ≤
      ∫ X, 8 * (K₁ X + K₂ X) ∂iidLaw (densLaw f) n := by
    refine integral_mono_ae hi ((i1.add i2).const_mul 8) ?_
    filter_upwards [b1, b2] with X h4 h5
    have h6 := h4 l c le_rfl hc.1 le_rfl
    have h7 := h5 c r le_rfl hc.2 le_rfl
    rw [← massErr_join (f := f) (X := X) hc.1 hc.2, mul_add]
    set u := (n:ℝ) * massErr f X l c
    set v := (n:ℝ) * massErr f X c r
    have h8 : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
    calc (u+v)^4 = ((u+v)^2)^2 := by ring
      _ ≤ (2*(u^2+v^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h8 2
      _ ≤ 8*(u^4+v^4) := by nlinarith [sq_nonneg (u^2-v^2)]
      _ ≤ _ := by linarith
  rw [integral_const_mul, integral_add i1 i2] at h3
  have h4 : ∀ P : ℝ, 0 ≤ P → P ≤ prim f r - prim f l →
      M * (n * P + 1)^2 ≤ M * (n * (prim f r - prim f l) + 1)^2 := fun P h0 h1 => by gcongr
  have h5 := h4 (prim f c - prim f l) (by linarith) (by linarith)
  have h6 := h4 (prim f r - prim f c) (by linarith) (by linarith)
  linarith

/-! ### One end -/

/-- Scaled squared count errors have bounded second moments, if a cell has mass at least 1/n. -/
theorem charge_sq : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (l r : ℝ), 0 < n →
    0 ≤ l → l < r → r ≤ 1 → 1 ≤ n * (r - l) →
    Integrable (fun X : Fin n → ℝ => (n * massErr f X l r ^ 2 / (r - l))^2)
      (iidLaw (densLaw f) n) ∧
    ∫ X, (n * massErr f X l r ^ 2 / (r - l))^2 ∂iidLaw (densLaw f) n ≤
      M * (3 + ∫ x in (0:ℝ)..1, g x ^ 2)^2 := by
  obtain ⟨M, hM, h⟩ := mass4
  refine ⟨M, hM, fun f g hD n l r hn hl hlr hr h1 => ?_⟩
  obtain ⟨hi, he⟩ := h f g hD n hn l r hl hlr.le hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.2 hlr
  have e (X : Fin n → ℝ) : (n * massErr f X l r ^ 2 / (r - l))^2 =
      ((n * (r-l))^2)⁻¹ * (n * massErr f X l r)^4 := by field_simp
  simp only [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, inv_mul_le_iff₀ (by positivity)]
  refine he.trans ?_
  have h2 := mul_le_mul_of_nonneg_left (dens_mass_le hD hl hlr.le hr) hn'.le
  have h3 : 0 ≤ n * (prim f r - prim f l) := mul_nonneg hn'.le (sub_nonneg.2 (hD.mono hlr.le))
  set E := ∫ x in (0:ℝ)..1, g x ^ 2
  have h4 : n * (prim f r - prim f l) + 1 ≤ (3+E) * (n * (r-l)) := by nlinarith
  calc _ ≤ M * ((3+E) * (n * (r-l)))^2 := by gcongr
    _ = _ := by ring

/-- The maximum of m nonnegative variables with bounded second moments. -/
theorem iSup_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 0 < m) {Y : Fin m → Ω → ℝ} {A : ℝ} (h0 : ∀ j w, 0 ≤ Y j w) (hY : ∀ j, Measurable (Y j))
    (hi : ∀ j, Integrable (fun w => Y j w ^ 2) P) (hA : ∀ j, ∫ w, Y j w ^ 2 ∂P ≤ A) :
    Integrable (fun w => ⨆ j, Y j w) P ∧ ∫ w, ⨆ j, Y j w ∂P ≤ (1 + A) * √m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.2 hm'
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hb (w : Ω) : ⨆ j, Y j w ≤ √m + (√m)⁻¹ * ∑ j, Y j w ^ 2 := by
    refine ciSup_le fun j => ?_
    have h1 : Y j w ^ 2 ≤ ∑ j, Y j w ^ 2 :=
      Finset.single_le_sum (f := fun j => Y j w ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : Y j w ≤ √m + (√m)⁻¹ * Y j w ^ 2 := by
      rw [inv_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ hs]
      nlinarith [sq_nonneg (Y j w - √m), h0 j w]
    exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity)))
  have hj : Integrable (fun w => √m + (√m)⁻¹ * ∑ j, Y j w ^ 2) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun j _ => hi j).const_mul _)
  have hint : Integrable (fun w => ⨆ j, Y j w) P :=
    hj.mono' (Measurable.iSup hY).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (Real.iSup_nonneg fun j => h0 j w)]; exact hb w)
  refine ⟨hint, (integral_mono hint hj hb).trans ?_⟩
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ => hi j).const_mul _),
    integral_const_mul, integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const, probReal_univ, one_smul]
  have h1 := Finset.sum_le_card_nsmul Finset.univ _ A fun j _ => hA j
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs.le)
  have h3 : (√m)⁻¹ * (m * A) = A * √m := by
    rw [inv_mul_eq_div, div_eq_iff hs.ne', mul_assoc, Real.mul_self_sqrt hm'.le, mul_comm]
  linarith

/-! ### Both ends -/

/-- Lemma A4 for a block that starts at any grid point. -/
theorem endErr_mean_at (hD : Dens f g) : ∃ K : ℝ, ∀ (n m G k : ℕ), 0 < m → 0 < G → G ≤ n →
    k + m ≤ G → Integrable (fun X : Fin n → ℝ => endErr f X ((k:ℝ)/G) (1/G) m)
      (iidLaw (densLaw f) n) ∧
    ∫ X, endErr f X ((k:ℝ)/G) (1/G) m ∂iidLaw (densLaw f) n ≤ K * √m := by
  obtain ⟨M, hM, h⟩ := charge_sq
  let A := M * (3 + ∫ x in (0:ℝ)..1, g x ^ 2)^2
  refine ⟨2 * (1 + A), fun n m G k hm hG hGn hk => ?_⟩
  have := hD.prob
  have hG' : (0:ℝ) < 1/G := by positivity
  have hn : 0 < n := hG.trans_le hGn
  have hcell : (1:ℝ) ≤ n * (1/G) := by
    rw [mul_one_div, one_le_div (by positivity)]; exact_mod_cast hGn
  have hlen (i j : ℕ) (hij : i < j) : (1:ℝ) ≤ n * (((j:ℝ) - i) * (1/G)) := by
    have : (1:ℝ) ≤ (j:ℝ) - i := by
      have : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    nlinarith
  have key (i j : ℕ) (hij : i < j) (hj : j ≤ m) := h f g hD n (pt ((k:ℝ)/G) (1/G) i)
    (pt ((k:ℝ)/G) (1/G) j) hn (pt_grid_mem hG (by omega)).1 (pt_strict _ hG' hij)
    (pt_grid_mem hG (by omega)).2 (by rw [pt_sub]; exact hlen i j hij)
  have hz (j : ℕ) : pt ((k:ℝ)/G) (1/G) (j+1) - (k:ℝ)/G = ((j:ℝ)+1) * (1/G) := by
    unfold pt; push_cast; ring
  have hmeas (l r c : ℝ) : Measurable fun X : Fin n → ℝ => n * massErr f X l r ^ 2 / c :=
    (((measurable_massErr_left f n l r).pow_const 2).const_mul _).div_const _
  obtain ⟨i1, e1⟩ := iSup_mean (P := iidLaw (densLaw f) n) hm (A := A)
    (Y := fun (j : Fin m) X => n * massErr f X ((k:ℝ)/G) (pt ((k:ℝ)/G) (1/G) (j+1)) ^ 2 /
      (((j:ℕ)+1) * (1/G))) (fun j X => by positivity) (fun j => hmeas _ _ _)
    (fun j => by
      simpa only [hz, pt_zero] using (key 0 (j+1) (Nat.succ_pos _) j.isLt).1)
    (fun j => by
      simpa only [hz, pt_zero] using (key 0 (j+1) (Nat.succ_pos _) j.isLt).2)
  obtain ⟨i2, e2⟩ := iSup_mean (P := iidLaw (densLaw f) n) hm (A := A)
    (Y := fun (i : Fin m) X => n * massErr f X (pt ((k:ℝ)/G) (1/G) i)
      (pt ((k:ℝ)/G) (1/G) m) ^ 2 / (((m:ℝ) - (i:ℕ)) * (1/G)))
    (fun i X => by
      have : (0:ℝ) ≤ m - (i:ℕ) := sub_nonneg.2 (by exact_mod_cast i.isLt.le)
      positivity) (fun i => hmeas _ _ _)
    (fun i => by simpa only [pt_sub] using (key i m i.isLt le_rfl).1)
    (fun i => by simpa only [pt_sub] using (key i m i.isLt le_rfl).2)
  unfold endErr
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2]
  linarith

/-- Lemma A4. -/
theorem endErr_mean (hD : Dens f g) : ∃ K : ℝ, ∀ (n m G J : ℕ), 0 < m → 0 < G → G ≤ n →
    (J+1) * m ≤ G → Integrable (fun X : Fin n → ℝ => endErr f X (J * (m / G)) (1 / G) m)
      (iidLaw (densLaw f) n) ∧
    ∫ X, endErr f X (J * (m / G)) (1 / G) m ∂iidLaw (densLaw f) n ≤ K * √m := by
  obtain ⟨K, h⟩ := endErr_mean_at hD
  refine ⟨K, fun n m G J hm hG hGn hJ => ?_⟩
  have e1 : (J:ℝ) * (m/G) = ((J*m:ℕ):ℝ)/G := by push_cast; ring
  rw [e1]
  exact h n m G (J*m) hm hG hGn (by linarith [add_mul J 1 m])

end OracleCount.GridGeneral

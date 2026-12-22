module

public import H1Counts.Charge
public import H1Counts.Local
public import Count.WindowMax

/-! A maximal inequality for the empirical process of a density on [0,1]: the squared count errors
of all intervals at once are at most M n in expectation, with a universal M. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x a t ε : ℝ}

/-- Observations before x minus their expected number. -/
def excess (f : ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ i, if X i < x then (1:ℝ) else 0) - n * prim f x

theorem excess_mass (hn : 0 < n) {l r : ℝ} (hlr : l ≤ r) :
    n * massErr f X l r = excess f X r - excess f X l := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [massErr, sampleMass_eq X hlr, leftCDF, leftCDF, excess, excess]
  field_simp; ring

/-- One half of the unit interval in probability time. -/
private theorem half_state (hinj : Function.Injective (times f X).2) (hε : 0 < ε)
    (hn : (n:ℝ)*(1/2) = 1/ε^2) (hx : prim f x ≤ a + 1/2) :
    preState ε (windowJumps a (1/2) (times f X)) ((prim f x - a)/(1/2)) =
      ε*((∑ i, if a < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0) -
        n*(prim f x - a)) := by
  have h1 : (∑ s ∈ windowJumps a (1/2) (times f X), if s < (prim f x - a)/(1/2) then (1:ℝ) else 0) =
      ∑ i, if a < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0 := by
    rw [windowJumps, ite_eq_left hinj, Finset.sum_image, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change (if prim f (X i) ∈ Ioc a (a+1/2) then
        (if (prim f (X i) - a)/(1/2) < (prim f x - a)/(1/2) then (1:ℝ) else 0) else 0) = _
      have h2 : (prim f (X i) - a)/(1/2) < (prim f x - a)/(1/2) ↔ prim f (X i) < prim f x := by
        constructor <;> intro h <;> linarith
      simp only [h2, mem_Ioc]
      by_cases h3 : a < prim f (X i) <;> by_cases h4 : prim f (X i) < prim f x
      · have : prim f (X i) ≤ a+1/2 := h4.le.trans hx
        rw [ite_eq_left ⟨h3, this⟩, ite_eq_left h4, ite_eq_left ⟨h3, h4⟩]
      all_goals simp [h3, h4]
    · intro i _ j _ hij
      refine hinj ?_
      have : (prim f (X i) - a)/(1/2) = (prim f (X j) - a)/(1/2) := hij
      change prim f (X i) = prim f (X j)
      linarith
  rw [preState, h1]
  have h2 : (n:ℝ) = 2/ε^2 := by linarith [show 2/ε^2 = 2*(1/ε^2) by ring]
  rw [h2]; field_simp

theorem sup_stat : ∃ M : ℝ, 0 < M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ,
    ∃ K : (Fin n → ℝ) → ℝ, Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M*n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → (n*massErr f X l r)^2 ≤ K X := by
  obtain ⟨M, hM, hmax⟩ := fixed_sample_max
  refine ⟨8*M+4, by positivity, fun f g hD n => ?_⟩
  have := hD.prob
  have hF01 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : prim f x ∈ Icc (0:ℝ) 1 := by
    have a1 := hD.mono h0; have a2 := hD.mono h1
    rw [prim_zero] at a1; rw [hD.prim_one] at a2; exact ⟨a1, a2⟩
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · refine ⟨fun _ => n, integrable_const _, ?_, Eventually.of_forall fun X l r hl hlr hr => ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · simp
      · have h1 : sampleMass X l r = 0 ∨ sampleMass X l r = 1 := by
          simp only [sampleMass, Finset.univ_unique, Finset.sum_singleton]
          split_ifs <;> simp
        have h2 := hF01 hl (hlr.trans hr)
        have h3 := hF01 (hl.trans hlr) hr
        have h4 := hD.mono hlr
        have h5 : |((1:ℕ):ℝ)*massErr f X l r| ≤ 1 := by
          rw [massErr, abs_le]; push_cast
          rcases h1 with h1 | h1 <;> rw [h1] <;> constructor <;> linarith [h2.1, h3.2]
        push_cast at h5 ⊢
        exact (sq_le_one_iff_abs_le_one _).mpr h5
  have hn : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  let ε := √(2/n)
  have hε : 0 < ε := by unfold ε; positivity
  have hε2 : ε^2 = 2/n := sq_sqrt (by positivity)
  have hε1 : ε ≤ 1 := by
    refine sqrt_le_one.mpr ?_
    rw [div_le_one (by linarith)]; exact hn'
  have hnb : (n:ℝ)*(1/2) = 1/ε^2 := by rw [hε2]; field_simp
  obtain ⟨K₁, m1, p1, i1, e1, b1⟩ := hmax n hn 0 (1/2) ε le_rfl (by norm_num) (by norm_num) le_rfl
    hε hε1 hnb
  obtain ⟨K₂, m2, p2, i2, e2, b2⟩ := hmax n hn (1/2) (1/2) ε (by norm_num) (by norm_num) (by norm_num)
    le_rfl hε hε1 hnb
  have hp := hD.recode_law n
  have hi (K : (Fin n → ℝ) → ℝ) (m : Measurable K) (i : Integrable K (iidLaw linearLaw n))
      (e : (∫ X, K X ∂iidLaw linearLaw n) ≤ M) : Integrable (K ∘ recode f) (iidLaw (densLaw f) n) ∧
        (∫ X, (K ∘ recode f) X ∂iidLaw (densLaw f) n) ≤ M := by
    refine ⟨hp.integrable_comp_of_integrable i, le_of_eq_of_le ?_ e⟩
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable m.aestronglyMeasurable]; rfl
  obtain ⟨j1, q1⟩ := hi K₁ m1 i1 e1
  obtain ⟨j2, q2⟩ := hi K₂ m2 i2 e2
  refine ⟨fun X => 4*n*((K₁ ∘ recode f) X + (K₂ ∘ recode f) X), (j1.add j2).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_add j1 j2]
    nlinarith
  have hhalf : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, prim f (X i) ≠ 1/2 := by
    refine ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae
        (p := fun x => prim f x ≠ 1/2) ?_
    have h3 : ∀ᵐ x ∂uniformTime, x ≠ 1/2 := ae_restrict_of_ae (Measure.ae_ne volume _)
    rw [← hD.map] at h3
    exact ae_of_ae_map (prim_cont hD.cont).measurable.aemeasurable h3
  filter_upwards [hp.quasiMeasurePreserving.ae b1, hp.quasiMeasurePreserving.ae b2, hD.reg n,
    hD.positive n, hhalf] with X h1 h2 hreg hpos hne
  rw [recode_times hreg] at h1 h2
  have hK1 := p1 (recode f X)
  have hK2 := p2 (recode f X)
  have key {x : ℝ} (h0 : 0 ≤ x) (hx1 : x ≤ 1) :
      (excess f X x)^2 ≤ n*(K₁ (recode f X) + K₂ (recode f X)) := by
    have hF := hF01 h0 hx1
    have hnε : (n:ℝ)*ε^2 = 2 := by rw [hε2]; field_simp
    have hlt (i : Fin n) : prim f (X i) < prim f x ↔ X i < x := hD.lt_iff' (hpos i)
    have conv {S K : ℝ} (h : (ε*S)^2 ≤ K) : S^2 ≤ n/2*K := by
      have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n/2)
      calc S^2 = (n*ε^2)/2*S^2 := by rw [hnε]; ring
        _ = n/2*(ε*S)^2 := by ring
        _ ≤ _ := this
    by_cases hx : prim f x ≤ 1/2
    · have a1 := h1 ((prim f x - 0)/(1/2)) ⟨by have := hF.1; positivity, by linarith⟩
      rw [half_state hreg.inj hε hnb (by linarith)] at a1
      have a2 := conv a1
      have a3 : (∑ i, if 0 < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0) =
          ∑ i, if X i < x then (1:ℝ) else 0 := Finset.sum_congr rfl fun i _ => by
        simp only [(hreg.tmem i).1, true_and, hlt]
      rw [a3, sub_zero] at a2
      refine a2.trans ?_
      nlinarith
    · push Not at hx
      obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc zero_le_one (prim_cont hD.cont).continuousOn
        (show (1/2:ℝ) ∈ Icc (prim f 0) (prim f 1) by rw [prim_zero, hD.prim_one]; norm_num)
      have a1 := h1 ((prim f y - 0)/(1/2)) (by rw [hy']; norm_num)
      rw [half_state hreg.inj hε hnb (by linarith)] at a1
      have a2 := h2 ((prim f x - 1/2)/(1/2)) ⟨by apply div_nonneg <;> linarith, by linarith [hF.2]⟩
      rw [half_state hreg.inj hε hnb (by linarith [hF.2])] at a2
      have c1 := conv a1
      have c2 := conv a2
      rw [hy'] at c1
      have a3 : (∑ i, if 0 < prim f (X i) ∧ prim f (X i) < 1/2 then (1:ℝ) else 0) +
          (∑ i, if 1/2 < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0) =
          ∑ i, if X i < x then (1:ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [(hreg.tmem i).1, true_and, ← hlt]
        rcases lt_or_gt_of_ne (hne i) with h | h
        · rw [ite_eq_left h, ite_eq_right (fun q => h.not_gt q.1), ite_eq_left (h.trans hx), add_zero]
        · rw [ite_eq_right h.not_gt, zero_add]
          by_cases h' : prim f (X i) < prim f x
          · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h']
          · rw [ite_eq_right (fun q => h' q.2), ite_eq_right h']
      have a4 : excess f X x = ((∑ i, if 0 < prim f (X i) ∧ prim f (X i) < 1/2 then (1:ℝ) else 0) -
          n*(1/2-0)) + ((∑ i, if 1/2 < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0) -
          n*(prim f x-1/2)) := by rw [excess, ← a3]; ring
      rw [a4]
      nlinarith [sq_nonneg (((∑ i, if 0 < prim f (X i) ∧ prim f (X i) < 1/2 then (1:ℝ) else 0) -
          n*(1/2-0)) - ((∑ i, if 1/2 < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0) -
          n*(prim f x-1/2)))]
  intro l r hl hlr hr
  rw [excess_mass hn hlr]
  have k1 := key hl (hlr.trans hr)
  have k2 := key (hl.trans hlr) hr
  change _ ≤ 4*n*(K₁ (recode f X) + K₂ (recode f X))
  nlinarith [sq_nonneg (excess f X r + excess f X l)]

end OracleCount

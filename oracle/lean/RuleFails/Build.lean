import RuleFails.Step

/-! # One density for all stages

The stages of `step` one after the other. The limit f is within 8^(-m)/7 of stage m, and it is so close in the mean that no
later stage undoes the lower bound of an earlier one. The sums of b(I)^(2/3) of the distance to stage m are at most
3 · 4^(-m). So f has condition (A). -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.RuleFails
open LocalMinimax RoughRisk LogNeeded

/-- **The density.** -/
theorem exists_hard {est : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hm : ∀ n, Measurable (uncurry (est n)))
    (he : ∀ n X x, 0 ≤ est n X x ∧ est n X x ≤ 2) :
    ∃ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ), Measurable f ∧ (∀ x, |f x - 1| ≤ 1/2) ∧ ∫ x, f x ∂unif = 1 ∧
      (∀ m, Stage m (g m)) ∧ (∀ m F, Family F → rough (fun x => f x - g m x) F ≤ 3*(1/4)^m) ∧
      ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ 0 < n ∧ ENNReal.ofReal k ≤ ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk (est n) f := by
  classical
  let St (k : ℕ) := {p : (ℝ → ℝ) × ℝ // Stage k p.1 ∧ 0 < p.2}
  have hs (k : ℕ) (p : St k) : ∃ q : St (k+1), q.1.2 ≤ p.1.2/2 ∧ (∀ x, |q.1.1 x - p.1.1 x| ≤ (1/8)^(k+1)) ∧
      ∫ x, |q.1.1 x - p.1.1 x| ∂unif ≤ p.1.2/2 ∧
      (∀ F, Family F → rough (fun x => q.1.1 x - p.1.1 x) F ≤ 9*(1/4)^(k+1)) ∧
      ∃ n : ℕ, k ≤ n ∧ 0 < n ∧ ∀ f, Measurable f → (∀ x, |f x - 1| ≤ 1/2) → ∫ x, |q.1.1 x - f x| ∂unif ≤ q.1.2 →
        ENNReal.ofReal k ≤ ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk (est n) f := by
    obtain ⟨g', δ', h1, h2, h3⟩ := step hm he p.2.1 p.2.2
    exact ⟨⟨(g', δ'), h1, h2⟩, h3⟩
  choose next hnext using hs
  let s : ∀ k, St k := fun k => Nat.rec (⟨(fun _ => 1, 1), stage_zero, one_pos⟩ : St 0) next k
  let g : ℕ → ℝ → ℝ := fun k => (s k).1.1
  let δ : ℕ → ℝ := fun k => (s k).1.2
  have hS (k) : Stage k (g k) := (s k).2.1
  have hδ (k) : 0 < δ k := (s k).2.2
  have H (k) := hnext k (s k)
  have h1 (k) : δ (k+1) ≤ δ k / 2 := (H k).1
  have h2 (k x) : |g (k+1) x - g k x| ≤ (1/8)^(k+1) := (H k).2.1 x
  have h3 (k) : ∫ x, |g (k+1) x - g k x| ∂unif ≤ δ k / 2 := (H k).2.2.1
  have h4 (k F) (hF : Family F) : rough (fun x => g (k+1) x - g k x) F ≤ 9*(1/4)^(k+1) := (H k).2.2.2.1 F hF
  have h5 (k) : ∃ n : ℕ, k ≤ n ∧ 0 < n ∧ ∀ f, Measurable f → (∀ x, |f x - 1| ≤ 1/2) →
      ∫ x, |g (k+1) x - f x| ∂unif ≤ δ (k+1) →
        ENNReal.ofReal k ≤ ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk (est n) f := (H k).2.2.2.2
  clear_value s
  have hB (k) : Bdd (g k) := (hS k).bdd
  have bi {u : ℝ → ℝ} (hu : Bdd u) : Integrable u unif :=
    let ⟨_, hC⟩ := hu.2
    (integrable_const _).mono' hu.1.aestronglyMeasurable (ae_of_all _ hC)
  have ba {u : ℝ → ℝ} (hu : Bdd u) : Integrable (fun x => |u x|) unif := (bi hu).abs
  -- the limit
  have hd (x : ℝ) (k : ℕ) : dist (g k x) (g (k+1) x) ≤ 1/8 * (1/8)^k := by
    rw [dist_comm, Real.dist_eq]; exact (h2 k x).trans_eq (by rw [pow_succ]; ring)
  have hc (x : ℝ) : ∃ y, Tendsto (fun k => g k x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) (hd x))
  choose f hf using hc
  have near (m : ℕ) (x : ℝ) : |f x - g m x| ≤ (1/8)^m := by
    have := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (hd x) (hf x) m
    rw [dist_comm, Real.dist_eq] at this
    refine this.trans ?_
    have : (0:ℝ) < (1/8)^m := by positivity
    rw [div_le_iff₀ (by norm_num)]; linarith
  have fm : Measurable f := measurable_of_tendsto_metrizable (fun k => (hS k).meas) (tendsto_pi_nhds.mpr hf)
  have f1 (x) : |f x - 1| ≤ 1/2 := le_of_tendsto ((hf x).sub_const 1).abs (Eventually.of_forall fun k =>
    ((hS k).near x).trans (by have : (0:ℝ) < (1/8)^k := by positivity
                              linarith))
  have fB : Bdd f := ⟨fm, 2, fun x => by
    have := abs_le.mp (f1 x)
    rw [abs_le]; constructor <;> linarith⟩
  have p8 : Tendsto (fun k : ℕ => (1/8:ℝ)^k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have p4 : Tendsto (fun k : ℕ => (1/4:ℝ)^k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have shift {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) (m : ℕ) : Tendsto (fun j => u (m+j)) atTop (𝓝 0) := by
    simpa only [add_comm m] using (tendsto_add_atTop_iff_nat m).mpr h
  have far (m : ℕ) : ∫ x, |f x - g m x| ∂unif ≤ (1/8)^m := by
    refine (integral_mono (ba (fB.sub (hB m))) (integrable_const _) (near m)).trans ?_
    simp
  refine ⟨f, g, fm, f1, ?_, hS, fun m F hF => ?_, fun k => ?_⟩
  · -- the mass
    have h (m : ℕ) : |(∫ x, f x ∂unif) - 1| ≤ (1/8)^m := by
      have e : (∫ x, f x ∂unif) - 1 = ∫ x, (f x - g m x) ∂unif := by rw [integral_sub (bi fB) (bi (hB m)), (hS m).mass]
      rw [e]
      exact (abs_integral_le_integral_abs).trans (far m)
    have := ge_of_tendsto p8 (Eventually.of_forall h)
    linarith [abs_eq_zero.mp (le_antisymm this (abs_nonneg _))]
  · -- the roughness
    have h (j : ℕ) : rough (fun x => g (m+j) x - g m x) F ≤ 3*(1/4)^m - 3*(1/4)^(m+j) := by
      induction j with
      | zero => simpa using rough_near (bdd_const 0) hF (b := 0) (c := 0) (by simp)
      | succ j ih =>
        have e : (fun x => g (m+(j+1)) x - g m x) = fun x => (g (m+j+1) x - g (m+j) x) + (g (m+j) x - g m x) :=
          funext fun x => by rw [← add_assoc]; ring
        rw [e]
        have := rough_add ((hB (m+j+1)).sub (hB (m+j))) ((hB (m+j)).sub (hB m)) hF
        have h6 := h4 (m+j) F hF
        have h7 : (1/4:ℝ)^(m+j) = 4*(1/4)^(m+j+1) := by rw [pow_succ]; ring
        rw [← add_assoc]
        linarith
    have h' (j : ℕ) : rough (fun x => f x - g m x) F ≤ 3*(1/4)^m + F.card * (1/4)^(m+j) := by
      have e : (fun x => f x - g m x) = fun x => (g (m+j) x - g m x) + (f x - g (m+j) x) := funext fun x => by ring
      rw [e]
      have a1 := rough_add ((hB (m+j)).sub (hB m)) (fB.sub (hB (m+j))) hF
      have a2 := rough_near (fB.sub (hB (m+j))) hF (b := (1/8)^(m+j)) (c := 0) (by simpa using near (m+j))
      have a3 : ((((1/8:ℝ)^(m+j))^2)^(1/3:ℝ)) = (1/4)^(m+j) := by
        rw [pow_right_comm, show ((1/8:ℝ)^2) = (1/4)^3 by norm_num, pow_right_comm, ← Real.rpow_natCast_mul (by positivity)]
        norm_num
      rw [a3] at a2
      have : (0:ℝ) < (1/4)^(m+j) := by positivity
      linarith [h j]
    have l := ((shift p4 m).const_mul (F.card:ℝ)).const_add (3*(1/4:ℝ)^m)
    rw [mul_zero, add_zero] at l
    exact ge_of_tendsto l (Eventually.of_forall h')
  · -- the lower bounds
    obtain ⟨n, n1, n2, h⟩ := h5 k
    refine ⟨n, n1, n2, h f fm f1 ?_⟩
    have h (m j : ℕ) : ∫ x, |g m x - g (m+j) x| ∂unif ≤ δ m - δ (m+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have a1 : ∫ x, |g m x - g (m+j+1) x| ∂unif ≤ ∫ x, (|g (m+j+1) x - g (m+j) x| + |g m x - g (m+j) x|) ∂unif :=
          integral_mono (ba ((hB m).sub (hB _))) ((ba ((hB _).sub (hB _))).add (ba ((hB m).sub (hB _)))) fun x => by
            dsimp only
            rw [abs_sub_comm (g (m+j+1) x)]
            exact (abs_sub_le _ (g (m+j) x) _).trans_eq (add_comm _ _)
        rw [integral_add (ba ((hB _).sub (hB _))) (ba ((hB m).sub (hB _)))] at a1
        have := h3 (m+j)
        have := h1 (m+j)
        rw [← add_assoc]
        linarith
    have h' (j : ℕ) : ∫ x, |g (k+1) x - f x| ∂unif ≤ δ (k+1) + (1/8)^(k+1+j) := by
      have a1 : ∫ x, |g (k+1) x - f x| ∂unif ≤ ∫ x, (|g (k+1) x - g (k+1+j) x| + |f x - g (k+1+j) x|) ∂unif :=
        integral_mono (ba ((hB _).sub fB)) ((ba ((hB _).sub (hB _))).add (ba (fB.sub (hB _)))) fun x => by
          dsimp only
          rw [abs_sub_comm (f x)]
          exact abs_sub_le _ _ _
      rw [integral_add (ba ((hB _).sub (hB _))) (ba (fB.sub (hB _)))] at a1
      linarith [h (k+1) j, far (k+1+j), hδ (k+1+j)]
    have l := (shift p8 (k+1)).const_add (δ (k+1))
    rw [add_zero] at l
    exact ge_of_tendsto l (Eventually.of_forall h')

end OracleCount.RuleFails

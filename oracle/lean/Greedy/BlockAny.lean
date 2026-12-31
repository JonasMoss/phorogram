import Greedy.BlockPick

/-!
# Any block

All cases together: a steep chord, a small slope, a flat chord, and blocks where the line or the chord is
not close to f (`block_env`). For the last kind the weight p enters the bound.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval Topology
noncomputable section
namespace GreedyBlock

open GreedyStuck GreedyStarts

/-- The hypotheses on the constants of the mesh. -/
structure Mesh (d₀ ε : ℝ) (T₀ m : ℕ) : Prop where
  d_pos : 0 < d₀
  T_pos : 0 < T₀
  m_pos : 0 < m
  ε_pos : 0 < ε
  ε_le : ε ≤ 1/3
  d_le : d₀ ≤ ε*T₀/(2*m)

theorem block_env : ∃ A : ℝ, 0 < A ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (v θ d₀ ε : ℝ) (T₀ m : ℕ), 1 ≤ v →
    (∀ x ∈ Icc (0:ℝ) 1, f x ≤ v) → 0 < θ → Mesh d₀ ε T₀ m →
    ∃ A₀ H τ : ℝ, ∃ K₀ : ℕ, 1 ≤ A₀ ∧ 0 ≤ H ∧ 0 < τ ∧ ∀ᶠ n : ℕ in atTop, ∀ (P Q p : ℝ) (js : List ℕ)
      (a β : (Fin n → ℝ) → ℝ), 1 ∈ js → 0 ≤ P → P < Q → Q ≤ 1 →
      (∀ j ∈ js, 0 < j ∧ A₀*j ≤ (Q-P)*(n:ℝ)^(1/3:ℝ)) → K₀ ≤ GreedyFew.oddCount js →
      (iidLaw (densLaw f) n).real {X | ¬Close f P Q (τ/n) (a X) (β X)} ≤ p →
      ((Q-P)^2*(∫ x in P..Q, (g x - chord f P Q)^2) ≤ τ/n ∨ p = 1) →
      ∃ Js : Finset ℕ, (∀ J ∈ Js, J < SharpRisk.blocks T₀ n ∧ P ≤ (J:ℝ)/SharpRisk.blocks T₀ n ∧
        ((J:ℝ)+1)/SharpRisk.blocks T₀ n ≤ Q) ∧
      ∃ c : (Fin n → ℝ) → ℝ, Integrable c (iidLaw (densLaw f) n) ∧ (∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ c X) ∧
        n*∫ X, c X ∂iidLaw (densLaw f) n ≤
          ∑ J ∈ Js, meshCost A f g n (SharpRisk.blocks T₀ n) m (d₀/(n:ℝ)^(1/3:ℝ)) ε J +
            (1+(chord f P Q)^2)*(θ*((Q-P)*(n:ℝ)^(1/3:ℝ))+H) + n*(Q-P)^2*(∫ x in P..Q, g x^2)*p ∧
        Serves f n P Q js a β c := by
  obtain ⟨A, hA, HS⟩ := sharp_env
  obtain ⟨C1, hC1, H1⟩ := flat_env
  obtain ⟨C2, hC2, H2⟩ := crude_env
  obtain ⟨C3, hC3, H3⟩ := mixed
  refine ⟨A, hA, fun f g hD v θ d₀ ε T₀ m hv1 hv hθ hM => ?_⟩
  have hv0 : 0 < v := by linarith
  obtain ⟨k, k0, k1, k2⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ C2*v*k^2 ≤ θ := by
    have h : Tendsto (fun k : ℝ => C2*v*k^2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun k : ℝ => C2*v*k^2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨k, h1, h2, h3⟩ := ((h.eventually_le_const hθ).and ((eventually_mem_nhdsWithin).and
      ((eventually_le_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨k, h2, h3, h1⟩
  obtain ⟨A₀, H, τ, K₀, a1, a2, a3, hn⟩ := HS f g hD v (2*k^3) θ d₀ ε T₀ m hv1 (by positivity) hθ hM.d_pos hM.T_pos
    hM.m_pos hM.ε_pos hM.ε_le hM.d_le
  refine ⟨A₀, H+C1*v+C3*v, min τ (v/3276800), K₀, a1, by positivity, lt_min a3 (by positivity), ?_⟩
  filter_upwards [hn, eventually_ge_atTop 2] with n hn hn2 P Q p js a β h1 hP hPQ hQ hjs hK hp hreg
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  have hT3 : T^3 = n := cube_root
  set W := (Q-P)*T with hW
  have hW1 : 1 ≤ W := by
    have h2 := (hjs 1 h1).2
    rw [Nat.cast_one, mul_one] at h2; exact a1.trans h2
  have hvD : ∀ x ∈ Icc P Q, f x ≤ v := fun x hx => hv x ⟨hP.trans hx.1, hx.2.trans hQ⟩
  have hnv : 1 ≤ n*v*(Q-P) := by
    have hTge : 1 ≤ T := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    calc (1:ℝ) = 1*1*1 := by norm_num
      _ ≤ T^2*v*W := by gcongr; exact one_le_pow₀ hTge
      _ = _ := by rw [← hT3, hW]; ring
  set t := min τ (v/3276800)/n with ht
  have hnt : n*t = min τ (v/3276800) := by rw [ht]; field_simp
  have hnt1 : 3276800*(n*t) ≤ v := by rw [hnt]; have := min_le_right τ (v/3276800); linarith
  set q := (chord f P Q)^2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have hrest : 0 ≤ (1+q)*(θ*W+H) := by positivity
  have hCv : ∀ C : ℝ, 0 ≤ C → C*v ≤ (1+q)*(C*v) := fun C hC => by
    have : 0 ≤ q*(C*v) := by positivity
    linarith
  have hC3v := hCv C3 hC3
  have hC1v := hCv C1 hC1
  have e1 : (1+q)*(θ*W+(H+C1*v+C3*v)) = (1+q)*(θ*W+H)+(1+q)*(C1*v)+(1+q)*(C3*v) := by ring
  have hC1v0 : 0 ≤ (1+q)*(C1*v) := by positivity
  have fin := fun c c1 c2 Ok c4 hp => H3 f g hD n hn2 P Q v p js hP hPQ hQ hvD hnv Ok a β c c1 c2 c4 hp
  rcases hreg with hr | rfl
  swap
  · obtain ⟨c', d1, d2, d3, d4⟩ := fin 0 (integrable_zero _ _ _) (Filter.Eventually.of_forall fun _ => le_rfl)
      (fun _ _ => False) (Filter.Eventually.of_forall fun _ _ _ h => h.elim) measureReal_le_one
    refine ⟨∅, by simp, c', d1, d2, d3.trans ?_, d4⟩
    rw [e1, Finset.sum_empty]
    simp only [Pi.zero_apply, integral_zero, mul_zero]
    linarith
  -- the line is close on most samples, and so is the chord
  rcases le_or_gt (n*q*(Q-P)^3) (4*v) with hflat | hsteep
  · obtain ⟨c, c1, c2, c3, c4⟩ := H1 f g hD n hn2 P Q v t js hP hPQ hQ hvD hnv hflat hnt1 hr
    obtain ⟨c', d1, d2, d3, d4⟩ := fin c c2 (Filter.Eventually.of_forall c1) _ c4 hp
    refine ⟨∅, by simp, c', d1, d2, d3.trans ?_, d4⟩
    rw [e1, Finset.sum_empty]; linarith
  rcases le_or_gt |chord f P Q| (2*k^3) with hsmall | hbig
  · obtain ⟨c, c1, c2, c3, c4⟩ := H2 f g hD n hn2 P Q v t k T js h1 hP hPQ hQ hvD hv1 hT0 hT3 k0 k1 hsteep.le hsmall hnt1 hr
    obtain ⟨c', d1, d2, d3, d4⟩ := fin c c2 (Filter.Eventually.of_forall c1) _ c4 hp
    refine ⟨∅, by simp, c', d1, d2, d3.trans ?_, d4⟩
    have h2 : C2*v*(k^2*W) ≤ (1+q)*(θ*W+H) := by
      have h3 : C2*v*(k^2*W) ≤ θ*W := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right k2 (by positivity)
      have h4 : 0 ≤ q*(θ*W+H) := by positivity
      linarith
    rw [e1, Finset.sum_empty]; linarith
  · obtain ⟨Js, J1, c, c1, c2, c3, c4⟩ := hn P Q t js h1 hP hPQ hQ hvD hjs hK hbig.le hsteep.le
      (by rw [hnt]; exact min_le_left _ _) hr
    obtain ⟨c', d1, d2, d3, d4⟩ := fin c c1 c2 _ c4 hp
    refine ⟨Js, J1, c', d1, d2, d3.trans ?_, d4⟩
    rw [e1]; linarith

end GreedyBlock

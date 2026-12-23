module

public import PhiFinite.EndsMean
import Mathlib.Tactic

/-! # The two ends of [0,1]

9.4 of `oracle/notes/phi-law-finite.md`, from the statements on the rounding, which are hypotheses
here. If a small share θ of the windows changes, then the mean cost changes by at most ε√δ per unit
length. The bound holds for all θ ≤ θ₀. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

theorem ends_core
    (mass : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → 1 ≤ δ*M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g)
          fun i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) ∂gaussLaw ≤
            ENNReal.ofReal (K/e * (δ*M)))
    (main : ∃ K : ℝ, 0 < K ∧ ∀ (δ e x : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j : ℕ), 0 < δ →
      0 < e → e ≤ 1 → 0 < x → x ≤ 1 → Site b → Next (pts (finCost δ e b g) M) i p →
        Next (pts (finCost δ e b g) M) p j →
          moveMain δ g i p j ≤ K/√e * √δ * (δ * ((j:ℝ) - i) * (1/x + x * (1 + g (p-1)^4))))
    (rest : ∃ K : ℝ, 0 < K ∧ ∀ (δ e : ℝ) (M : ℕ) (b g : ℕ → ℝ), 0 < δ → 0 < e → e ≤ 1 →
      Site b → knotSum (pts (finCost δ e b g) M) (moveRest δ g) ≤
        K * δ * (δ*M + opt (finCost δ e b g) M))
    (round : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ Kₑ : ℝ, 0 < Kₑ ∧
      ∀ (δ : ℝ) (M : ℕ) (S A : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ 1 → Even M → (∀ k ∈ S, Odd k) →
        (∀ k ∈ A, Odd k) → cost δ e (S ∪ A) M g ≤ cost δ e S M g +
          knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
            if p ∈ A then K * moveMain δ g i p j + Kₑ * moveRest δ g i p j else 0))
    (bad : ∀ e ζ : ℝ, 0 < e → e ≤ 1 → 0 < ζ →
      ∃ ρ σ U Y δ₀ L : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 < U ∧ 0 < Y ∧ 0 < δ₀ ∧ 1 ≤ L ∧
      ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → L ≤ δ*M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
          if GoodKnot δ ρ σ U Y g i p j then 0 else moveMain δ g i p j)) ∂gaussLaw ≤
            ENNReal.ofReal (ζ * √δ * (δ*M)))
    (count : ∀ e ρ σ Y : ℝ, 0 < e → e ≤ 1 → 0 < ρ → 0 < σ → 0 < Y →
      ∃ K δ₀ : ℝ, 0 < K ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ) (A : Finset ℕ) (U : ℝ), 0 < δ →
        δ ≤ δ₀ → Even M → (∀ k ∈ S, Odd k) →
          ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
            if p ∈ A ∧ GoodKnot δ ρ σ U Y g i p j then 1 else 0)) ∂gaussLaw ≤
              ENNReal.ofReal (K * δ * A.card))
    : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ θ₀ δ₀ L : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (θ δ : ℝ) (N m : ℕ), 0 < θ → θ ≤ θ₀ →
      0 < δ → δ ≤ δ₀ → 0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ) F ≤ ε * √δ * (δ*(N*m : ℕ)) := by
  classical
  obtain ⟨Kμ, hKμ, mass⟩ := mass
  obtain ⟨K₁, hK₁, main⟩ := main
  obtain ⟨Kᵣ, hKᵣ, rest⟩ := rest
  obtain ⟨K, hK, round⟩ := round
  intro e ε he he1 hε
  obtain ⟨Kₑ, hKₑ, round⟩ := round e he he1
  obtain ⟨δ₁, hδ₁, mass⟩ := mass e he he1
  obtain ⟨ρ, σ, U, Y, δ₂, L, hρ, hσ, hU, hY, hδ₂, hL, bad⟩ := bad e (ε/(4*K)) he he1 (by positivity)
  obtain ⟨Kg, δ₃, hKg, hδ₃, count⟩ := count e ρ σ Y he he1 hρ hσ hY
  have hse : 0 < √e := Real.sqrt_pos.2 he
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = K * (K₁/√e) * (Kμ/e) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨x, hx⟩ : ∃ x, x = min 1 (ε/(4*c₁)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := hx ▸ min_le_left _ _
  have hx2 : c₁ * x ≤ ε/4 := by
    calc _ ≤ c₁ * (ε/(4*c₁)) := by gcongr; exact hx ▸ min_le_right _ _
      _ = ε/4 := by field_simp
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = Kₑ * Kᵣ * 5 := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = K * (K₁/√e) * (Y/x) * Kg := ⟨_, rfl⟩
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  refine ⟨min (1/2) (min (ε/(4*c₁)) (ε/(4*c₃))), min (1/8) (min ((ε/(4*c₂))^2)
    (min δ₁ (min δ₂ δ₃))), L, by positivity, min_le_left _ _, by positivity, hL,
    fun θ δ N m hθ hθ0 hδ hδ0 hN hNe hl => ?_⟩
  have t1 : θ ≤ 1/2 := hθ0.trans (min_le_left _ _)
  have t2 : c₁ * θ ≤ ε/4 := by
    calc _ ≤ c₁ * (ε/(4*c₁)) := by
          gcongr; exact hθ0.trans ((min_le_right _ _).trans (min_le_left _ _))
      _ = ε/4 := by field_simp
  have t3 : c₃ * θ ≤ ε/4 := by
    calc _ ≤ c₃ * (ε/(4*c₃)) := by
          gcongr; exact hθ0.trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = ε/4 := by field_simp
  have d1 : δ ≤ 1/8 := hδ0.trans (min_le_left _ _)
  have d2 : δ ≤ (ε/(4*c₂))^2 := hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d3 := hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have d4 : δ ≤ δ₁ := d3.trans (min_le_left _ _)
  have d5 : δ ≤ δ₂ := d3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d6 : δ ≤ δ₃ := d3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := by linarith
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have t4 : c₂ * √δ ≤ ε/4 := by
    calc _ ≤ c₂ * (ε/(4*c₂)) := by gcongr; exact (Real.sqrt_le_left (by positivity)).2 d2
      _ = ε/4 := by field_simp
  set M := N*m with hM
  have hMe : Even M := hNe.mul_right m
  set l := δ*(M:ℝ) with hlM
  have hl1 : 1 ≤ l := hL.trans hl
  have hl0 : 0 < l := by linarith
  have hlN : l = δ*(N*(m:ℝ)) := by rw [hlM, hM]; push_cast; ring
  set C := K₁/√e * √δ with hC
  have hC0 : 0 < C := by positivity
  have odd (T : Finset ℕ) : ∀ k ∈ odds N T, Odd k := fun k hk => hk.1
  -- the means for one set of windows
  have mCost (T : Finset ℕ) : MeanLe (cost δ e (odds N T) M) (4*l) :=
    cost_integrable hδ d1 he he1 (odd T) hMe hl1
  have mMass (T : Finset ℕ) : MeanLe
      (fun g => knotSum (chain δ e (odds N T) M g) (massAt δ g)) (Kμ/e*l) :=
    integral_of_lintegral
      (knotSum_chain_measurable δ e (odds N T) M fun i p j => massAt_measurable δ i p j)
      (fun g => knotSum_nonneg fun i p j h1 h2 => massAt_nonneg hδ g h1.2.2.1 h2.2.2.1)
      (by positivity) (mass δ M (odds N T) hδ d4 hMe hl1 (odd T))
  have mBad (T : Finset ℕ) : MeanLe
      (fun g => knotSum (chain δ e (odds N T) M g) (badAt δ ρ σ U Y g)) (ε/(4*K)*√δ*l) := by
    refine integral_of_lintegral (knotSum_chain_measurable δ e (odds N T) M fun i p j =>
        Measurable.ite (goodKnot_measurable δ ρ σ U Y i p j) measurable_const
          (moveMain_measurable δ i p j))
      (fun g => knotSum_nonneg fun i p j h1 h2 => ?_)
      (by positivity) (bad δ M (odds N T) hδ d5 hMe hl (odd T))
    unfold badAt
    split_ifs
    exacts [le_rfl, moveMain_nonneg hδ g h1.2.2.1 h2.2.2.1]
  have mGood (T : Finset ℕ) (A : Finset ℕ) : MeanLe
      (fun g => knotSum (chain δ e (odds N T) M g) (goodAt δ ρ σ U Y A g)) (Kg*δ*A.card) := by
    refine integral_of_lintegral (knotSum_chain_measurable δ e (odds N T) M fun i p j =>
        Measurable.ite ((MeasurableSet.const (p ∈ A)).inter (goodKnot_measurable δ ρ σ U Y i p j))
          measurable_const measurable_const)
      (fun g => knotSum_nonneg fun i p j h1 h2 => ?_)
      (by positivity) (count δ M (odds N T) A U hδ d6 hMe (odd T))
    unfold goodAt
    split_ifs
    exacts [zero_le_one, le_rfl]
  -- the rest and the main terms on one path
  have hRest (T : Finset ℕ) (g : ℕ → ℝ) : knotSum (chain δ e (odds N T) M g) (moveRest δ g) ≤
      Kᵣ*δ*(l + cost δ e (odds N T) M g) :=
    rest δ e M _ g hδ he he1 (wall_site hδ he (odd T) M g)
  have hMain (T : Finset ℕ) (g : ℕ → ℝ) {y : ℝ} (h1 : 0 < y) (h2 : y ≤ 1) (i p j : ℕ)
      (h3 : Next (chain δ e (odds N T) M g) i p) (h4 : Next (chain δ e (odds N T) M g) p j) :
      moveMain δ g i p j ≤ C * (δ * ((j:ℝ) - i) * (1/y + y * (1 + g (p-1)^4))) :=
    main δ e y M _ g i p j hδ he he1 h1 h2 (wall_site hδ he (odd T) M g) h3 h4
  have hRound (T : Finset ℕ) (g : ℕ → ℝ) (A : Set ℕ) (hA : ∀ k ∈ A, Odd k) :
      cost δ e (odds N T ∪ A) M g ≤ cost δ e (odds N T) M g +
        knotSum (chain δ e (odds N T) M g) (roundCost δ K Kₑ A g) :=
    round δ M (odds N T) A g hδ hδ1 hMe (odd T) hA
  have hRestSize : Kₑ*(Kᵣ*δ*(l + 4*l)) ≤ ε/4*√δ*l := by
    have h1 : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
    calc Kₑ*(Kᵣ*δ*(l + 4*l)) = Kₑ*(Kᵣ*(√δ*√δ)*(l + 4*l)) := by rw [h1]
      _ = c₂*√δ*√δ*l := by rw [hc₂]; ring
      _ ≤ _ := by gcongr
  intro F
  constructor
  · -- the first end
    obtain ⟨w1, w2⟩ := winMean_paths m θ fun T => (mCost T).1
    have h1 : MeanLe (fun g => cost δ e (odds N ∅) M g + (θ*K*C*2 *
        knotSum (chain δ e (odds N ∅) M g) (massAt δ g) +
          Kₑ*(Kᵣ*δ*(l + cost δ e (odds N ∅) M g)))) (F ∅ + (θ*K*C*2*(Kμ/e*l) +
            Kₑ*(Kᵣ*δ*(l + 4*l)))) :=
      MeanLe.add ⟨(mCost ∅).1, le_rfl⟩ (((mMass ∅).mul (by positivity)).add
        ((((MeanLe.const l).add (mCost ∅)).mul (by positivity)).mul hKₑ.le))
    have h2 := h1.bound w2 fun g => by
      refine (path_first hδ hN hK.le hKₑ.le hθ.le (by linarith) (hRound ∅ g)).trans ?_
      have h3 : knotSum (chain δ e (odds N ∅) M g) (moveMain δ g) ≤
          C*2 * knotSum (chain δ e (odds N ∅) M g) (massAt δ g) := by
        rw [← knotSum_mul]
        refine knotSum_le fun i p j a1 a2 => (hMain ∅ g one_pos le_rfl i p j a1 a2).trans ?_
        have a3 := len_pos (a1.2.2.1.trans a2.2.2.1)
        rw [massAt, mul_assoc C]
        refine mul_le_mul_of_nonneg_left ?_ hC0.le
        have a4 : 1/1 + 1*(1 + g (p-1)^4) ≤ 2*(1 + g (p-1)^4) := by
          have : 0 ≤ g (p-1)^4 := by positivity
          linarith
        calc _ ≤ δ * ((j:ℝ) - i) * (2*(1 + g (p-1)^4)) := by gcongr
          _ = _ := by ring
      have h4 := hRest ∅ g
      calc _ ≤ cost δ e (odds N ∅) M g + (θ*(K*(C*2 *
              knotSum (chain δ e (odds N ∅) M g) (massAt δ g))) +
                Kₑ*(Kᵣ*δ*(l + cost δ e (odds N ∅) M g))) := by gcongr
        _ = _ := by ring
    have h5 : winMean m θ F ≤ F ∅ + (θ*K*C*2*(Kμ/e*l) + Kₑ*(Kᵣ*δ*(l + 4*l))) := w1.le.trans h2
    have h6 : θ*K*C*2*(Kμ/e*l) ≤ ε/2*√δ*l := by
      calc _ = 2*(c₁*θ)*√δ*l := by rw [hc₁, hC]; ring
        _ ≤ 2*(ε/4)*√δ*l := by gcongr
        _ = _ := by ring
    have h7 : 0 ≤ ε*√δ*l := by positivity
    linarith
  · -- the second end
    have h1 (T : Finset ℕ) (hT : T ⊆ Finset.range m) : F (Finset.range m) ≤ F T +
        (3*(ε/4)*√δ*l + K*C*(Y/x)*Kg*δ*N * ((Finset.range m \ T).card : ℝ)) := by
      have h2 : MeanLe (fun g => cost δ e (odds N T) M g +
          (K * knotSum (chain δ e (odds N T) M g) (badAt δ ρ σ U Y g) + (K*C*(Y/x) *
            knotSum (chain δ e (odds N T) M g) (goodAt δ ρ σ U Y (restPts N m T) g) +
              (K*C*x * knotSum (chain δ e (odds N T) M g) (massAt δ g) +
                Kₑ*(Kᵣ*δ*(l + cost δ e (odds N T) M g)))))) (F T + (K*(ε/(4*K)*√δ*l) +
          (K*C*(Y/x)*(Kg*δ*(restPts N m T).card) + (K*C*x*(Kμ/e*l) + Kₑ*(Kᵣ*δ*(l + 4*l)))))) :=
        MeanLe.add ⟨(mCost T).1, le_rfl⟩ (((mBad T).mul hK.le).add
          (((mGood T _).mul (by positivity)).add (((mMass T).mul (by positivity)).add
            ((((MeanLe.const l).add (mCost T)).mul (by positivity)).mul hKₑ.le))))
      have h3 : F (Finset.range m) ≤ _ := h2.bound (mCost (Finset.range m)).1 fun g => by
        refine (path_second (ρ := ρ) (σ := σ) (U := U) (Y := Y) hδ hN hK.le hKₑ.le hC0.le hx0 hT
          (hRound T g) (hMain T g hx0 hx1)).trans ?_
        have h4 := hRest T g
        gcongr
      have h5 : K*(ε/(4*K)*√δ*l) = ε/4*√δ*l := by field_simp
      have h6 : K*C*x*(Kμ/e*l) ≤ ε/4*√δ*l := by
        calc _ = (c₁*x)*√δ*l := by rw [hc₁, hC]; ring
          _ ≤ _ := by gcongr
      have h7 : K*C*(Y/x)*(Kg*δ*(restPts N m T).card) ≤
          K*C*(Y/x)*Kg*δ*N * ((Finset.range m \ T).card : ℝ) := by
        have h8 : ((restPts N m T).card : ℝ) ≤ (Finset.range m \ T).card * N := by
          exact_mod_cast restPts_card N m T
        calc _ ≤ K*C*(Y/x)*(Kg*δ*((Finset.range m \ T).card * N)) := by gcongr
          _ = _ := by ring
      linarith
    have h2 := winMean_mono (θ := 1-θ) (by linarith) (by linarith) h1
    rw [winMean_const, winMean_add, winMean_add, winMean_const, winMean_mul, winMean_rest] at h2
    have h3 : K*C*(Y/x)*Kg*δ*N*(m*(1-(1-θ))) ≤ ε/4*√δ*l := by
      calc _ = (c₃*θ)*√δ*l := by rw [hc₃, hC, hlN]; ring
        _ ≤ _ := by gcongr
    change F (Finset.range m) - winMean m (1-θ) F ≤ _
    linarith

end OracleCount.PhiFinite

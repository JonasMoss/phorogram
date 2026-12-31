module

public import MenuSharp.PathSum
import Mathlib.Tactic

/-! # The mean over the size of the kink

`window_u` is `window_sum` with the level of u, integrated over u. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {k P G Nb J K m₀ N M : ℕ} {B : ℤ → Prop} {T : ℝ} {ε : ℝ≥0∞} {s U : ℝ}

/-- The size of the set of the u with l(u) below H, for one path. -/
def underVol (s U : ℝ) (l : ℝ → (ℕ → ℝ) → ℝ) (H : (ℕ → ℝ) → ℝ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  volume {u | u ∈ Ioo s U ∧ l u g < H g}

section
variable {l : ℝ → (ℕ → ℝ) → ℝ} {H : (ℕ → ℝ) → ℝ}

theorem under_set (hl : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2) (hH : Measurable H) :
    MeasurableSet {p : ℝ × (ℕ → ℝ) | l p.1 p.2 < H p.2} :=
  measurableSet_lt hl (hH.comp measurable_snd)

theorem underVol_eq (hl : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2) (hH : Measurable H)
    (g : ℕ → ℝ) : underVol s U l H g = ∫⁻ u in Ioo s U, {g | l u g < H g}.indicator 1 g := by
  have h1 : MeasurableSet {u | l u g < H g} :=
    (under_set hl hH).preimage (measurable_prodMk_right (y := g))
  have h2 : (fun u => {g | l u g < H g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g) =
      {u | l u g < H g}.indicator 1 := by
    funext u; rfl
  rw [h2, lintegral_indicator_one h1, Measure.restrict_apply h1, inter_comm]; rfl

theorem under_ind (hl : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2) (hH : Measurable H)
    {Q : (ℕ → ℝ) → ℕ → ℝ} (hQ : Measurable Q) : Measurable fun p : ℝ × (ℕ → ℝ) =>
      {g | l p.1 g < H g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (Q p.2) := by
  have h2 : Measurable fun p : ℝ × (ℕ → ℝ) => (p.1, Q p.2) :=
    measurable_fst.prodMk (hQ.comp measurable_snd)
  have h3 : Measurable ({p : ℝ × (ℕ → ℝ) | l p.1 p.2 < H p.2}.indicator (1 : ℝ × (ℕ → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (under_set hl hH)
  exact h3.comp h2

theorem underVol_swap (hl : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2) (hH : Measurable H)
    {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) {Q : (ℕ → ℝ) → ℕ → ℝ} (hQ : Measurable Q) :
    ∫⁻ f, underVol s U l H (Q f) * F f ∂gaussLaw =
      ∫⁻ u in Ioo s U, ∫⁻ f, {g | l u g < H g}.indicator 1 (Q f) * F f ∂gaussLaw := by
  have h1 := under_ind hl hH hQ
  rw [lintegral_lintegral_swap (h1.mul (hF.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun f => ?_
  rw [underVol_eq hl hH, lintegral_mul_const]
  exact h1.comp measurable_prodMk_right

theorem prod_mean {F : ℝ × (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) {W : (ℕ → ℝ) → ℝ≥0∞}
    (hW : Measurable W) : Measurable fun u => ∫⁻ f, F (u, f) * W f ∂gaussLaw :=
  (hF.mul (hW.comp measurable_snd)).lintegral_prod_right'

theorem underVol_mean (hl : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2) (hH : Measurable H) :
    ∫⁻ g, underVol s U l H g ∂gaussLaw = ∫⁻ u in Ioo s U, gaussLaw {g | l u g < H g} := by
  have hAu (u : ℝ) : MeasurableSet {g | l u g < H g} :=
    (under_set hl hH).preimage measurable_prodMk_left
  have h := underVol_swap (s := s) (U := U) hl hH (F := fun _ => 1) measurable_const
    (Q := fun g => g) measurable_id
  simp only [mul_one] at h
  rw [h]
  refine lintegral_congr fun u => ?_
  exact lintegral_indicator_one (hAu u)

/-- **One window, over all shifts and all u**, for any levels. -/
theorem level_u {m₁ a : ℕ} {ν : (ℕ → ℝ) → ℕ → ℝ} (hν : ν = noise k) (hB : Pattern k P G Nb B)
    (hKJ : J+1 ≤ K) (hLow : Lower K m₁ T ε) (hs : 0 ≤ s)
    (hl : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2) (hO : ∀ u, OutLevel a (N-1) (l u)) {y : ℝ≥0∞}
    (hE : ∀ u ∈ Ioo s U, gaussLaw {g | l u g < high a N g ∧
      stepsFrom a g ∈ Ends (N-1) (K+m₁)} ≤ y) :
    (∑ t ∈ Finset.range (k*P), peakMean k J K T B (t:ℤ)) *
        ∫⁻ g, underVol s U l (high a N) g ∂gaussLaw ≤
      ∑ σ ∈ Finset.range (k*P), ∫⁻ f, underVol s U l (high a N) (groupSum k f) *
        winLoss k J T B (σ:ℤ) a N (groupSum k f) (ν f) ∂gaussLaw +
      (k*P : ℕ)*(2*ε*∫⁻ g, underVol s U l (high a N) g ∂gaussLaw +
        ENNReal.ofReal T*(y*ENNReal.ofReal U)) := by
  subst hν
  set S := ∑ t ∈ Finset.range (k*P), peakMean k J K T B (t:ℤ)
  have hH := high_measurable a N
  have hA := under_set hl hH
  have hAu (u : ℝ) : MeasurableSet {g | l u g < high a N g} := hA.preimage measurable_prodMk_left
  have mA : Measurable fun u => gaussLaw {g | l u g < high a N g} := measurable_measure_prodMk_left hA
  have e1 := underVol_mean (s := s) (U := U) hl hH
  have mW (σ : ℤ) : Measurable fun f => winLoss k J T B σ a N (groupSum k f) (noise k f) := by
    have h1 : Measurable fun f : ℕ → ℝ => (groupSum k f, noise k f) :=
      (groupSum_measurable k).prodMk (noise_measurable k)
    have h2 := (winLoss_measurable k J T B σ a N).comp h1
    exact h2
  have e2 (σ : ℕ) := underVol_swap (s := s) (U := U) hl hH (mW σ) (groupSum_measurable k)
  simp only [e1, e2]
  have m1 (σ : ℕ) : Measurable fun u => ∫⁻ f, {g | l u g < high a N g}.indicator 1 (groupSum k f) *
      winLoss k J T B σ a N (groupSum k f) (noise k f) ∂gaussLaw := by
    have h3 := prod_mean (under_ind hl hH (groupSum_measurable k)) (mW σ)
    exact h3
  rw [← lintegral_const_mul _ mA, ← lintegral_finsetSum _ fun σ _ => m1 σ]
  have vol : ENNReal.ofReal T*(y*ENNReal.ofReal U) ≥ ∫⁻ _u in Ioo s U, ENNReal.ofReal T*y := by
    rw [setLIntegral_const, Real.volume_Ioo, mul_assoc]
    gcongr; linarith
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl vol)))
  rw [← lintegral_const_mul _ mA, ← lintegral_add_left (mA.const_mul _),
    ← lintegral_const_mul _ ((mA.const_mul _).add_const _), ← lintegral_add_left
      (Finset.measurable_fun_sum _ fun σ _ => m1 σ)]
  refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
  have h1 : Measurable (l u) := hl.comp measurable_prodMk_left
  refine (window_sum (N := N) (a := a) hB hKJ hLow h1 (hO u)).trans ?_
  gcongr
  exact hE u hu
end

variable {δ e ρ Y : ℝ}

/-- **One window, over all shifts and all sizes of the kink.** -/
theorem window_u (hB : Pattern k P G Nb B) (hKJ : J+1 ≤ K) (H : Lower K m₀ T ε)
    (hδ : 0 < δ) (he : 0 < e) (hs : 0 ≤ s) (hN : 0 < N) (hN2 : Even N) (hM : Even M) {c : ℕ}
    (hc : (c+1)*N ≤ M) {y : ℝ≥0∞}
    (hE : ∀ u ∈ Ioo s U, gaussLaw {g | lev δ e ρ Y ∅ (c*N) N M u g < high (c*N) N g ∧
      stepsFrom (c*N) g ∈ Ends (N-1) (K+m₀)} ≤ y) :
    (∑ t ∈ Finset.range (k*P), peakMean k J K T B (t:ℤ)) *
        ∫⁻ g, passVol δ e ρ s U Y ∅ N M c g ∂gaussLaw ≤
      ∑ σ ∈ Finset.range (k*P), ∫⁻ f, passVol δ e ρ s U Y ∅ N M c (groupSum k f) *
        winLoss k J T B (σ:ℤ) (c*N) N (groupSum k f) (noise k f) ∂gaussLaw +
      (k*P : ℕ)*(2*ε*∫⁻ g, passVol δ e ρ s U Y ∅ N M c g ∂gaussLaw +
        ENNReal.ofReal T*(y*ENNReal.ofReal U)) :=
  level_u (l := lev δ e ρ Y ∅ (c*N) N M) rfl hB hKJ H hs (lev_measurable hδ he ρ Y ∅ (c*N) N M)
    (fun u g g' => lev_bend hδ he ρ Y (fun k hk => absurd hk (notMem_empty k)) hN hN2 hM hc u g g') hE

end OracleCount.MenuSharp

module

public import TwoNormal.CountLower
public import TwoNormal.JoinTools
public import TameBins.FlatEdge
import Mathlib.Tactic

/-!
# Knots near a line, for most samples

`good`: for most samples, on an interval with constant density, the number of bins of any core that
follows a line is the number of up-crossings of this line, up to a small multiple of `√n` and the
number of contacts. The constants depend on the interval only through a lower bound for its
probability, so the ends may depend on `n`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Count
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (IsCore)
open OracleCount.CLT (aff)
open OracleCount (iidLaw)

variable {n k C : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {v v' : ℝ → ℝ}
  {α β a b u g A ε p₀ : ℝ}

/-- Up-crossings of the sample and of the scaled sample. -/
theorem ups_part (hlt : α < β) (hβ : ∀ i, X i ≠ β) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hv : ∀ t, v' t + below X α = v (aff α β t)) :
    ups v' (smp α β X) (Ioc a b) = ups v X (Ioc (aff α β a) (aff α β b)) := by
  have g := sub_pos.2 hlt
  unfold ups
  rw [card_part α β X fun y => y ∈ Ioc a b ∧ (below (smp α β X) y : ℝ) - v' y ∈ Ioc (-1 : ℝ) 0]
  congr 1
  ext i
  have e1 : aff α β ((X i - α) / (β - α)) = X i := by unfold aff; field_simp; ring
  have e2 : (X i - α) / (β - α) ∈ Ioc a b ↔ X i ∈ Ioc (aff α β a) (aff α β b) := by
    rw [mem_Ioc, mem_Ioc, lt_div_iff₀ g, div_le_iff₀ g]
    unfold aff
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e3 (h : (X i - α) / (β - α) ∈ Ioc a b) : (below (smp α β X) ((X i - α) / (β - α)) : ℝ) -
      v' ((X i - α) / (β - α)) = below X (X i) - v (X i) := by
    have h1 := below_part hlt X (t := (X i - α) / (β - α)) ⟨ha.trans h.1.le, h.2.trans hb⟩
    have h2 := hv ((X i - α) / (β - α))
    rw [e1] at h1 h2
    rw [← h1, ← h2]; push_cast; ring
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨e2.1 h1, by rwa [e3 h1] at h2⟩
  · rintro ⟨h1, h2⟩
    have h3 := e2.2 h1
    refine ⟨⟨?_, lt_of_le_of_ne ?_ (hβ i)⟩, h3, by rwa [e3 h3]⟩
    · have : 0 ≤ (X i - α) / (β - α) := ha.trans h3.1.le
      rw [le_div_iff₀ g] at this; linarith
    · have := h3.2.trans hb
      rw [div_le_one g] at this; linarith

theorem ups_pull (hlt : α < β) (hβ : ∀ i, X i ≠ β) :
    ups (pull X α β u g) (smp α β X) (Ioc 0 1) = ups (line u g) X (Ioc α β) := by
  have := ups_part (v := line u g) (v' := pull X α β u g) hlt hβ le_rfl le_rfl
    fun t => by rw [pull_eq]; ring
  rwa [aff_zero, aff_one] at this

/-- **Bins near a line, for most samples.** -/
theorem good (hA : 0 ≤ A) (hε : 0 < ε) (hp : 0 < p₀) : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (f : ℝ → ℝ) (α β : ℝ), Density f → α < β → IsFlat f (Ioo α β) →
      p₀ ≤ (law f).real (Ico α β) → ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
        (samples f n).real S ≤ ε ∧ ∀ X ∉ S, (∀ i, X i ≠ β) ∧ ∀ D s, IsCore D X s →
          ∀ (u g : ℝ) (C : ℕ), |line u g α - below X α| ≤ A * √n →
          |line u g β - below X β| ≤ A * √n →
          Follows n α β (γ * √n) (line u g) s → NearFull C X s →
            |(Rest.inside (Icc α β) s : ℝ) - ups (line u g) X (Ioc α β)| ≤ ε * √n + C := by
  set ε₁ := ε / 8 with hε₁
  have e0 : 0 < ε₁ := by positivity
  obtain ⟨K, η, hK, hη, hT⟩ := firm (A * √(2 / p₀)) e0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hT
  set B := √(1 / ε₁)
  have hB : 0 < B := by positivity
  have hB2 : 1 / B ^ 2 = ε₁ := by rw [Real.sq_sqrt (by positivity)]; simp
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨η * √(p₀ / 2), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsq.eventually_ge_atTop (2 * B / p₀),
    hsq.eventually_ge_atTop (2 * (3 * K + 3) / ε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * N / p₀)] with n hn e1 e2 e3
  intro f α β hd hlt hflat hpf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have := hd.prob
  have hR := flat_restricts hd hflat n
  rw [csInf_Ioo hlt, csSup_Ioo hlt] at hR
  let T (m : ℕ) : Set (Fin m → ℝ) :=
    {Y | N ≤ m ∧ ¬ (Nice Y ∧ Firm K (A * √(2 / p₀)) η ε₁ Y)}
  obtain ⟨S, m1, m2, m3⟩ := split_event hR (T := T) (η := ε₁) fun m => by
    by_cases hm : N ≤ m
    · obtain ⟨F, -, h1, h2⟩ := hN m hm
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
      filter_upwards [h2, ae_nice m] with Y h3 h4 h5
      by_contra h6
      exact h5.2 ⟨h4, h3 h6⟩
    · simp [T, hm, e0.le]
  set F := {X : Fin n → ℝ | B * √n ≤ |(num α β X : ℝ) - n * (law f).real (Ico α β)|}
  have h5 : (samples f n).real F ≤ ε₁ := hB2 ▸ num_far hd α β hn hB
  set Z := {X : Fin n → ℝ | ¬ ∀ i, X i ≠ β}
  have h6 : (samples f n).real Z = 0 := by
    rw [measureReal_def, ae_iff.1 (samples_ne hd n β), ENNReal.toReal_zero]
  refine ⟨S ∪ (toMeasurable (samples f n) F ∪ toMeasurable (samples f n) Z),
    m1.union ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)), ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add m2 (measureReal_union_le _ _)).trans ?_)
    rw [measureReal_def, measureReal_def, measure_toMeasurable, measure_toMeasurable,
      ← measureReal_def, ← measureReal_def, h6]
    linarith
  intro X hX
  have x1 := m3 X fun h => hX (.inl h)
  have x2 : ¬ B * √n ≤ |(num α β X : ℝ) - n * (law f).real (Ico α β)| := fun h =>
    hX (.inr (.inl (subset_toMeasurable _ _ h)))
  have x3 : ∀ i, X i ≠ β := by
    by_contra h; exact hX (.inr (.inr (subset_toMeasurable _ _ h)))
  refine ⟨x3, fun D s hcore u g C hα hβ hF hC => ?_⟩
  -- many observations
  have hk : p₀ / 2 * n ≤ num' α β X := by
    have h1 := (abs_lt.1 (not_le.1 x2)).1
    rw [div_le_iff₀ hp] at e1
    have h2 : B * √n ≤ p₀ / 2 * n := by
      calc B * √n ≤ √n * p₀ / 2 * √n := by gcongr; linarith
        _ = p₀ / 2 * (√n * √n) := by ring
        _ = _ := by rw [hs2]
    have h3 : (n : ℝ) * p₀ ≤ n * (law f).real (Ico α β) := by gcongr
    change _ ≤ (num α β X : ℝ)
    linarith
  have hkN : N ≤ num' α β X := by
    rw [div_le_iff₀ hp] at e3
    exact_mod_cast (by linarith : (N : ℝ) ≤ num' α β X)
  obtain ⟨hY, hG⟩ : Nice (smp α β X) ∧ Firm K (A * √(2 / p₀)) η ε₁ (smp α β X) := by
    by_contra h; exact x1 ⟨hkN, h⟩
  have hkn : √(num' α β X : ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast num_le α β X)
  have hk1 : √(p₀ / 2) * √n ≤ √(num' α β X : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hk
  have hk2 : √(n : ℝ) ≤ √(2 / p₀) * √(num' α β X : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]; linarith
  have hA2 : A * √n ≤ A * √(2 / p₀) * √(num' α β X : ℝ) := by
    rw [mul_assoc]; gcongr
  have he : η * √(p₀ / 2) * √n ≤ η * √(num' α β X : ℝ) := by rw [mul_assoc]; gcongr
  have hnear : Near X α β (A * √(2 / p₀)) u g := ⟨hα.trans hA2, hβ.trans hA2⟩
  have u1 := upper hlt (upto_eq x3) hY hcore hK e0.le hG hnear he hF
  have u2 := lower hlt hY hcore hK e0.le hG hnear he hF hC
  rw [ups_pull hlt x3] at u1 u2
  rw [div_le_iff₀ hε] at e2
  have h1 : ε₁ * √(num' α β X : ℝ) ≤ ε / 8 * √n := by gcongr
  have h2 : 0 ≤ ε₁ * √(num' α β X : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ C := C.cast_nonneg
  have h4 : (0 : ℝ) ≤ K := K.cast_nonneg
  have h7 : 0 ≤ ε * √n := by positivity
  rw [abs_le]
  constructor <;> linarith

end TwoNormal.Count

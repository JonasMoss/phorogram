module

public import GridGeneral.EndErr
public import SharpRisk.GridStep
public import Information.Threshold
import Mathlib.Tactic

/-! The empirical error incurred by rounding any sparse collection of endpoints.
The bound is simultaneous in the endpoints and the sample. We only pay for
the selected windows in the quadratic term, and use all windows in the fourth
moment term. -/
open MeasureTheory Filter Set
noncomputable section
namespace OracleCount.HaarRisk.Round
open GeneralPilot SharpRisk Information
variable {f g : ℝ → ℝ} {n G : ℕ} {M : ℝ}
set_option maxHeartbeats 700000

@[expose] public def energy (g : ℝ → ℝ) := ∫ x in (0:ℝ)..1, g x^2

public theorem energy_nn (g : ℝ → ℝ) : 0 ≤ energy g :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)

private theorem one_window (hM : WindowBound M) (hm : 1 ≤ M) (hD : Dens f g)
    (hn : 2 ≤ n) (hg : 0 < G) (hG : 2*(2+energy g) ≤ G) (hGn : G ≤ n)
    (j : ℕ) (hj : j ≤ G) :
    ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧ Integrable K (sampleLaw f n) ∧
      (∫ X, K X ∂sampleLaw f n) ≤ M * ((3+energy g)*n/G)^2 ∧
      ∀ X r, (j:ℝ)/G ≤ r → r ≤ ((j:ℝ)+1)/G → r ≤ 1 →
        (n * massErr f X ((j:ℝ)/G) r)^4 ≤ K X := by
  classical
  let p := (j:ℝ)/G
  let q := min (((j:ℝ)+1)/G) 1
  have hg' : (0:ℝ) < G := by positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hpq : p ≤ q := le_min (div_le_div_of_nonneg_right (by linarith) hg'.le)
    ((div_le_one hg').mpr (by exact_mod_cast hj))
  have hq : q ≤ 1 := min_le_right _ _
  have he := energy_nn g
  have hmass : prim f q - prim f p ≤ (2+energy g)/G := by
    apply (dens_mass_le hD hp hpq hq).trans
    change (2+energy g)*(q-p) ≤ _
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sub_le_iff_le_add.mpr ((min_le_left _ _).trans_eq (by unfold p; ring))
  obtain ⟨K,-,h0,hi,hk,h⟩ := hM _ _ hD n hn p q hp hpq hq
    (hmass.trans ((div_le_iff₀ hg').mpr (by linarith)))
  let P := fun X : Fin n → ℝ => ∀ r, p ≤ r → r ≤ q → (n * massErr f X p r)^4 ≤ K X
  let K' := fun X => if P X then K X else (n:ℝ)^4
  have heq : K =ᵐ[sampleLaw f n] K' := by
    filter_upwards [h] with X hX
    exact (ite_eq_left (show P X from fun r hr hq' => hX p r le_rfl hr hq')).symm
  refine ⟨K',fun X => by unfold K'; split; exact h0 _; positivity,hi.congr heq,?_,?_⟩
  · rw [← integral_congr_ae heq]
    refine hk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by linarith))
    · exact add_nonneg (mul_nonneg n.cast_nonneg (sub_nonneg.mpr (hD.mono hpq))) zero_le_one
    · have h1 : 1 ≤ (n:ℝ)/G := (one_le_div hg').mpr (by exact_mod_cast hGn)
      exact (add_le_add (mul_le_mul_of_nonneg_left hmass n.cast_nonneg) h1).trans_eq (by ring)
  · intro X r hr hr' hr1
    unfold K'
    split
    · rename_i hx; exact hx r hr (le_min hr' hr1)
    · rw [mul_pow]
      have h4 := pow_le_one₀ (n:=4) (abs_nonneg _) (GridGeneral.massErr_abs_le hD X hp hr hr1)
      rw [Even.pow_abs (by decide : Even 4)] at h4
      exact mul_le_of_le_one_right (by positivity) h4

@[expose] public def index (G : ℕ) (x : ℝ) := ⌊(G:ℝ)*x⌋₊

public theorem index_le (G : ℕ) {x : ℝ} (hx : x ≤ 1) : index G x ≤ G :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg G) hx)

private theorem all_windows (hM : WindowBound M) (hm : 1 ≤ M) (hD : Dens f g)
    (hn : 2 ≤ n) (hg : 0 < G) (hG : 2*(2+energy g) ≤ G) (hGn : G ≤ n) :
    ∃ K : ℕ → (Fin n → ℝ) → ℝ, (∀ j X, 0 ≤ K j X) ∧
      Integrable (fun X => ∑ j ∈ Finset.range (G+1), K j X) (sampleLaw f n) ∧
      (∫ X, ∑ j ∈ Finset.range (G+1), K j X ∂sampleLaw f n) ≤
        2*M*(3+energy g)^2*n^2/G ∧
      ∀ X x, 0 ≤ x → x ≤ 1 → (n * massErr f X (down G x) x)^4 ≤ K (index G x) X := by
  choose K h0 hi he hx using fun j => one_window hM hm hD hn hg hG hGn (min j G) (min_le_right _ _)
  refine ⟨K,h0,integrable_finsetSum _ (fun j _ => hi j),?_,?_⟩
  · rw [integral_finsetSum _ (fun j _ => hi j)]
    refine (Finset.sum_le_sum fun j _ => he j).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    have h1 : (G:ℝ)+1 ≤ 2*G := by have : (1:ℝ) ≤ G := by exact_mod_cast hg
                                  linarith
    refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (sq_nonneg _))).trans_eq ?_
    field_simp
  · intro X x hx0 hx1
    have h := hx (index G x) X x
    rw [min_eq_left (index_le G hx1)] at h
    refine h (down_le hg hx0) ?_ hx1
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (Nat.lt_floor_add_one _).le

private theorem young_four {u K a : ℝ} (ha : 0 < a) (hk : u^4 ≤ K) :
    u^2 ≤ a + K/a := by
  rw [← sub_le_iff_le_add',le_div_iff₀ ha]
  nlinarith [sq_nonneg (u^2-a),mul_nonneg (sq_nonneg u) ha.le]

public theorem sparse_windows (hM : WindowBound M) (hm : 1 ≤ M) (hD : Dens f g)
    (hn : 2 ≤ n) (hg : 0 < G) (hG : 2*(2+energy g) ≤ G) (hGn : G ≤ n)
    {l m : ℝ} (hl : 1 ≤ l) (hm0 : 0 < m) (he : m^3 = n) (hgrid : m*l^40 ≤ G) :
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (sampleLaw f n) ∧
      (∫ X, Z X ∂sampleLaw f n) ≤ (1+2*M*(3+energy g)^2)*n/l^18 ∧
      ∀ X (B : Bins), (B.card:ℝ) ≤ l*m → ∀ k : ℝ × ℝ → ℝ,
        (∀ e ∈ B, k e ∈ Icc (0:ℝ) 1) → InjOn (fun e => index G (k e)) (B : Set _) →
        ∑ e ∈ B, (n * massErr f X (down G (k e)) (k e))^2 ≤ Z X := by
  have := hD.prob
  have hl0 : 0 < l := by linarith
  obtain ⟨K,h0,hi,hE,hX⟩ := all_windows hM hm hD hn hg hG hGn
  let a := m^2/l^19
  have ha : 0 < a := by unfold a; positivity
  refine ⟨fun X => l*m*a + (∑ j ∈ Finset.range (G+1), K j X)/a,
    (integrable_const _).add (hi.div_const _),?_,?_⟩
  · rw [integral_add (integrable_const _) (hi.div_const _),integral_const,probReal_univ,
      one_smul,integral_div]
    have hM0 : 0 ≤ M := by linarith
    have h1 : m*l^37 ≤ (G:ℝ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 37 ≤ 40)) hm0.le).trans hgrid
    refine (add_le_add (le_refl _) (div_le_div_of_nonneg_right
      (hE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h1)) ha.le)).trans_eq ?_
    unfold a
    rw [← he]
    field_simp
  · intro X B hB k hk hinj
    refine (Finset.sum_le_sum (fun e he => young_four ha (hX X _ (hk e he).1 (hk e he).2))).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div]
    apply add_le_add (mul_le_mul_of_nonneg_right hB ha.le)
    apply div_le_div_of_nonneg_right _ ha.le
    rw [← Finset.sum_image (f:=fun j => K j X) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => h0 _ _)
    intro j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (index_le _ (hk e he).2))

end OracleCount.HaarRisk.Round

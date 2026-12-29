module
public import GridCounts.StableSlide
public import GridCounts.StableSlideScale
import Mathlib.Tactic

/-! # Uniform slide bounds at the long-bin scale

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the depth before the lattice mesh. The cell width is of order 2^(-6d)/t², and a subinterval of relative length 2^(-d) supplies the possible knots.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem slide_rate {K t L : ℝ} {d : ℕ} (hK : 0 < K) (ht : 0 < t)
    (hL : 1/(2^(6*d)*t^2) ≤ L) :
    K/(2^(9*d)*√L) ≤ K*t/2^(6*d) := by
  have hh : 1/(2^(3*d)*t) ≤ √L := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,one_pow,mul_pow,← pow_mul,show 3*d*2 = 6*d by omega]
    exact hL
  calc
    _ ≤ K/(2^(9*d)*(1/(2^(3*d)*t))) := by gcongr
    _ = _ := by rw [show 9*d = 6*d+3*d by omega,pow_add]; field_simp

theorem stable_slide_limit {R G q : ℝ} (hR : 1 ≤ R) (hG : 0 < G) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u,
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*d)/t^2
      let γ := G/t^6
      ∃ h > (0:ℝ),
        let L := 2^d*h
        1/(2^(6*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(6*d)*t^2) ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          ∀ F : Finset ℕ, (∀ i ∈ F, i*L+L ≤ u*k) →
            ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i ∈ F, Measurable (v i)) →
              ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
                ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
                  turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
                  ((slideConflicts hu (u*k) D γ h L F v w x j).card:ℝ) ≤ K*t/2^(6*d) := by
  obtain ⟨K,hK,h₁⟩ := stable_slide hR hq
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [slide_scale hG] with d hd
  filter_upwards [hd,h₁] with u hs hc hu
  intro t D γ
  have ht : 0 < t := by unfold t; positivity
  have hD : 0 < D := by unfold D; positivity
  have hγ : 0 ≤ γ := by unfold γ; positivity
  let n : ℕ := 2^(9*d)
  obtain ⟨m,hg,hsmall,hb,hgap,hJ,hl,hr⟩ := hs
  let g := (m:ℝ)*u
  let h := n*g
  have hn : 0 < n := by unfold n; positivity
  have hh : 0 < h := mul_pos (by positivity) hg
  refine ⟨h,hh,?_⟩
  intro L
  have hL : 0 < L := by unfold L; positivity
  have hℓ : L = ((2^d*n*m:ℕ):ℝ)*u := by
    unfold L h g
    push_cast
    ring
  have hs' : 1024*(20*(((9*d:ℕ):ℝ)+1))^2*h ≤ L := by
    change 1024*(100*(((9*d:ℕ):ℝ)+1))^2*h ≤ L at hsmall
    refine le_trans ?_ hsmall
    gcongr
    norm_num
  refine ⟨hl,hr,?_⟩
  intro k hk h₀ hk' F hF v hv
  obtain ⟨E,hE,he⟩ := hc hu k hk h₀ hk' hL hD hg hγ hn (m:=m) rfl hℓ
    hs' hb hgap hJ F hF v hv
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  have hrate := slide_rate hK ht (d:=d) (L:=L) hl
  refine (he w hw hx).trans ?_
  rw [show (n:ℝ) = 2^(9*d) by unfold n; push_cast; rfl]
  exact (add_le_add hrate hrate).trans_eq (by ring)

end OracleCount.GridCone

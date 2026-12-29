module
public import GridCounts.StableSlideShift
public import GridCounts.StableSlideScale
import Mathlib.Tactic

/-! # Room for a group of tiny bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use 2^(21d) shifts, 2^(10d) steps per cell and a cell of order w/2^d. A quarter of the cell is reserved for the distance between the proposed endpoints.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_pair_limit {R G q : ℝ} (hR : 1 ≤ R) (hG : 0 < G) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(16*d)/t^2
      let γ := G/t^6
      ∃ h > (0:ℝ),
        let L := 2^(10*d)*h
        1/(2^d*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^d*t^2) ∧ L ≤ D ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          ∀ I : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
              ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
                turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
                ∃ U : Finset ℕ, (∀ a ∈ I, ∀ i ∈ slideInterior (u*k) h L,
                  (i+2)/2^(10*d) ∈ occupiedCells L x j →
                  |slideDir D (v i (outsideTrace (i*h) (i*h+L) w) + a)| * √L ≤ 1 →
                  ∀ hu : 0 < u, pairConflict (latticeSites 0 u) (u*k) D γ (i*h) (i*h+L)
                    (slideSites hu (i*h+2*h) (i*h+3*h+L/4)) (fun W => v i W + a) w → i ∈ U) ∧
                  (U.card:ℝ) ≤ K*(I.card+1)*t/2^(10*d) := by
  obtain ⟨K,hK,h₁⟩ := stable_pair_shift_many hR hq
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [slide_scale_general (a:=2) (f:=10) (j:=21) (e:=1) hG (by decide) (by decide)
    (by decide) (by decide),eventually_ge_atTop (2:ℕ),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (64*G+2)] with d hd hd' hG'
  filter_upwards [hd,h₁,self_mem_nhdsWithin] with u hs hc hu
  change 0 < u at hu
  intro t D γ
  have ht : 0 < t := by unfold t; positivity
  have hγ : 0 ≤ γ := by unfold γ; positivity
  let n : ℕ := 2^(21*d)
  obtain ⟨m,hg,hsmall,hb,hgap,hJ,hl,hr⟩ := hs
  rw [one_mul] at hl hr
  let g := (m:ℝ)*u
  let h := n*g
  have hn : 0 < n := by unfold n; positivity
  have hh : 0 < h := mul_pos (by positivity) hg
  refine ⟨h,hh,?_⟩
  intro L
  have hD : L ≤ D := by
    refine hr.trans ?_
    unfold D
    calc
      _ ≤ (64*G+2)/t^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))
      _ ≤ _ := div_le_div_of_nonneg_right (hG'.trans
        (pow_le_pow_right₀ (by norm_num) (by omega : d ≤ 16*d))) (sq_nonneg t)
  have hN : 3 ≤ (2:ℕ)^(10*d) :=
    le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hL : L = ((2^(10*d):ℕ):ℝ)*h := by push_cast; rfl
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₀ hk' I v hv
  have hf : ((2^(10*d-2):ℕ):ℝ)*h = L/4 := by
    unfold L
    push_cast
    rw [show (2:ℝ)^(10*d) = 2^(10*d-2)*2^2 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
    ring
  obtain ⟨E,hE,he⟩ := hc k hk h₀ hk' hg hγ hn (m:=m) rfl (h:=h) rfl hN hL
    hf.le hsmall hb hD hgap hJ I v hv
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  obtain ⟨U,hU,hv'⟩ := he w hw hx
  rw [hf] at hU
  refine ⟨U,hU,hv'.trans ?_⟩
  rw [show (n:ℝ) = 2^(21*d) by unfold n; push_cast; rfl]
  push_cast
  have hrt : 1/(2^d*t) ≤ √L := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,one_pow,mul_pow,← pow_mul]
    refine le_trans ?_ hl
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _))
  have hrate : K*(I.card+1)*2^(10*d)/(2^(21*d)*√L) ≤ K*(I.card+1)*t/2^(10*d) := by
    calc
      _ ≤ K*(I.card+1)*2^(10*d)/(2^(21*d)*(1/(2^d*t))) := by gcongr
      _ = _ := by
        rw [show 21*d = 10*d+10*d+d by omega,pow_add,pow_add]
        field_simp
  exact (add_le_add hrate hrate).trans_eq (by ring)

end OracleCount.GridCone

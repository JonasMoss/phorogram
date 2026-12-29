module
public import GridCounts.StableGroupCount
public import GridCounts.StableSlideReturnRate
public import GridCounts.StableSlidePairRoom
import Mathlib.Tactic

/-! # Uniform count of groups with a prescribed slope prediction

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At pair depth 8d, use one unit of cubic cost for local excess and another for compressing the tiny bins. The span bound M and all paths are chosen after the exceptional event.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


/-- The exponents specify steps per cell, inverse cell length and inverse width
cutoff. The multiplier V bounds the group diameter in units of that cutoff. -/
def GroupSlides (R G q : ℝ) (f e a : ℕ) (V : ℕ → ℕ) : Prop :=
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*(16*d))/t^2
      ∃ h > (0:ℝ),
        let L := 2^(f*d)*h
        1/(2^(e*d)*t^2) ≤ L ∧ L ≤ (64*G+2)/(2^(e*d)*t^2) ∧ L ≤ D ∧
        3*h ≤ 1/(2^(a*d)*t^2) ∧ (V d:ℝ)*(1/(2^(a*d)*t^2)) ≤ L/4 ∧ L ≤ 1/t^2 ∧
        let γ := G/t^6
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          ∀ I : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
              ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
                turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
                ∃ U : Finset ℕ, (∀ a ∈ I, ∀ i ∈ slideInterior (u*k) h L,
                  (i+2)/2^(f*d) ∈ occupiedCells L x j →
                  |slideDir D (v i (outsideTrace (i*h) (i*h+L) w) + a)| * √L ≤ 1 →
                  ∀ hu : 0 < u, pairConflict (latticeSites 0 u) (u*k) D γ (i*h) (i*h+L)
                    (slideSites hu (i*h+2*h) (i*h+3*h+L/4)) (fun W => v i W + a) w → i ∈ U) ∧
                  (U.card:ℝ) ≤ K*(I.card+1)*t/2^(80*d)

theorem group_slides {R G q : ℝ} (hR : 1 ≤ R) (hG : 0 < G) (hq : 0 < q) :
    GroupSlides R G q 80 8 80 (fun d => slideSpan (17*d)) := by
  obtain ⟨K,hK,h⟩ := stable_pair_limit hR hG hq
  refine ⟨K,hK,?_⟩
  have ht₈ : Tendsto (fun d : ℕ => 8*d) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ 8*d by unfold id; omega) tendsto_id
  filter_upwards [ht₈.eventually h,pairRoom (G:=G)] with d hd hroom
  simp only [show ∀ d : ℕ, 10*(8*d)=80*d by intro; omega,
    show ∀ d : ℕ, 16*(8*d)=8*(16*d) by intro; omega] at hd
  filter_upwards [hd,self_mem_nhdsWithin] with u h hu
  change 0 < u at hu
  intro t D
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨h,hh,hl,hr,hD,h'⟩ := h
  obtain ⟨hb,hspan,hsmall,_⟩ := hroom (t:=t) (h:=h) ht hl hr
  exact ⟨h,hh,hl,hr,hD,hb,hspan,hsmall,h'⟩

theorem group_test_of_slides {R A s q : ℝ} (hR : 1 ≤ R) {f e a : ℕ} {V : ℕ → ℕ}
    (hs : 0 < s) (hslides : GroupSlides R (2+4*A^2/s) q f e a V) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*(16*d))/t^2
      let G := 2+4*A^2/s
      ∃ h > (0:ℝ),
        let l := 2^(f*d)*h
        1/(2^(e*d)*t^2) ≤ l ∧ l ≤ (64*G+2)/(2^(e*d)*t^2) ∧ l ≤ D ∧
        3*h ≤ 1/(2^(a*d)*t^2) ∧ (V d:ℝ)*(1/(2^(a*d)*t^2)) ≤ l/4 ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let L := (k:ℝ)*u
          let S := latticeSites 0 u
          ∀ I : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
              ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
                BestPath S (fee (linePath w) id 0) x j →
                turnNear S 0 (u*k) (1/2^(80*d)/M*L*u) (linePath w) y m →
                let Y := I.biUnion fun z => groupTest D h l (fun i W => v i W+z) w (A/t^4) (s/t^2) M x j y m
                (Y.card:ℝ) ≤ K*(I.card+1)*L*t/2^(80*d) := by
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨K,hK,h⟩ := hslides
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [h] with d hd
  filter_upwards [hd,Ioo_mem_nhdsGT (show 0 < (1/4:ℝ)/R by positivity)] with u hu hu'
  intro t D G
  have hu₀ := hu'.1
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨h,hh,hl,hr,hD,hh',hspan,hsmall,h'⟩ := hu
  refine ⟨h,hh,?_⟩
  intro l
  refine ⟨hl,hr,hD,hh',hspan,?_⟩
  intro k hk h₁ h₂ L S I v hv
  obtain ⟨E,hE,he⟩ := h' k hk h₁ h₂ I v hv
  refine ⟨E,hE,?_⟩
  intro w hw M hM x y j m hx hb hy Y
  have hL : 0 < L := zero_lt_one.trans_le h₁
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hcost : 1/2^(80*d)/M*L*u ≤ (1/4:ℝ) := by
    have hd' : 1/(2:ℝ)^(80*d)/M ≤ 1 := (div_le_self (by positivity) hM').trans
      (one_div_le_one_div_of_le one_pos (one_le_pow₀ (by norm_num)) |>.trans_eq (one_div_one))
    calc
      _ ≤ 1*R*u := by gcongr
      _ ≤ _ := by rw [one_mul]; exact ((lt_div_iff₀' hR').mp hu'.2).le
  obtain ⟨U,hU,hU'⟩ := he w hw (hy.mono hcost)
  have hbudget := slide_return_budget ht (jump_units hu₀ rfl).1 hM (d:=16*d) (L:=L)
    (show pathCost (fee (linePath w) id 0) y 0 m - segmentValue S 0 (u*k) (fee (linePath w) id 0)
      ≤ 1/2^(5*(16*d))/M*L*u by rw [show 5*(16*d) = 80*d by omega]; exact sub_le_iff_le_add'.mpr hy.2)
  rw [show 5*(16*d) = 80*d by omega] at hbudget
  have hl' : 0 < l := by unfold l; positivity
  have hN : l = ((2^(f*d):ℕ):ℝ)*h := by push_cast; rfl
  have hη : 1/t^6+4*(A/t^4)^2/(s/t^2)+(l/4)^3/12 ≤ G/t^6 := by
    calc
      _ ≤ 1/t^6+4*(A/t^4)^2/(s/t^2)+(1/t^2)^3/12 := by
        have hle := (div_le_self hl'.le (by norm_num : (1:ℝ) ≤ 4)).trans hsmall
        gcongr
      _ ≤ _ := by unfold G; field_simp; linarith
  have hcnt := group_count (v:=v) (I:=I) (M:=M) hu₀ hx hb hy.1 hh hl' hD
    (show 0 < s/t^2 by positivity) hN (show 0 < 1/t^6 by positivity) hη hU
  have hk' : K*(I.card+1)*t/2^(80*d) ≤ K*(I.card+1)*L*t/2^(80*d) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₁) ht.le) (by positivity)
  refine hcnt.trans ((add_le_add (hU'.trans hk') hbudget).trans ?_)
  have hi : 0 ≤ (I.card:ℝ)*L*t/2^(80*d) := by positivity
  linear_combination 2*hi

theorem stable_group_test {R A s q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*(16*d))/t^2
      let G := 2+4*A^2/s
      ∃ h > (0:ℝ),
        let l := 2^(80*d)*h
        1/(2^(8*d)*t^2) ≤ l ∧ l ≤ (64*G+2)/(2^(8*d)*t^2) ∧ l ≤ D ∧
        3*h ≤ 1/(2^(80*d)*t^2) ∧ slideSpan (17*d)*(1/(2^(80*d)*t^2)) ≤ l/4 ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let L := (k:ℝ)*u
          let S := latticeSites 0 u
          ∀ I : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
              ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
                BestPath S (fee (linePath w) id 0) x j →
                turnNear S 0 (u*k) (1/2^(80*d)/M*L*u) (linePath w) y m →
                let Y := I.biUnion fun z => groupTest D h l (fun i W => v i W+z) w (A/t^4) (s/t^2) M x j y m
                (Y.card:ℝ) ≤ K*(I.card+1)*L*t/2^(80*d) :=
  group_test_of_slides hR hs (group_slides hR (by positivity) hq)

end OracleCount.GridCone

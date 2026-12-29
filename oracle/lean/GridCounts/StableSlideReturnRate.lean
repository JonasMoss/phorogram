module
public import GridCounts.StableSlideKnotLimit
public import GridCounts.StableSlideReturnCount
import Mathlib.Tactic

/-! # Endpoint disputes between returns at bounded separation

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the local excess between the two returns, with one bin's cost unit reserved for that excess. This allows total error of order window length times mesh divided by the span bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem slide_return_budget {d M : ℕ} {u t L e : ℝ}
    (ht : 0 < t) (hut : u*t^5 = 1) (hM : 0 < M)
    (he : e ≤ 1/2^(5*d)/M*L*u) :
    2*(M:ℝ)*e/(1/t^6) ≤ 2*L*t/2^(5*d) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (by positivity)).trans_eq ?_
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp

theorem stable_slide_return_many {R A s q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*d)/t^2
      let G := 1+4*A^2/s
      ∃ h > (0:ℝ),
        let l := 2^d*h
        1/(2^(6*d)*t^2) ≤ l ∧ l ≤ (64*G+2)/(2^(6*d)*t^2) ∧ l ≤ D ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let L := (k:ℝ)*u
          let S := latticeSites 0 u
          ∀ I : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
              ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
                BestPath S (fee (linePath w) id 0) x j →
                turnNear S 0 (u*k) (1/2^(5*d)/M*L*u) (linePath w) y m →
                let X := I.biUnion fun z => slideOpt D h l (fun i W => v i W+z) w (A/t^4) (s/t^2) M x j y m
                let Y := I.biUnion fun z => slideAlt D h l (fun i W => v i W+z) w (A/t^4) (s/t^2) M x j y m
                (X.card:ℝ)+Y.card ≤ K*(I.card+1)*L*t/2^(5*d) := by
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨K,hK,h⟩ := stable_slide_knots_many hR (show 0 < 1+4*A^2/s by positivity) hq
  refine ⟨2*K+4,by positivity,?_⟩
  filter_upwards [h] with d hd
  filter_upwards [hd,Ioo_mem_nhdsGT (show 0 < (1/4:ℝ)/R by positivity)] with u hu hu'
  intro t D G
  have hu₀ := hu'.1
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨h,hh,hl,hr,hD,h'⟩ := hu
  refine ⟨h,hh,?_⟩
  intro l
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₁ h₂ L S I v hv
  obtain ⟨E,hE,he⟩ := h' k hk h₁ h₂ I v hv
  refine ⟨E,hE,?_⟩
  intro w hw M hM x y j m hx hb hy X Y
  have hL : 0 < L := zero_lt_one.trans_le h₁
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hcost : 1/2^(5*d)/M*L*u ≤ (1/4:ℝ) := by
    have hd' : 1/(2:ℝ)^(5*d)/M ≤ 1 := (div_le_self (by positivity) hM').trans
      (one_div_le_one_div_of_le one_pos (one_le_pow₀ (by norm_num)) |>.trans_eq (one_div_one))
    calc
      _ ≤ 1*R*u := by gcongr
      _ ≤ _ := by rw [one_mul]; exact ((lt_div_iff₀' hR').mp hu'.2).le
  have hf := sampleSites_finite 0 0 (u*k) hu₀
  have ha := he w hw (hx.turnNear_of_best hf hb (by norm_num))
  have hc := he w hw (hy.mono hcost)
  have hbudget := slide_return_budget ht (jump_units hu₀ rfl).1 hM (d:=d) (L:=L)
    (show pathCost (fee (linePath w) id 0) y 0 m - segmentValue S 0 (u*k) (fee (linePath w) id 0)
      ≤ 1/2^(5*d)/M*L*u from sub_le_iff_le_add'.mpr hy.2)
  have hrate := slide_return_count_many (h:=h) hf hx hb hy.1 (show 0 < 1/t^6 by positivity)
    (show 0 < s/t^2 by positivity) (H:=A/t^4) (L:=l) (D:=D) hD M I v
  rw [show 1/t^6+4*(A/t^4)^2/(s/t^2) = (1+4*A^2/s)/t^6 by field_simp] at hrate
  have hk' : K*(I.card+1)*t/2^(5*d) ≤ K*(I.card+1)*L*t/2^(5*d) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₁) ht.le) (by positivity)
  refine (add_le_add hrate.1 hrate.2).trans ((add_le_add
    (add_le_add (ha.trans hk') hbudget) (add_le_add (hc.trans hk') hbudget)).trans ?_)
  have hi : 0 ≤ (I.card:ℝ)*L*t/2^(5*d) := by positivity
  linear_combination 4*hi

theorem stable_slide_return_rate {R A s q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*d)/t^2
      let G := 1+4*A^2/s
      ∃ h > (0:ℝ),
        let l := 2^d*h
        1/(2^(6*d)*t^2) ≤ l ∧ l ≤ (64*G+2)/(2^(6*d)*t^2) ∧ l ≤ D ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let L := (k:ℝ)*u
          let S := latticeSites 0 u
          ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
              ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
                BestPath S (fee (linePath w) id 0) x j →
                turnNear S 0 (u*k) (1/2^(5*d)/M*L*u) (linePath w) y m →
                let X := slideOpt D h l v w (A/t^4) (s/t^2) M x j y m
                let Y := slideAlt D h l v w (A/t^4) (s/t^2) M x j y m
                (X.card:ℝ)+Y.card ≤ K*L*t/2^(5*d) := by
  obtain ⟨K,hK,h⟩ := stable_slide_return_many hR hA hs hq
  refine ⟨K*2,by positivity,?_⟩
  filter_upwards [h] with d hd
  filter_upwards [hd] with u hu
  intro t D G
  obtain ⟨h,hh,hl,hr,hD,he⟩ := hu
  refine ⟨h,hh,?_⟩
  intro l
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₁ h₂ L S v hv
  simpa [D,G,t,l,L,S,one_add_one_eq_two] using he k hk h₁ h₂ {0} v hv

end OracleCount.GridCone

module
public import GridCounts.StableLongNearby
public import GridCounts.StableSlideRiseRun
public import GridCounts.StableSlideRiseScale
import Mathlib.Tactic

/-! # A matching knot at an increase in width

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Look for a long bin at depth 17d and test rises at depth 16d. The slide estimate has enough slack to pay for the larger number of slopes and the longer runs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem riseTime {d : ℕ} {t : ℝ} :
    slideTime (17*d) t = riseLength d * ((2:ℝ)^(8*(17*d))/t^2)/2 := by
  unfold slideTime riseLength
  push_cast
  rw [div_pow,mul_pow,← pow_mul,← pow_mul,show 4*(17*d)*2=8*(17*d) by omega]
  ring

private theorem riseTime_ends {d : ℕ} {t A s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (ha : 4*A/s ≤ 2^(17*d)) :
    slideTime (17*d) t + 4*(A/t^4)/(s/t^2) ≤ riseRange d*(2^(8*(16*d))/t^2) := by
  refine (slideTime_ends ht hs ha).trans_eq ?_
  unfold riseRange
  rw [show 8*(17*d) = 8*d + 8*(16*d) by omega,pow_add]
  ring

private theorem riseWidth {d : ℕ} {t : ℝ} (ht : 0 < t) :
    1/((2:ℝ)^(6*(17*d))*t^2) ≤ 1/((2:ℝ)^(6*(16*d))*t^2) ∧
    1/((2:ℝ)^(6*(16*d))*t^2) ≤ 2^(8*(16*d))/t^2 := by
  constructor
  · gcongr <;> norm_num
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((one_div_le_one_div_of_le (by norm_num)
    (one_le_pow₀ (by norm_num))).trans (by rw [one_div_one]; exact one_le_pow₀ (by norm_num)))
    (sq_nonneg t)

private theorem riseCharge {d : ℕ} {K ε L t v : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hv : 0 ≤ v)
    (hN : riseLength d ≤ longSpan (17*d))
    (hK : (longSpan (17*d):ℝ)*(3*K*((slideLabels (riseRange d)).card+1))/2^(5*(16*d)) ≤ ε)
    (hc : v ≤ K*((slideLabels (riseRange d)).card+1)*L*t/2^(5*(16*d))) :
    ((riseLength d:ℝ)+longSpan (17*d)+1)*v ≤ ε*L*t := by
  have hn : (riseLength d:ℝ) ≤ longSpan (17*d) := by exact_mod_cast hN
  have hp : 1 ≤ (riseLength d:ℝ) := by exact_mod_cast riseLength_pos d
  calc
    _ ≤ (3*longSpan (17*d))*(K*((slideLabels (riseRange d)).card+1)*L*t/2^(5*(16*d))) :=
      mul_le_mul (by linarith only [hn,hp]) hc hv (by positivity)
    _ = ((longSpan (17*d):ℝ)*(3*K*((slideLabels (riseRange d)).card+1))/2^(5*(16*d)))*L*t := by ring
    _ ≤ _ := by gcongr

theorem stable_long_rise {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let F := (2:ℝ)^(8*(16*d))/t^2
        let T := (2:ℝ)^(6*(17*d))/t^2
        let b := 1/((2:ℝ)^(6*(16*d))*t^2)
        let ρ := (64*(1+4*A^2/s)+2)/((2:ℝ)^(6*(16*d))*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ,
          0 < M → M ≤ slideSpan (17*d) →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃U : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath U (fee (linePath w) id 0) y m →
            ((riseFailures (linePath w) D F T b ρ (A/t^4) (s/t^2)
              (longSpan (17*d)) (riseLength d) M x j y m).card:ℝ) ≤ ε*L*t := by
  have he : 0 < ε/4 := by positivity
  have hq' : 0 < q/4 := by positivity
  obtain ⟨K,hK,h₁⟩ := stable_isolated_many hR hA hs hq'
  obtain ⟨J,_,h₂⟩ := stable_wide_starts hR hq'
  have hR' := zero_lt_one.trans_le hR
  have h₁₆ : Tendsto (fun d : ℕ => 16*d) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ 16*d by unfold id; omega) tendsto_id
  have h₁₇ : Tendsto (fun d : ℕ => 17*d) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ 17*d by unfold id; omega) tendsto_id
  have h₃ := stable_long_return hR hA hs he (half_pos hq)
  filter_upwards [h₁₆.eventually h₁,h₁₇.eventually h₃,riseLength_le_longSpan,riseLength_gap,
    riseRange_span (show 0 < 3*K by positivity) he,eventually_ge_atTop (1:ℕ),
    h₁₇.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop (J/(ε/4))),
    h₁₇.eventually ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (4*A/s))] with d h₁ h₃ hN hgap hcost hd hJ ha
  obtain ⟨g,hg,h₁⟩ := h₁
  obtain ⟨f,hf,h₃⟩ := h₃
  let δ := min (min f g) 1
  have hδ : 0 < δ := lt_min (lt_min hf hg) zero_lt_one
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₁,h₂,h₃,stable_large_scale.eventually_ge_atTop
    ((4*((17*d:ℕ):ℝ)+1)^6*2^(4*(17*d))),
    Ioo_mem_nhdsGT (show (0:ℝ) < (1/4)/R by positivity)] with u h₁ h₂ h₃ ht hu k hk hl hr
  intro L t S D F T b ρ
  have hu₀ := hu.1
  have ht₀ : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hZ : 0 < slideTime (17*d) t := by unfold slideTime; positivity
  obtain ⟨E,hE,h₁⟩ := h₁ _ (riseRange_pos d) k hk hl hr
  obtain ⟨E',hE',h₂⟩ := h₂ k hk hl hr _ hZ (slideTime_le ht₀ ht)
  obtain ⟨E'',hE'',h₃⟩ := h₃ k hk hl hr
  refine ⟨E ∪ E' ∪ E'',(measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hE')) hE'').trans_eq
      (by ring)),?_⟩
  intro w hw M hM hM' x y j m U hx hb hy ho
  have hM₀ : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hδ' : δ/M ≤ 1 := (div_le_self hδ.le hM₀).trans (min_le_right _ _)
  have htol : δ/M*L*u ≤ 1/4 := calc
    _ ≤ 1*R*u := by gcongr
    _ ≤ _ := by rw [one_mul]; exact ((lt_div_iff₀' hR').mp hu.2).le
  have hnear {a : ℝ} (ha : min f g ≤ a) :
      turnNear S 0 (u*k) (a/M*L*u) (linePath w) y m := by
    have hδa : δ ≤ a := (min_le_left _ _).trans ha
    exact hy.mono (by gcongr)
  have hV := h₁ w (fun h => hw (Or.inl (Or.inl h))) M hM hx hb (hnear (min_le_right _ _)) ho
  have hW := h₂ w (fun h => hw (Or.inl (Or.inr h))) _ (hM.trans_le hM') (hy.mono htol)
  have hU := h₃ w (fun h => hw (Or.inr h)) M hM hx hb (hnear (min_le_left _ _))
  have hruns := hW.trans (slideTime_cost ht₀ he hJ)
  have hlast : ε/4*t ≤ ε/4*L*t :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hl) ht₀.le
  have hv := riseCharge hL ht₀ (Nat.cast_nonneg _) hN hcost hV
  have hQ : riseLength d + longSpan (17*d) ≤ slideSpan (17*d) := by
    unfold slideSpan
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (hN.trans (Nat.le_mul_of_pos_left _ (by omega))) _
  have hFN : F*((riseLength d:ℝ)+1) ≤ D/2 := by
    unfold F D
    rw [div_mul_eq_mul_div,div_right_comm _ (t^2) 2]
    exact div_le_div_of_nonneg_right hgap (sq_nonneg t)
  have hb₀ := riseWidth (d := d) ht₀
  have hcount := riseFailures_count (T:=T) (ρ:=ρ) hx hb hy.1 (show 0 < s/t^2 by positivity)
    (show 0 < D by unfold D; positivity) (show 0 < F by unfold F; positivity)
    hb₀.1 hb₀.2 (riseLength_pos d) hN hQ hM' hFN riseTime.le (riseTime_ends ht₀ hs ha)
  have hc := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast at hc
  have hu' := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hU
  refine hc.trans ?_
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu' (by norm_num))
    (hruns.trans hlast)) hv).trans_eq (by ring)

end OracleCount.GridCone

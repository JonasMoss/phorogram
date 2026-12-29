module
public import GridCounts.StableGroupRun
public import GridCounts.StableGroupMany
public import GridCounts.StableLongRise
import Mathlib.Tactic

/-! # A nearby optimal knot across tiny rival bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Most full rival runs contain a rise across a short group. Whenever two sufficiently close returns enclose the group, an optimal knot is close in time to the start of the group.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem group_match_of_slides {R A s ε q : ℝ} (hR : 1 ≤ R) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) {n z a : ℕ} {V : ℕ → ℕ} (ha₀ : 80 ≤ a)
    (hslides : GroupSlides R (2+4*A^2/s) (q/4/2) n z a V) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let F := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/((2:ℝ)^(a*d)*t^2)
        let ρ := (64*(2+4*A^2/s)+2)/((2:ℝ)^(z*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ,
          0 < M → M ≤ slideSpan (17*d) →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃U : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (1/2^(80*d)/M*L*u) (linePath w) y m →
            BestPath U (fee (linePath w) id 0) y m →
            groupFits (slideSpan (17*d)) b ((V d:ℝ)*b) y m →
            ((groupFailures (linePath w) D F b ((V d:ℝ)*b) ρ (A/t^4) (s/t^2)
              (longSpan (17*d)) M x j y m).card:ℝ) ≤ ε*L*t := by
  have he : 0 < ε/4 := by positivity
  have hq' : 0 < q/4 := by positivity
  obtain ⟨K,hK,h₁⟩ := group_many_of_slides hR hs hq' hslides
  obtain ⟨J,_,h₂⟩ := stable_wide_starts hR hq'
  have hR' := zero_lt_one.trans_le hR
  have h₁₇ : Tendsto (fun d : ℕ => 17*d) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ 17*d by unfold id; omega) tendsto_id
  have h₆₈ : Tendsto (fun d : ℕ => 4*(17*d)) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ 4*(17*d) by unfold id; omega) tendsto_id
  obtain ⟨f,hf,h₃⟩ := stable_long hR he hq'
  obtain ⟨e,he₀,h₄⟩ := stable_initial_width hR he hq'
  have hm : 0 < min f (min e 1) := lt_min hf (lt_min he₀ one_pos)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hpow.eventually_ge_atTop (1/min f (min e 1)),h₁,h₆₈.eventually h₃,h₄,riseLength_le_longSpan,riseLength_gap,
    riseRange_span (show 0 < 3*K by positivity) he,eventually_ge_atTop (1:ℕ),
    h₁₇.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop (J/(ε/4))),
    h₁₇.eventually ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (4*A/s))] with d hmin h₁ h₃ h₄ hN hgap hcost hd hJ ha
  let δ := 1/(2:ℝ)^(80*d)
  have hδ : 0 < δ := by unfold δ; positivity
  have hmin' : δ ≤ min f (min e 1) := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀' hm).mp (hmin.trans (pow_le_pow_right₀ (by norm_num) (by omega : d ≤ 80*d))))
  filter_upwards [h₁,h₂,h₃,h₄,stable_large_scale.eventually_ge_atTop
    ((4*((17*d:ℕ):ℝ)+1)^6*2^(4*(17*d))),
    Ioo_mem_nhdsGT (show (0:ℝ) < (1/4)/R by positivity)] with u h₁ h₂ h₃ h₄ ht hu k hk hl hr
  intro L t S D F b ρ
  have hu₀ := hu.1
  have ht₀ : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hZ : 0 < slideTime (17*d) t := by unfold slideTime; positivity
  obtain ⟨E,hE,h₁⟩ := h₁ _ (riseRange_pos d) k hk hl hr
  obtain ⟨E',hE',h₂⟩ := h₂ k hk hl hr _ hZ (slideTime_le ht₀ ht)
  obtain ⟨E'',hE'',h₃⟩ := h₃ k hk hl hr
  obtain ⟨E₀,hE₀,h₄⟩ := h₄ k hk hl hr
  refine ⟨(E ∪ E') ∪ (E'' ∪ E₀),(measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hE'))
      ((measureReal_union_le _ _).trans (add_le_add hE'' hE₀))).trans_eq (by ring)),?_⟩
  intro w hw M hM hM' x y j m U hx hb hy ho hfit
  change turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m at hy
  have hM₀ : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hδ' : δ/M ≤ 1 := (div_le_self hδ.le hM₀).trans
    (hmin'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htol : δ/M*L*u ≤ 1/4 := calc
    _ ≤ 1*R*u := by gcongr
    _ ≤ _ := by rw [one_mul]; exact ((lt_div_iff₀' hR').mp hu.2).le
  have hV := h₁ w (fun h => hw (Or.inl (Or.inl h))) M hM hx hb hy ho
  have hW := h₂ w (fun h => hw (Or.inl (Or.inr h))) _ (hM.trans_le hM') (hy.mono htol)
  have hδf : δ/M ≤ f := (div_le_self hδ.le hM₀).trans
    (hmin'.trans (min_le_left _ _))
  have hδe : δ/M ≤ e := (div_le_self hδ.le hM₀).trans
    (hmin'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hU := h₃ w (fun h => hw (Or.inr (Or.inl h))) (hy.mono (by gcongr))
  have hI := h₄ w (fun h => hw (Or.inr (Or.inr h))) (hy.mono (by gcongr))
  have hruns := hW.trans (slideTime_cost ht₀ he hJ)
  have hlast : ε/4*t ≤ ε/4*L*t :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hl) ht₀.le
  rw [show 80*d = 5*(16*d) by omega] at hV
  have hv := riseCharge hL ht₀ (Nat.cast_nonneg _) hN hcost hV
  have hP : 0 < longSpan (17*d) := by unfold longSpan; positivity
  have hQ : longSpan (17*d) + 1 ≤ slideSpan (17*d) := by
    unfold slideSpan
    rw [add_mul,one_mul,add_comm]
    exact Nat.add_le_add_right (Nat.mul_pos (show 0 < 4*(17*d) by omega) hP) _
  have hFN : F*((riseLength d:ℝ)+1) ≤ D/2 := by
    unfold F D
    rw [div_mul_eq_mul_div,div_right_comm _ (t^2) 2]
    exact div_le_div_of_nonneg_right hgap (sq_nonneg t)
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have htime : 4*F*slideTime (17*d) t ≤ D^2 := by
    rw [riseTime]
    change 4*F*(riseLength d*D/2) ≤ D^2
    linarith only [mul_le_mul_of_nonneg_right hFN hD.le,mul_pos hF hD]
  have hcount := groupFailures_count (ρ:=ρ) hx hb hy.1 (show 0 < s/t^2 by positivity)
    hD hF (show 0 < b by unfold b; positivity) hP hQ hM' hfit htime (riseTime_ends ht₀ hs ha)
  have hc := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast at hc
  rw [show 2*(4*(17*d)) = 8*(17*d) by omega] at hU
  have hI' : ((initialBad b D y m).card:ℝ) ≤ ε/4*L*t := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hI
    intro i hi
    obtain ⟨hi,hj,hn⟩ := mem_filter.mp hi
    have hle : b ≤ 1/((2:ℝ)^(80*d)*t^2) := by
      unfold b
      gcongr; norm_num
    exact mem_filter.mpr ⟨hi,hj,fun h => hn ⟨hle.trans h.1,h.2⟩⟩
  have hlast' := (add_le_add (add_le_add hI' hU) (hruns.trans hlast))
  refine hc.trans ((add_le_add hlast' (show _ ≤ ε/4*L*t from ?_)).trans_eq (by ring))
  exact le_trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_add_of_nonneg_left (Nat.cast_nonneg (riseLength d))) _)
    (Nat.cast_nonneg _)) hv

theorem stable_group_match {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let F := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/((2:ℝ)^(80*d)*t^2)
        let ρ := (64*(2+4*A^2/s)+2)/((2:ℝ)^(8*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ,
          0 < M → M ≤ slideSpan (17*d) →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃U : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath U (fee (linePath w) id 0) y m →
            ((groupFailures (linePath w) D F b (slideSpan (17*d)*b) ρ (A/t^4) (s/t^2)
              (longSpan (17*d)) M x j y m).card:ℝ) ≤ ε*L*t := by
  have h := group_match_of_slides hR hs hε hq (le_refl 80)
    (group_slides (G:=2+4*A^2/s) hR (by positivity) (by positivity))
  filter_upwards [h] with d hd
  refine ⟨1/2^(80*d),by positivity,?_⟩
  filter_upwards [hd] with u hu k hk hl hr
  obtain ⟨E,hE,he⟩ := hu k hk hl hr
  exact ⟨E,hE,fun w hw M hM hM' _ _ _ _ _ hx hb hy ho =>
    he w hw M hM hM' hx hb hy ho (Or.inl le_rfl)⟩

end OracleCount.GridCone

module
public import GridCounts.StableVisitChordComparison
public import GridCounts.StableVisitRateExtraSparse
public import GridCounts.StableVisitApartError
import Mathlib.Tactic

/-! # A rate gap forces two locally optimal runs on one sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The price cap uses the maximum count and width of a piece.
At the resulting scale the rival is exactly optimal in every
subchord strip, with all sites and the original signed price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_chord {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ F ≥ (1:ℝ), ∃ η > (0:ℝ),
    ∀ M ≥ 4*F, ∃ ρ > (0:ℝ), ρ ≤ ε/64 ∧ ∃ n : ℕ, 0 < n ∧
    ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ), ∀ B ≥ 8*((n:ℝ)*D₀)^2, ∃ c > (0:ℝ), c ≤ ρ ∧
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), ∃ v > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let G := ρ*L*t
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitChordComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) F (B/t^4) G t d₀ D₀ n p w := by
  filter_upwards [stable_visit_rate_extra_sparse hε (half_pos hq),eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨r,hr,a',ha',τ,hτ,d,hd,hf⟩ := stable_visit_pair_opt hR
    (by positivity : 0 < ε/256) (half_pos (half_pos hq))
  let F := (1+6*r/d)*2
  have hF : 1 ≤ F := by unfold F; linarith [show 0 < 6*r/d by positivity]
  obtain ⟨K₀,hK₀,hlaw⟩ := stable_visit_width_law hR (half_pos (half_pos hq))
  obtain ⟨η,hη,hbud⟩ := visit_bounded_budget hε hK₀ hF
  refine ⟨F,hF,η,hη,?_⟩
  intro M hM
  obtain ⟨ρ,hρ,he,n,hn,hp,hbudget⟩ := hbud M (by linarith only [hM,hF])
  obtain ⟨d₀,hd₀,a₀,ha₀,hwidth⟩ := hlaw ρ hρ
  obtain ⟨A,_,ha⟩ := hm R hR ρ hρ he
  refine ⟨ρ,hρ,he,n,hn,d₀/2,by positivity,exp (K₀/ρ),exp_pos _,?_⟩
  intro B hB
  let D₀ := exp (K₀/ρ)
  have hD₀ : 0 < D₀ := exp_pos _
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨n₀,_,c,hc,hc',C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ',v,hv,η',_,a,ha,hw⟩ :=
    ha B (lt_of_lt_of_le (by positivity) hB) (τ/4) (by positivity)
      (2*(n*D₀)^2) (by positivity) D₀ hD₀
  refine ⟨c,hc,hc'.trans (by linarith only [hρ]),C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,v,hv,min a (min a' (min a₀ ((n*D₀)^3/n))),
    lt_min ha (lt_min ha' (lt_min ha₀ (by positivity))),?_⟩
  filter_upwards [hw,hf (2*κ) (by positivity),hwidth,visit_one_precision hQ hτ hκ',
    self_mem_nhdsWithin] with u hw hf hwidth hprec hu k hk hl hR' h hh hh' hg t L G
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hL : 1 ≤ L := by
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hl)
  obtain ⟨hh₁,hh₂⟩ := le_min_iff.mp hh'
  obtain ⟨hh₂,hh₃⟩ := le_min_iff.mp hh₂
  obtain ⟨hh₃,hh₄⟩ := le_min_iff.mp hh₃
  obtain ⟨σ,hσ,hs'⟩ := hw hu k hl hR' h hh hh₁ hg
  have hβ : |σ*h| ≤ a' := by rwa [abs_mul,hσ,one_mul,abs_of_pos hh]
  have hβ' : |σ*h| ≤ a₀ := by rwa [abs_mul,hσ,one_mul,abs_of_pos hh]
  obtain ⟨U₁,hU₁,hf⟩ := hf (m*k) (NeZero.pos _) hL hR' (σ*h) hβ
  obtain ⟨U₂,hU₂,hwidth⟩ := hwidth (m*k) (NeZero.pos _) hL hR'
  let U := U₁ ∪ U₂
  have hU : lineLaw.real U ≤ q/2 := (measureReal_union_le _ _).trans
    ((add_le_add hU₁ hU₂).trans_eq (add_halves _))
  let V := toMeasurable lineLaw U
  have hV : U ⊆ V := subset_toMeasurable _ _
  refine ⟨σ,hσ,?_⟩
  intro Z hZ
  obtain ⟨E,hE,hp'₀⟩ := hs' (Z ∪ V) (hZ.union (measurableSet_toMeasurable _ _))
  refine ⟨E ∪ V,(measureReal_union_le _ _).trans ?_,?_⟩
  · have heq : lineLaw.real V = lineLaw.real U := by
      unfold V
      rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    rw [heq]
    exact (add_le_add hE hU).trans_eq (add_halves _)
  intro p hp' hz
  obtain ⟨w,hw,hcomp⟩ := hp'₀ p (fun h => hp' (.inl h)) (fun h => h.elim hz (fun h => hp' (.inr h)))
  have hw' : w ∉ U := fun h => hw (.inr (hV h))
  have hp₀ : p ∉ U := fun h => hp' (.inr (hV h))
  have hF' : F = (1+2*(3*(r/t^2))*t^2/d)*2 := by unfold F; field_simp; ring
  have hg : ρ*t ≤ G := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hρ.le hL) ht.le
  obtain ⟨hf₁,hf₂⟩ := not_or.mp hp₀
  obtain ⟨hg₁,hg₂⟩ := not_or.mp hw'
  obtain ⟨he₁,he₂⟩ := hbudget L hL t ht
  have hβ₀ : |σ*h| ≤ (n*D₀)^3/n := by rwa [abs_mul,hσ,one_mul,abs_of_pos hh]
  have hb : 3*(c*t) + ρ/4*t ≤ G := by
    apply le_trans _ hg
    linarith only [mul_le_mul_of_nonneg_right hc' ht.le]
  have hL' := zero_lt_one.trans_le hL
  refine ⟨w,fun h => hw (.inl h),hcomp.chord_ends hκ hβ (by positivity) hd hprec hσ.le hM
    hη.le hF (hf p hf₁ w hg₁) (hf w hg₁ p hf₁) hF'
    hb hg hβ' ht hK₀ hρ hd₀ hn hp
    (hwidth p hf₂) (hwidth w hg₂) he₁ he₂ (by positivity) ?_ ?_
    (visit_tube_price hu ht rfl hn' hβ₀)⟩
  · rw [div_pow,← pow_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hB (by positivity)
  rw [div_pow,← pow_mul,← mul_div_assoc]

end OracleCount.GridCone

module
public import GridCounts.StableVisitWindow
public import GridCounts.StableVisitPack
import Mathlib.Tactic

/-! # Time localization of nearly all knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take the microscopic cell multiplier to be T⁶. There are at most
H t/T⁷ deep cells. Each holds at most 1+2T⁶/d clipped credits.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem visit_credit_rate {D d H T t ε : ℝ} (hd : 0 < d) (hH : 0 < H)
    (hT : 1 ≤ T) (ht : 0 < t) (hε : 0 < ε) (he : (1+2/d)*H/ε ≤ T)
    (hl : T^6/t^2 ≤ D) (hu : D ≤ 2*(T^6/t^2)) :
    (1+D*t^2/d)*(H/T^4/√D) ≤ ε*t := by
  have hT' := zero_lt_one.trans_le hT
  have hD := lt_of_lt_of_le (by positivity : 0 < T^6/t^2) hl
  have hs : T^3/t ≤ √D := by
    apply (le_sqrt (by positivity) hD.le).mpr
    rw [div_pow,← pow_mul]
    exact hl
  have hw : 1+D*t^2/d ≤ (1+2/d)*T^6 := by
    have hn : D*t^2 ≤ 2*T^6 := (le_div_iff₀ (by positivity)).mp (by
      rw [mul_div_assoc]; exact hu)
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add (one_le_pow₀ hT) (div_le_div_of_nonneg_right hn hd.le)
  refine (mul_le_mul hw (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)
    (by positivity) (by positivity)).trans ?_
  calc
    _ = ((1+2/d)*H/T)*t := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT').mpr
      ((div_le_iff₀' hε).mp he)) ht.le

theorem stable_visit_far_at {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ β : ℝ, |β| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) y m →
          ((farVisitAt u (u*k) (B/t^2) (linePrice u β) (linePath p) y m).card:ℝ) ≤ ε*L*t := by
  obtain ⟨d,hd,g,hg,hclip⟩ := stable_bridge_clip hR (half_pos hε) (half_pos hq)
  obtain ⟨H,hH,h⟩ := stable_signed_visit_range hR (half_pos hq)
  obtain ⟨T,hT,hT',he⟩ := (eventually_ge_atTop (1:ℝ) |>.and
    ((eventually_ge_atTop ((1+2/d)*H/(ε/2))).and h)).exists
  obtain ⟨a,ha,δ,hδ,κ,hκ,M,hM,hm,hf⟩ := he
  have ht₀ := zero_lt_one.trans_le hT
  have hR' := zero_lt_one.trans_le hR
  let c := min g (δ/R)
  refine ⟨2*T^6,by positivity,min a (1/4),by positivity,c,by unfold c; positivity,?_⟩
  filter_upwards [hf,visit_scale_mesh_rate hκ hM (one_le_pow₀ hT) hm,hclip,
    self_mem_nhdsWithin] with u hf hs hclip hu k hk hl hr β hβ t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  let D := (⌈(T^6/t^2)/u⌉₊ : ℝ)*u
  have hn : 1 ≤ (⌈(T^6/t^2)/u⌉₊ : ℝ) := Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have hd' : u ≤ D := le_mul_of_one_le_left hu.le hn
  have hD := hu.trans_le hd'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  obtain ⟨hβ,hβ'⟩ := le_min_iff.mp hβ
  have hv : linePrice u β ≤ D^3/4 := by
    obtain ⟨ht₁,ht₂,_⟩ := jump_units hu (show t = _ from rfl)
    have hw : (u^3)^((2:ℝ)/5) = 1/t^6 := by
      apply (eq_div_iff (by positivity)).mpr
      rw [← ht₂] at ht₁
      convert ht₁ using 1
      ring
    have h₀ : 1/t^2 ≤ D := (div_le_div_of_nonneg_right (one_le_pow₀ hT)
      (sq_nonneg t)).trans h₁
    rw [linePrice,hw]
    refine (mul_le_mul_of_nonneg_right ((le_abs_self β).trans hβ') (by positivity : 0 ≤ 1/t^6)).trans ?_
    exact (show 1/4*(1/t^6) = (1/t^2)^3/4 by ring).trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ 3) (by norm_num))
  obtain ⟨E,hE,he⟩ := hf k hk hl hr hd' rfl h₃ h₄ h₅ β hβ hv
  obtain ⟨F,hF,hf⟩ := hclip k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp y m hy
  have hnear : c*L*u ≤ δ*u := mul_le_mul_of_nonneg_right
    ((mul_le_mul (min_le_right g (δ/R)) hr (zero_le_one.trans hl)
      (by positivity)).trans_eq (div_mul_cancel₀ _ hR'.ne')) hu.le
  have hb := he p (fun h => hp (.inl h)) (hy.mono hnear)
  have ha := hf p (fun h => hp (.inr h)) (hy.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans hl)) hu.le)) d hd le_rfl
  have hsub : farVisitAt u (u*k) (2*T^6/t^2) (linePrice u β) (linePath p) y m ⊆
      farVisitAt u (u*k) D (linePrice u β) (linePath p) y m := by
    intro i hi
    obtain ⟨hi,x,j,hx,hbest,hfar⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,x,j,hx,hbest,fun s hs => lt_of_le_of_lt ?_ (hfar s hs)⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((hy.1.visit_pack_at _ t (linePrice u β) hD hd).trans ((add_le_add ((le_abs_self _).trans ha)
      ((mul_le_mul_of_nonneg_left hb (by positivity)).trans
        (visit_credit_rate hd hH hT ht (half_pos hε) hT' h₁ h₂))).trans ?_))
  change ε/2*L*t + ε/2*t ≤ ε*L*t
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ ε*t by positivity)]

theorem stable_visit_far {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) y m →
          ((farVisitKnots u (u*k) (B/t^2) (linePath p) y m).card:ℝ) ≤ ε*L*t := by
  obtain ⟨B,hB,a,ha,δ,hδ,h⟩ := stable_visit_far_at hR hε hq
  refine ⟨B,hB,δ,hδ,?_⟩
  filter_upwards [h] with u hu k hk hl hr
  have e := hu k hk hl hr 0 (by simpa using ha.le)
  rw [show linePrice u 0 = 0 by simp [linePrice]] at e
  exact e

end OracleCount.GridCone

module

public import TameBins.CriticalUnit
public import SharpCount.SampleScale
import Mathlib.Tactic

/-!
# Three bounds on [0,1] that are uniform in the density

`tube_unif` and `robust_unif` are `dens_tube` and `dens_robust` on [0,1]. There the probability of
the interval is one, so the bound for n in `spot_sum` does not depend on the density.
`least_unif` is `oracle_risk` with its constant.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount

/-- `spot_sum` on [0,1], with T₀ before the density. -/
theorem spot_unif {Λ δ lo : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) : ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T₀ : ℝ, 2 ≤ T₀ ∧
    ∀ (f g : ℝ → ℝ) (hi : ℝ), Dens f g → Spot f lo hi 0 1 →
    ∀ (n : ℕ) (T : ℝ), T₀ ≤ T → T = (n:ℝ)^(1/3:ℝ) →
    ∀ (Good : ℕ → ℝ → Finset ℝ → Prop) (J : Set ℕ), (∀ j ∉ J, Likely (Good j) ε₀ (w^8)) →
    (∀ N : ℕ, prim f 0+N*(w^8/T) ≤ prim f 1 → ((J ∩ Set.Iio N).ncard : ℝ) ≤ T) →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, Reg f X ∧ (∀ i, 0 < f (X i)) ∧ ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ a, 1/T ≤ a → ∀ Z : Set ℝ → ℝ,
        (∀ p q r, p ≤ q → q ≤ r → Z (Ioc p r) ≤ Z (Ioc p q) + Z (Ioc q r)) →
        (∀ S, Z S ≤ max (upsTime f X B S) (tubeTime a T f X B S)) →
        (∀ (j : ℕ) (p h : ℝ), j ∉ J → h = w^8/T → p = prim f 0+j*h → 0 < h → 0 ≤ p → p+h ≤ 1 →
          1 ≤ (n:ℝ)*h → √(T*h) = w^4 → HasEnergyOn (timeCurve f X B T) p (p+h) 1 →
          Good j (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) →
          Z (Ioc p (p+h)) ≤ √((n:ℝ)*h)*w^5) →
        Z (Ioc (prim f 0) (prim f 1)) ≤ R X := by
  obtain ⟨C, hC, H⟩ := grid_sum
  have hL : 0 ≤ Λ/lo := by positivity
  have hK : 0 < C*(1+Λ/lo) := by positivity
  refine ⟨min 1 (δ/(C*(1+Λ/lo))), by positivity, min_le_left _ _, ?_⟩
  have hwδ : C*(1+Λ/lo)*min 1 (δ/(C*(1+Λ/lo))) ≤ δ := by
    rw [← le_div_iff₀' hK]; exact min_le_right _ _
  have hw : 0 < min 1 (δ/(C*(1+Λ/lo))) := by positivity
  have hw1 : min 1 (δ/(C*(1+Λ/lo))) ≤ 1 := min_le_left _ _
  generalize min 1 (δ/(C*(1+Λ/lo))) = w at hwδ hw hw1 ⊢
  intro ε₀ hε₀
  refine ⟨max 2 (max (1/w^4) (max (2/(ε₀*w^4)) (w^8))), le_max_left _ _, ?_⟩
  intro f g hi hD s n T hTm hTn Good J hG hJ
  simp only [max_le_iff] at hTm
  obtain ⟨m1, m2, m3, m4⟩ := hTm
  have hT : 0 < T := by linarith
  have hn : (n:ℝ) = T^3 := by rw [hTn]; exact root_cube n
  rw [div_le_iff₀ (by positivity)] at m2
  have h1 : 1/(T*w^4) < ε₀ := by
    rw [div_le_iff₀ (by positivity)] at m3
    rw [div_lt_iff₀ (by positivity)]; linarith [show T*(ε₀*w^4) = ε₀*(T*w^4) by ring]
  have h2 : w^8/T ≤ prim f 1 - prim f 0 := by
    rw [hD.prim_one, prim_zero, sub_zero, div_le_iff₀' hT]; linarith
  have h01 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim f x ∈ Icc (0:ℝ) 1 := by
    rw [← hD.image]; exact mem_image_of_mem _ hx
  have hc := h01 ⟨s.left, s.lt.le.trans s.right⟩
  have hd := h01 ⟨s.left.trans s.lt.le, s.right⟩
  obtain ⟨R, r1, r2, r3, r4⟩ := H Good J ε₀ w hw hw1 hG f g hD n T m1 hn (w^8/T) (prim f 0)
    (prim f 1) (Λ/lo) m2 h1 rfl hc.1 hd.2 (by linarith) hL hJ
  refine ⟨R, r1, r2, r3.trans ?_, ?_⟩
  · rw [root_sq, ← hTn]; exact mul_le_mul_of_nonneg_right hwδ (sq_nonneg T)
  · filter_upwards [r4, hD.reg n, hD.positive n] with X hX hr hpos
    refine ⟨hr, hpos, fun B hB hl a ha Z hZ hZm hZc => ?_⟩
    rw [← hTn] at hl
    refine hX B hB (interval_energy hD s hB hT hn hl) a ha Z hZ hZm fun j hj h0 h1 he hg => ?_
    have hh : 0 < w^8/T := by positivity
    refine hZc j _ _ hj rfl rfl hh h0 (h1.trans hd.2) ?_ ?_ he hg
    · rw [show (n:ℝ)*(w^8/T) = (T*w^4)^2 by rw [hn]; field_simp]; exact one_le_pow₀ m2
    · rw [show T*(w^8/T) = (w^4)^2 by field_simp, Real.sqrt_sq (by positivity)]

/-- Up-crossings against tube mass on one interval. -/
theorem tube_unif : TubeUnif := by
  classical
  intro Λ δ lo hΛ hδ hlo
  obtain ⟨w, hw, hw1, H⟩ := spot_unif hΛ hδ hlo
  obtain ⟨a₁, ha₁, hunit⟩ := unit_tube.{0} (show 0 < w^5 by positivity)
    (show 0 < w^8 by positivity)
  refine ⟨a₁*w^4, by positivity, fun a ha haa => ?_⟩
  obtain ⟨ε₀, hε₀, hlik⟩ := hunit (a/w^4) (by positivity) (by rwa [div_le_iff₀ (by positivity)])
  obtain ⟨T₀, hT₀, H⟩ := H ε₀ hε₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (large_root (max T₀ (max (1/a) 2)))
  refine ⟨n₀, fun f g hi l r hD s q1 q2 q3 n hn => ?_⟩
  let E : Finset ℝ := {prim f l, prim f r}
  have hn := hn₀ n hn
  simp only [max_le_iff] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by have : T₀ ≤ T := n1; linarith
  have hnT : (n:ℝ) = T^3 := root_cube n
  have haT : 1/T ≤ a := by
    rw [div_le_iff₀ hT]; rw [div_le_iff₀ ha] at n2; linarith [show T*a = a*T from mul_comm _ _]
  have hh : 0 < w^8/T := by positivity
  let J := {j : ℕ | ∃ e ∈ E, e ∈ Ioc (prim f 0+j*(w^8/T)) (prim f 0+j*(w^8/T)+w^8/T)}
  obtain ⟨hJf, hJc⟩ := cells_hit E hh (prim f 0)
  obtain ⟨R, r1, r2, r3, r4⟩ := H f g hi hD s n T n1 rfl (fun _ => TubeGood (a/w^4) (w^5)) J
    (fun _ _ => fun {Ω} _ {P} _ {ε τ} hm he => hlik hm he) (fun N _ => by
      refine le_trans ?_ n3
      exact_mod_cast ((Set.ncard_le_ncard inter_subset_left hJf).trans hJc).trans
        Finset.card_le_two)
  refine ⟨R, r1, r2, r3, ?_⟩
  filter_upwards [r4, ae_ne hD n l, ae_ne hD n r] with X hX hXl hXr B hB hl I hI1 hI2
  obtain ⟨hr, hpos, hX⟩ := hX
  have p1 := s.fpos ⟨q1, q2.trans q3⟩
  have p2 := s.fpos ⟨q1.trans q2, q3⟩
  let U := Ioc (prim f l) (prim f r)
  have hZ := hX B hB hl a haT (excessOn a T f X B U)
    (fun p q r h1 h2 => excessOn_add hD ha T X B measurableSet_Ioc h1 h2)
    (excessOn_le hD ha T X B U) ?_
  · have hUs : Ioc (prim f 0) (prim f 1) ∩ U = U :=
      inter_eq_right.mpr (Ioc_subset_Ioc (hD.mono q1) (hD.mono q3))
    rw [excessOn, hUs] at hZ
    change |_ - T*_| ≤ _
    rwa [ups_interval hD p1 p2 hXl hI1 hI2 hXr,
      tube_interval hD ha hT hnT (s.left.trans q1) q2 (q3.trans s.right) p1 p2]
  · intro j p h hj hh hp hh0 hp0 hp1 hnh hroot he hG
    have hc := cell_tube hD hr hpos ha hT hnT hB hp0 hh0 hp1 hnh he (by rw [hroot]; exact hG)
    have hend (e : ℝ) (heE : e ∈ E) : e ≤ p ∨ p+h < e := by
      by_contra hcon
      push Not at hcon
      exact hj ⟨e, heE, by rw [← hh, ← hp]; exact hcon⟩
    have e1 := hend (prim f l) (by simp [E])
    have e2 := hend (prim f r) (by simp [E])
    by_cases hin : prim f l ≤ p ∧ p+h < prim f r
    · have : Ioc p (p+h) ∩ U = Ioc p (p+h) :=
        inter_eq_left.mpr (Ioc_subset_Ioc hin.1 hin.2.le)
      rwa [excessOn, this]
    · have : Ioc p (p+h) ∩ U = ∅ := by
        refine Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun x hx hx' => hin ?_)
        exact ⟨e1.resolve_right fun h1 => by linarith [hx.2, hx'.1],
          e2.resolve_left fun h1 => by linarith [hx.1, hx'.2]⟩
      rw [excessOn, this, (upsTime_sub f X B).empty, (tubeTime_sub hD ha T X B).empty, sub_zero,
        abs_zero]
      positivity

/-- Few up-crossings are not β-robust. -/
theorem robust_unif : RobustUnif := by
  intro Λ δ lo hΛ hδ hlo
  obtain ⟨w, hw, hw1, H⟩ := spot_unif hΛ hδ hlo
  obtain ⟨β₀, ε₀, hβ₀, hε₀, hunit⟩ := unit_robust.{0} (show 0 < w^5 by positivity)
    (show 0 < w^8 by positivity)
  obtain ⟨T₀, hT₀, H⟩ := H ε₀ hε₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (large_root T₀)
  refine ⟨β₀, hβ₀, n₀, fun f g hi hD s n hn => ?_⟩
  have n1 := hn₀ n hn
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by have : T₀ ≤ T := n1; linarith
  have hnT : (n:ℝ) = T^3 := root_cube n
  obtain ⟨R, r1, r2, r3, r4⟩ := H f g hi hD s n T n1 rfl (fun _ => RobustGood β₀ (w^5)) ∅
    (fun _ _ => fun {Ω} _ {P} _ {ε τ} hm he => hunit β₀ hβ₀ le_rfl hm he)
    (fun N _ => by simpa using hT.le)
  refine ⟨R, r1, r2, r3, ?_⟩
  filter_upwards [r4, ae_ne hD n 0] with X hX hXc B hB hl β hβ
  obtain ⟨hr, hpos, hX⟩ := hX
  have hZ := hX B hB hl (1/T) le_rfl (fun S => weakUps β₀ X B (prim f ⁻¹' S))
    (fun p q r h1 h2 => by
      rw [← Ioc_union_Ioc_eq_Ioc h1 h2, preimage_union]
      exact_mod_cast weakUps_union β₀ X B _ _)
    (fun S => (Nat.cast_le.mpr (weakUps_le β₀ X B _)).trans (le_max_left _ _))
    (fun j p h _ _ _ hh0 _ _ hnh _ he hG => cell_robust hD hr hpos hT hnT hB hh0 hnh hβ₀ he hG)
  refine le_trans (Nat.cast_le.mpr ?_) hZ
  refine (weakUps_mono X B le_rfl hβ).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro i ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  exact (prim_mem_Ioc hD (s.fpos (left_mem_Icc.mpr s.lt.le))
    (s.fpos (right_mem_Icc.mpr s.lt.le)) _).mpr ⟨h1.1.lt_of_ne (hXc i).symm, h1.2⟩

/-- The risk bound of `oracle_risk` with its constant, then Markov's inequality. -/
theorem least_unif : LeastUnif := by
  intro L δ hδ
  refine ⟨(max L 0+2)/δ, by positivity, fun g h hL n hn1 => ?_⟩
  have := sampleLaw_prob h n
  have hn : (n:ℝ) = cube n^3 := (cube_pow n).symm
  have hT : 1 ≤ cube n := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hTp : 0 < cube n := by linarith
  have hnp : (0:ℝ) < n := by exact_mod_cast hn1
  have hc := h.dens.cheap hT hn
  rw [h.law_ext] at hc
  obtain ⟨D, hDi, hDe, hDc⟩ := hc
  have hle (X : Fin n → ℝ) : (n:ℝ) * oracleLoss g X ≤ D X := by
    obtain ⟨C, hC, hl⟩ := hDc X
    refine (mul_le_mul_of_nonneg_left ?_ hnp.le).trans hl
    rw [← hC.histLoss_cont X h.dens.cont, histLoss_ext]
    exact oracleLoss_le g X hC
  have h0 (X : Fin n → ℝ) : 0 ≤ D X :=
    (mul_nonneg hnp.le (oracleLoss_nonneg g X)).trans (hle X)
  have he : (∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv g) x ^ 2) =
      ∫ x in (0:ℝ)..1, deriv g x ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [indicator_of_mem hx]
  have h1 := markov_scale (C := max L 0+2) (Eventually.of_forall h0) hDi (hDe.trans (by
    rw [he]; gcongr; exact hL.trans (le_max_left _ _))) hTp
    (show 0 < (max L 0+2)/δ by positivity)
  rw [div_div_cancel₀ (by positivity)] at h1
  refine (measureReal_mono fun X hX => ?_).trans h1
  exact (not_le.mp hX).le.trans (hle X)

end OracleCount.LineCount

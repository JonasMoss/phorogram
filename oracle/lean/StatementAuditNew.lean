import PhiFinite
import PriceLimit
import Threshold
import Budget
import MenuLower
import SampleMenu
import MeshExcess
import FewKnots
import NoUniform
import Uniform
import Tolerance
import CountClt

/-! # Sanity checks for the statements of the newer theorems

These checks do not prove anything new. They show that hypotheses can hold, that integrals are
integrals of integrable functions, that a constant is the same in two theorems, and that a statement
is equivalent to the words in the documentation. See oracle/reviews/statement-audit-new.md. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace OracleCount.StatementAuditNew
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {l t c : ℝ} {n : ℕ}

/-- The test density 1/2 + x. -/
def lin (x : ℝ) : ℝ := 1/2 + x

theorem lin_sloped : CLT.Sloped lin := CLT.sloped_example

theorem lin_h1 : H1Density lin := lin_sloped.h1

theorem lin_ne : ∃ x ∈ Icc (0:ℝ) 1, lin x ≠ 1 := ⟨0, by simp, by norm_num [lin]⟩

theorem lin_Q : Budget.budgetQ lin ≠ ⊤ :=
  Budget.budgetQ_of_pos lin_h1 (κ := 1/2) (by norm_num) fun x hx => by
    have := hx.1; simp only [lin]; linarith

/-! ### The limit law for fine meshes -/

/-- `lawC` is not a junk value of `limUnder`: it is the only number with `PhiLaw`. -/
theorem lawC_unique (h : ScoreWeight.PhiLaw c) : c = PhiFinite.lawC :=
  tendsto_nhds_unique h PhiFinite.phi_limit

/-- It lies between all constants that `mesh_excess_order` can give. -/
theorem lawC_between {c₁ c₂ : ℝ} (h : ScoreWeight.PhiOrder c₁ c₂) :
    c₁ ≤ PhiFinite.lawC ∧ PhiFinite.lawC ≤ c₂ := by
  constructor
  · refine ge_of_tendsto PhiFinite.phi_limit ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hs : 0 < √r := Real.sqrt_pos.2 (by linarith)
    exact (div_le_iff₀' hs).1 (h r hr).1
  · refine le_of_tendsto PhiFinite.phi_limit ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hs : 0 < √r := Real.sqrt_pos.2 (by linarith)
    exact (le_div_iff₀' hs).1 (h r hr).2

/-- `menu_score_lower` in real numbers, for densities of knots that are bounded below. The left side
is above the constant of free knots if ε is small, since `lawC` and J are positive. -/
theorem score_lower_real (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop, ∀ (ρ : ℝ → ℝ) (a : ℝ), 0 < a → GridGeneral.Placement ρ a →
      ScoreWeight.freeConst f +
        (PhiFinite.lawC * (ScoreWeight.scoreJ f)^(3/2:ℝ) - ε)/√l ≤
        GridGeneral.placedConst f (deriv f) ρ l := by
  filter_upwards [PhiFinite.menu_score_lower h hne hε, eventually_gt_atTop 0] with l h1 hl ρ a ha hρ
  have h2 := h1 ρ (hρ.alloc ha.le)
  rwa [ScoreWeight.h1_placeRisk_eq h hρ ha hl,
    ENNReal.ofReal_le_ofReal_iff (ScoreWeight.placed_nonneg h hρ ha hl)] at h2

theorem score_gain_pos (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    0 < PhiFinite.lawC * (ScoreWeight.scoreJ f)^(3/2:ℝ) :=
  mul_pos PhiFinite.lawC_pos (Real.rpow_pos_of_pos (ScoreWeight.scoreJ_pos h hne) _)

/-- The rules in `menu_sample_sharp` exist, and one family of rules serves all densities. -/
theorem sharp_menu : ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (GeneralPilot.top n + 1))
    (B : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins), (∀ l, 1 < l → SampleMenu.MenuRule s l (1/√l) (B l)) ∧
    ∀ f : ℝ → ℝ, H1Density f → (¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) →
      ∃ R : ℝ → ℝ, (∀ l, 1 < l → Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, histLoss f X (B l n X) ∂sampleLaw f n) atTop (𝓝 (R l))) ∧
        Tendsto (fun l : ℝ => √l * (R l - ScoreWeight.freeConst f)) atTop
          (𝓝 (PhiFinite.lawC * (ScoreWeight.scoreJ f)^(3/2:ℝ))) := by
  obtain ⟨s, B, hB, H⟩ := SampleMenu.exists_sharp_menu
  exact ⟨s, B, hB, H _ PhiFinite.lawC_pos PhiFinite.phi_limit⟩

/-- `menu_order` with the constants of `mesh_excess_order`, as the documentation says. -/
theorem menu_order_same : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ScoreWeight.PhiOrder c₁ c₂ ∧
    ∀ f : ℝ → ℝ, H1Density f → (¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ l : ℝ in atTop, (∀ ρ, GridGeneral.Alloc ρ → ENNReal.ofReal (ScoreWeight.freeConst f +
          (c₁ * (ScoreWeight.scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
          GridGeneral.placeRisk f (deriv f) ρ l) ∧
        GridGeneral.placedConst f (deriv f) (ScoreWeight.scoreMix f l) l ≤
          ScoreWeight.freeConst f + (c₂ * (ScoreWeight.scoreJ f)^(3/2:ℝ) + ε)/√l := by
  obtain ⟨c₁, c₂, hc, hφ⟩ := MeshExcess.mesh_excess_order
  exact ⟨c₁, c₂, hc, hφ, fun _ h hne _ hε => ScoreWeight.score_order h hne hc hφ hε⟩

/-! ### Few bins -/

/-- The constant of `few_bins` can be taken as the limit in `exists_priceLaw`, and that limit is
unique. -/
theorem few_bins_same : ∃ c : ℝ, 0 < c ∧ PriceLimit.PriceLaw c ∧
    (∀ c', PriceLimit.PriceLaw c' → c' = c) ∧
    ∀ f : ℝ → ℝ, H1Density f → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → Budget.budgetQ f ≠ ⊤ →
      Tendsto (fun l : ℝ => l^5 * (Budget.budgetG f l - Tolerance.oracleC f)) atTop
        (𝓝 (5^5/6^6 * c^6 * (Budget.budgetQ f).toReal^6)) ∧
      0 < 5^5/6^6 * c^6 * (Budget.budgetQ f).toReal^6 := by
  obtain ⟨c, hc, hP⟩ := PriceLimit.exists_priceLaw
  refine ⟨c, hc, hP, fun c' h' => tendsto_nhds_unique h' hP, fun f h hne hQ =>
    ⟨PriceLimit.few_limit hP h hne hQ, ?_⟩⟩
  have := PriceLimit.q_pos h hne hQ
  positivity

/-- The maximizers T in `few_bins` exist, and they are positive. -/
theorem maximizers_exist (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ T : ℝ → ℝ, ∀ l, 0 < l → 0 < T l ∧
      ∀ s, 0 ≤ s → Budget.priceG f s - l*s ≤ Budget.priceG f (T l) - l*T l := by
  have h1 (l : ℝ) : ∃ t, 0 < l → 0 < t ∧
      ∀ s, 0 ≤ s → Budget.priceG f s - l*s ≤ Budget.priceG f t - l*t := by
    by_cases hl : 0 < l
    · obtain ⟨t, ht, hm⟩ := Budget.priceG_max h hl
      exact ⟨t, fun _ => ⟨Tolerance.max_pos h hne hl ht hm, hm⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose T hT using h1
  exact ⟨T, hT⟩

/-- The integrand of the shape theorem is integrable, so its limit 0 is not a junk value. The density
of the bins has mass l. -/
theorem shape_genuine (h : H1Density f) (hQ : Budget.budgetQ f ≠ ⊤) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → Budget.priceG f s - l*s ≤ Budget.priceG f t - l*t) :
    Integrable (fun x => |Budget.binDens f t x / l -
      |deriv f x|^(2/3:ℝ) * f x^(-(1/6):ℝ) / (Budget.budgetQ f).toReal|) unitVol ∧
    ∫ x in (0:ℝ)..1, Budget.binDens f t x = l :=
  ⟨(((PriceLimit.binDens_integrable h hQ ht).div_const l).sub
    ((PriceLimit.qDens_unit h hQ).div_const _)).abs,
    (Budget.priceG_hasDeriv h ht).unique (Budget.priceG_slope h ht hm)⟩

/-- All hypotheses of `few_bins` hold for 1/2 + x. -/
example : ∃ c : ℝ, 0 < c ∧ Tendsto (fun δ : ℝ => δ^(1/5:ℝ) * Tolerance.needL lin δ) (𝓝[>] 0)
    (𝓝 (5/6^(6/5:ℝ) * (c * (Budget.budgetQ lin).toReal)^(6/5:ℝ))) := by
  obtain ⟨c, hc, H⟩ := PriceLimit.few_bins
  exact ⟨c, hc, (H lin lin_h1 lin_ne lin_Q).2.2⟩

/-! ### Threshold and budget -/

/-- The means in `budget_tendsto` and `few_knots` are means of integrable functions. -/
theorem budget_genuine (h : H1Density f) (hn : 0 < n) (K : ℕ) :
    Integrable (fun X => Budget.budgetLoss f X K) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  obtain ⟨D, -, hD⟩ := Budget.budgetLoss_bdd h
  refine Integrable.of_bound (Budget.measurable_budgetLoss h hn K).aestronglyMeasurable D
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (Budget.budgetLoss_nonneg f X K)]
  exact hD n hn X K

/-- The same for `priced_tendsto`. -/
theorem priced_genuine (h : H1Density f) (hn : 0 < n) (ht : 0 ≤ t) :
    Integrable (Budget.pricedLoss (n := n) f t) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  obtain ⟨D, -, hD⟩ := Budget.pricedLoss_bdd h ht
  refine Integrable.of_bound (Budget.pricedLoss_meas h ht hn).aestronglyMeasurable (D*n)
    (ae_of_all _ fun X => ?_)
  have h0 : 0 ≤ Budget.pricedLoss f t X := Real.iInf_nonneg fun B => by
    have := histLoss_nonneg f X B.1; positivity
  rw [Real.norm_of_nonneg h0]
  exact hD n hn X

/-- The supremum in the definition of G is the supremum of a bounded set and is attained. -/
theorem budgetG_attained (h : H1Density f) (hl : 0 < l) : ∃ t, 0 ≤ t ∧
    Budget.budgetG f l = Budget.priceG f t - l*t := by
  obtain ⟨t, ht, hm⟩ := Budget.priceG_max h hl
  exact ⟨t, ht, Budget.budgetG_eq ht hm⟩

/-- **L_K / L_* → 1 in probability if and only if K_n / n^{1/3} → ∞**, for the ratio itself. A ratio
with K = 0 is a junk 0, and so is one with L_* = 0. Neither is close to 1. -/
theorem threshold_ratio (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (K : ℕ → ℕ) :
    (∀ ε : ℝ, 0 < ε → WHP f fun n X =>
      |Budget.budgetLoss f X (K n) / oracleLoss f X - 1| ≤ ε) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  have mono {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : WHP f P) (hPQ : ∀ n X, P n X → Q n X) :
      WHP f Q := fun δ hδ => (hP δ hδ).mono fun n ⟨E, h1, h2, h3⟩ =>
        ⟨E, h1, h2, fun X hX => hPQ n X (h3 X hX)⟩
  rw [← Threshold.threshold_iff h hne K]
  constructor
  · intro H δ hδ
    refine mono (H (min (δ/2) (1/2)) (by positivity)) fun n X h1 => ?_
    have h2 := h1.trans (min_le_left _ _)
    have h3 := h1.trans (min_le_right _ _)
    rcases Nat.eq_zero_or_pos (K n) with hK | hK
    · rw [hK, Budget.budgetLoss_zero, zero_div] at h3; norm_num at h3
    have hL : 0 < oracleLoss f X := by
      refine (oracleLoss_nonneg f X).lt_of_ne fun h0 => ?_
      rw [← h0, div_zero] at h3; norm_num at h3
    have := Budget.budget_nonempty hK
    have h4 : Budget.budgetLoss f X (K n) < (1+δ) * oracleLoss f X := by
      have h5 := (abs_le.1 h2).2
      rw [sub_le_iff_le_add, div_le_iff₀ hL] at h5
      nlinarith [mul_pos hδ hL]
    obtain ⟨⟨C, h5, h6⟩, h7⟩ := exists_lt_of_ciInf_lt h4
    exact ⟨C, h5, h6, h7.le⟩
  · intro H ε hε
    obtain ⟨a, ha, h1⟩ := Threshold.oracle_floor h hne
    refine WHP.transfer ((H ε hε).and (WHP.of_mostly fun _ hη => h1.mostly hη)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X ⟨⟨C, h5, h6, h7⟩, h8⟩
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hL : 0 < oracleLoss f X := by
      by_contra! h0
      have : 0 < a * (n:ℝ)^(1/3:ℝ) := by positivity
      nlinarith
    have : Nonempty {B : Bins // FreePartition B ∧ B.card ≤ K n} := ⟨⟨C, h5, h6⟩⟩
    have h9 : oracleLoss f X ≤ Budget.budgetLoss f X (K n) :=
      le_ciInf fun B => oracleLoss_le f X B.2.1
    have h10 := (Budget.budgetLoss_le f X h5 h6).trans h7
    rw [abs_le]
    constructor
    · have := (one_le_div hL).2 h9; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hL]; linarith

/-! ### Few knots -/

/-- The means in the infimum over menus in `few_knots` are means of integrable functions. -/
theorem menus_genuine (h : H1Density f) (hn : 0 < n) {K : ℕ} {p : ℕ → ℝ}
    (hp : GridGeneral.Mesh p K) :
    Integrable (fun X => knotLoss f X (GridGeneral.meshSet p K)) (sampleLaw f n) :=
  FewKnots.menu_integrable h hn hp

/-! ### Menus from the sample -/

/-- `random_menu` with convergence in L¹ in the usual sense. The placements must be bounded below by
one constant c > 0, and the two functions of the sample must be measurable. -/
theorem random_menu_l1 {g r : ℝ → ℝ} {G : ℕ → ℕ} (hD : Dens f g)
    (hr : GridGeneral.Placement r c) (hc : 0 < c) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
    {R : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hR : ∀ n X, GridGeneral.Placement (R n X) c)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun X => knotLoss f X (GridGeneral.placed (R n X) (G n))) (sampleLaw f n))
    (hi : ∀ᶠ n in atTop, Integrable (fun X => GridGeneral.l1 (R n X) r) (sampleLaw f n))
    (h0 : Tendsto (fun n => ∫ X, GridGeneral.l1 (R n X) r ∂sampleLaw f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (GridGeneral.placed (R n X) (G n)) ∂sampleLaw f n) atTop
      (𝓝 (GridGeneral.placedConst f g r l)) :=
  (SampleMenu.random_menu hD hr hc hl hG hR hm
    (fun _ _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _) hi h0
    fun η hη => ⟨η, hη, .of_forall fun _ _ h => h⟩).2

/-! ### Uniform sharpness -/

/-- 1/2 + x is in the Hölder class with α = 1 and L = 1, and it has the value 3/2. -/
theorem lin_holder : Uniform.HolderDensity 1 1 lin (fun _ => 1) where
  nonneg x hx := by have := hx.1; simp only [lin]; linarith
  mass := lin_sloped.mass
  deriv x _ := ((hasDerivAt_id x).const_add (1/2)).hasDerivWithinAt
  bound _ _ := by simp
  holder x _ y _ := by simp

/-- One density is a compact set in H¹[0,1]. -/
theorem singleton_compact (f : ℝ → ℝ) : Uniform.CompactH1 {f} := by
  intro u hu
  refine ⟨f, rfl, id, strictMono_id, ?_⟩
  have h1 (k : ℕ) : u k = f := hu k
  simp [h1, Uniform.h1Dist, sqDist]

/-- The hypotheses of `uniform_holder` and `uniform_compact` hold together for the rule of
`uniform_rule`, and the conclusion holds for 1/2 + x. -/
example : ∃ s B, FittedRule s B ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    Uniform.SharpWithin ε lin n (B n) := by
  obtain ⟨s, B, hR, -⟩ := Uniform.uniform_rule
  refine ⟨s, B, hR, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Uniform.uniform_holder hR one_pos 1 (η := 1/2) (by norm_num) hε
  exact ⟨N, fun n hn => hN n hn _ _ lin_holder ⟨1, by simp, by norm_num [lin]⟩⟩

example : ∃ s B, FittedRule s B ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    Uniform.SharpWithin ε lin n (B n) := by
  obtain ⟨s, B, hR, -⟩ := Uniform.uniform_rule
  refine ⟨s, B, hR, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Uniform.uniform_compact hR (S := {lin}) (by rintro _ rfl; exact lin_h1)
    (singleton_compact lin) (by rintro _ rfl; exact lin_ne) hε
  exact ⟨N, fun n hn => hN n hn _ rfl⟩

/-! ### Tolerance -/

/-- `leastBins` is the older `binsNeeded`. -/
theorem leastBins_eq (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) :
    Tolerance.leastBins f X τ = binsNeeded f X τ := rfl

/-- Tolerances as in `needed_small`, in both ranges. -/
theorem tolerances_exist : ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, τ n ≤ 1 * (n:ℝ)^(-(7/3):ℝ) := by
  have hz : ∀ᶠ n : ℕ in atTop, (if n = 0 then 1 else (n:ℝ)^(-(7/3):ℝ)) = (n:ℝ)^(-(7/3):ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn using ite_eq_right hn.ne'
  refine ⟨fun n => if n = 0 then 1 else (n:ℝ)^(-(7/3):ℝ), fun n => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact one_pos
    · have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity
  · have h1 := (tendsto_rpow_neg_atTop (show (0:ℝ) < 5/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [hz, eventually_gt_atTop 0] with n h2 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [h2, Function.comp_apply, ← Real.rpow_add hn']; norm_num
  · filter_upwards [hz] with n h2
    rw [h2, one_mul]

/-! ### The normal limit of the count -/

/-- The counts are square integrable, so mean and variance are genuine. -/
theorem count_genuine {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hc : CLT.IsExtreme count)
    (h : H1Density f) (n : ℕ) : MemLp (count f n) 2 (sampleLaw f n) := by
  have := h.prob
  exact hc.memLp h n

/-- **The number v is the same** in `count_clt`, `count_clt_pieces`, `count_clt_normal`,
`count_clt_peak` and `count_clt_smooth`. The statements only say that each has some v. All cover
1/2 + x, and a limit is unique. -/
theorem same_v : ∃ v : ℝ, 0 < v ∧
    (∀ v' : ℝ, (∀ f, CLT.Sloped f → ContDiff ℝ 1 f → ∀ count, CLT.IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v')) → v' = v) ∧
    (∀ v' : ℝ, (∀ f, CLT.PieceSmooth f → ∀ count, CLT.IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v')) → v' = v) ∧
    (∀ v' : ℝ, (∀ f, CLT.PeakSmooth f → ∀ count, CLT.IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v')) → v' = v) ∧
    ∀ v' : ℝ, (∀ f f' f'' : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, 0 < f x) → (∫ x in (0:ℝ)..1, f x) = 1 →
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
      (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x) →
      (∀ x ∈ Icc (0:ℝ) 1, f' x = 0 → f'' x ≠ 0) →
      Tendsto (fun n : ℕ => Var[loCount (n := n) f; sampleLaw f n]/n) atTop (𝓝 v')) → v' = v := by
  obtain ⟨v, hv, H⟩ := CLT.count_clt
  have hC : ContDiff ℝ 1 lin := by unfold lin; fun_prop
  have hlo : CLT.IsExtreme fun f _ X => loCount f X := .inl rfl
  have h0 := H lin lin_sloped hC _ hlo
  have hp : CLT.PieceSmooth lin := CLT.PieceSmooth.of_sloped lin_sloped hC
  refine ⟨v, hv, fun v' h => tendsto_nhds_unique (h _ lin_sloped hC _ hlo) h0,
    fun v' h => tendsto_nhds_unique (h _ hp _ hlo) h0,
    fun v' h => tendsto_nhds_unique (h _ hp.peak _ hlo) h0, fun v' h =>
    tendsto_nhds_unique (h lin (fun _ => 1) (fun _ => 0) lin_sloped.pos lin_sloped.mass
      lin_holder.deriv (fun x _ => (hasDerivAt_const x 1).hasDerivWithinAt)
      fun _ _ h1 => absurd h1 one_ne_zero) h0⟩

end OracleCount.StatementAuditNew

open OracleCount.StatementAuditNew
#print axioms lin_sloped
#print axioms lin_h1
#print axioms lin_ne
#print axioms lin_Q
#print axioms lawC_unique
#print axioms lawC_between
#print axioms score_lower_real
#print axioms score_gain_pos
#print axioms sharp_menu
#print axioms menu_order_same
#print axioms few_bins_same
#print axioms maximizers_exist
#print axioms shape_genuine
#print axioms budget_genuine
#print axioms priced_genuine
#print axioms budgetG_attained
#print axioms threshold_ratio
#print axioms menus_genuine
#print axioms random_menu_l1
#print axioms lin_holder
#print axioms singleton_compact
#print axioms leastBins_eq
#print axioms tolerances_exist
#print axioms count_genuine
#print axioms same_v

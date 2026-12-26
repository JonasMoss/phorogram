module
public import Penalised.FastLongResponse
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

/-! Pressure secants for the long-bin response. Use the supremum convention
and a tilt adding u times the observable. A minimisation problem can be
negated. Only three values of each approximating pressure are required. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse
open Filter Topology

/-- An ε-maximiser at zero tilt supports the pressure up to ε. -/
def Supports (P : ℝ → ℝ) (J ε : ℝ) : Prop :=
  ∀ u, P 0 + u * J ≤ P u + ε

theorem supports_of_near {ι : Type*} {score obs : ι → ℝ} {P : ℝ → ℝ}
    {i : ι} {ε : ℝ}
    (major : ∀ u j, score j + u * obs j ≤ P u)
    (near : P 0 ≤ score i + ε) : Supports P (obs i) ε := by
  intro u
  linarith [major u i]

/-- The additive term c can depend on price but must be common to all
three tilts. A separately known affine term has slope a. -/
def Approximates (P Q : ℝ → ℝ) (h c a δ : ℝ) : Prop :=
  ∀ u : ℝ, (u = 0 ∨ u = h ∨ u = -h) → |P u - (Q u + c + u * a)| ≤ δ

def secant (Q : ℝ → ℝ) (h : ℝ) := (Q h - Q (-h)) / (2 * h)

def radius (Q : ℝ → ℝ) (h ε δ : ℝ) :=
  (Q h + Q (-h) - 2 * Q 0 + 2 * ε + 4 * δ) / (2 * h)

theorem pressure_secant {P Q : ℝ → ℝ} {J ε h c a δ : ℝ}
    (hh : 0 < h) (hs : Supports P J ε) (hq : Approximates P Q h c a δ) :
    |J - (a + secant Q h)| ≤ radius Q h ε δ := by
  have hz := (abs_le.mp (hq 0 (Or.inl rfl))).1
  have hp := (abs_le.mp (hq h (Or.inr (Or.inl rfl)))).2
  have hm := (abs_le.mp (hq (-h) (Or.inr (Or.inr rfl)))).2
  unfold secant radius
  rw [abs_le]
  constructor <;> field_simp <;> linarith [hs h, hs (-h)]

/-- Two prices with independent error allowances. The additive corrections
cancel even if the two pressures have different rare-mark contributions. -/
theorem pressure_response {P Q P₀ Q₀ : ℝ → ℝ} {J ε h c a δ J₀ ε₀ c₀ a₀ δ₀ : ℝ}
    (hh : 0 < h) (hs : Supports P J ε) (hq : Approximates P Q h c a δ)
    (hs₀ : Supports P₀ J₀ ε₀) (hq₀ : Approximates P₀ Q₀ h c₀ a₀ δ₀) :
    |(J₀ - J) - ((a₀ - a) + secant (fun u => Q₀ u - Q u) h)| ≤
      radius Q₀ h ε₀ δ₀ + radius Q h ε δ := by
  have he : (J₀ - J) - ((a₀ - a) + secant (fun u => Q₀ u - Q u) h) =
      (J₀ - (a₀ + secant Q₀ h)) - (J - (a + secant Q h)) := by
    unfold secant
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (pressure_secant hh hs₀ hq₀)
    (pressure_secant hh hs hq))

/-- Use fixed h first, then let it shrink. Here w can be L/(1+|s|),
J the selected corrected count and target its model prediction. The
bound K must work simultaneously for all small fixed h. -/
theorem pressure_limit {P Q : ℕ → ℝ → ℝ} {J ε c a δ w target : ℕ → ℝ}
    {K : ℝ} (hk : 0 < K)
    (hw : ∀ᶠ n in atTop, 0 ≤ w n)
    (hs : ∀ᶠ n in atTop, Supports (P n) (J n) (ε n))
    (hq : ∀ h : ℝ, 0 < h → h < 1 → ∀ᶠ n in atTop,
      Approximates (P n) (Q n) h (c n) (a n) (δ n))
    (hmodel : ∀ h : ℝ, 0 < h → h < 1 → ∀ᶠ n in atTop,
      w n * (radius (Q n) h (ε n) (δ n) +
        |a n + secant (Q n) h - target n|) ≤ K * h) :
    Tendsto (fun n => w n * (J n - target n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨h, hh, hsmall⟩ := exists_between (show 0 < min 1 (η / K) by positivity)
  obtain ⟨h₁, hη'⟩ := lt_min_iff.mp hsmall
  filter_upwards [hw, hs, hq h hh h₁, hmodel h hh h₁] with n hwn hsn hqn hmn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hwn]
  refine lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left ?_ hwn) hmn) ?_
  · exact (abs_sub_le _ (a n + secant (Q n) h) _).trans
      (add_le_add (pressure_secant hh hsn hqn) le_rfl)
  · rw [mul_comm]
    exact (lt_div_iff₀ hk).mp hη'

/-- The Brownian parameter for price p at a local cubic tilt v. -/
def clock (L p v : ℝ) := Real.sqrt (L / ((L + v) * p))

/-- The lower-price forward tilt and higher-price backward tilt give
ordered slopes. This part of the comparison needs no curvature bound. -/
theorem ordered_tilts {L p q a : ℝ} {F : ℝ → ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hl : a < L)
    (gap : (L+a)*p < (L-a)*q)
    (hf : ConcaveOn ℝ (Set.Ici 0) F) :
    (F (clock L p 0) - F (clock L p a)) / (clock L p 0 - clock L p a) ≤
    (F (clock L q (-a)) - F (clock L q 0)) / (clock L q (-a) - clock L q 0) := by
  have hL := ha.trans hl
  have hsub : 0 < L + -a := by linarith
  have h₁ : clock L q 0 < clock L q (-a) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    exact div_lt_div_of_pos_left hL (by positivity)
      (mul_lt_mul_of_pos_right (by linarith) hq)
  have h₂ : clock L q (-a) < clock L p a := by
    apply Real.sqrt_lt_sqrt (by positivity)
    exact div_lt_div_of_pos_left hL (by positivity) (by simpa [sub_eq_add_neg] using gap)
  have h₃ : clock L p a < clock L p 0 := by
    apply Real.sqrt_lt_sqrt (by positivity)
    exact div_lt_div_of_pos_left hL (by positivity)
      (mul_lt_mul_of_pos_right (by linarith) hp)
  exact (hf.slope_anti_adjacent (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h₂ h₃).trans
    (hf.slope_anti_adjacent (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h₁ h₂)

end OracleCount.Penalised.Extreme.Fast.LongResponse

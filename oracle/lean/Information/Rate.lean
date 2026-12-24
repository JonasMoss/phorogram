module

public import Information.Achieve
public import Information.Positive
public import Information.Realize

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology
namespace OracleCount.Information
open SharpRisk GeneralPilot
noncomputable section

/-- A finite-sample budget predicate takes n, nats and normalized expected risk. -/
abbrev Plan := ℕ → ℝ → ℝ → Prop
def attainable (P : Plan) (r : ℝ) : Set ℝ :=
  {R | ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P n (widthScale n*(r+ε)) (R+ε)}

def profile (P : Plan) (r : ℝ) : ℝ := sInf (attainable P r)

def D (f : ℝ → ℝ) := profile (fits f)
def Dmenu (f : ℝ → ℝ) := profile (menuBound f)

variable {f : ℝ → ℝ} {r s R : ℝ} {n : ℕ}

theorem menu_mono {b b' L L' : ℝ} (h : menuBound f n b L) (hb : b ≤ b') (hl : L ≤ L') :
    menuBound f n b' L' := by
  obtain ⟨m,hf,hc,F,hi,hg,he⟩ := h
  exact ⟨m,hf,hc.trans hb,F,hi,hg,he.trans hl⟩

theorem fits_mono {b b' L L' : ℝ} (h : fits f n b L) (hb : b ≤ b') (hl : L ≤ L') :
    fits f n b' L' := by
  obtain ⟨Y,m,ρ,hρ,bins,hx,hk,hp,hs,hi,hc,he⟩ := h
  exact ⟨Y,m,ρ,hρ,bins,hx,hk,hp,hs,hi,hc.trans hb,he.trans hl⟩

theorem baseline_mem (hf : H1Density f) (hr : 0 ≤ r) :
    baseline f ∈ attainable (menuBound f) r := by
  intro ε he
  filter_upwards [deterministic_upper hf he] with n hn
  exact menu_mono hn (by unfold widthScale; positivity) le_rfl

theorem small_budget (hf : H1Density f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ b L : ℝ, fits f n b L → b ≤ widthScale n * δ →
      baseline f - ε ≤ L := by
  obtain ⟨δ,hδ,h⟩ := small_rate_expected hf (classical_floor hf) ε he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn0
  rintro b L ⟨Y,m,ρ,hρ,bins,hx,hk,hp,hs,hi,hc,hl⟩ hb
  have hw : 0 < widthScale n := by unfold widthScale; positivity
  exact (hn ρ bins hx hk hp hs hi ((div_le_iff₀ hw).mpr
    (hc.trans (hb.trans_eq (mul_comm _ _))))).trans hl

theorem positive_mem (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hr : 0 < r) :
    ∃ L < baseline f, L ∈ attainable (menuBound f) r := by
  obtain ⟨δ,hδ,h⟩ := positive_rate_menu hf (J_pos hf hne) hr
  refine ⟨_, sub_lt_self _ hδ, ?_⟩
  intro ε he
  filter_upwards [h] with n hn
  exact menu_mono hn (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le)
    (by unfold widthScale; positivity)) (le_add_of_nonneg_right he.le)

/-- No fixed positive saving with an arbitrarily small budget coefficient. -/
theorem near_zero (hf : H1Density f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r < δ, ∀ L ∈ attainable (fits f) r, baseline f - ε ≤ L := by
  obtain ⟨δ,hδ,h⟩ := small_budget hf he
  refine ⟨δ,hδ,?_⟩
  intro r hr L hL
  by_contra! h'
  let u := min (δ-r) ((baseline f-ε-L)/2)
  have hu : 0 < u := lt_min (sub_pos.mpr hr) (half_pos (sub_pos.mpr h'))
  obtain ⟨n,hn,hl⟩ := (h.and (hL u hu)).exists
  have hr' : r+u ≤ δ := by linarith [show u ≤ δ-r from min_le_left _ _]
  have hh := hn _ _ hl (mul_le_mul_of_nonneg_left hr' (by unfold widthScale; positivity))
  linarith [show u ≤ (baseline f-ε-L)/2 from min_le_right _ _]

/-- Every budget sequence that eventually dominates a positive multiple of n^(1/3)
admits a sequence of finite menus with a uniform strict gain, and conversely. -/
def Beats (P : Plan) (b : ℕ → ℝ) (L : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, P n (b n) (L-ε)
def PositiveRate (b : ℕ → ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, widthScale n*r ≤ b n

theorem sufficient (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {b : ℕ → ℝ} (hb : PositiveRate b) : Beats (menuBound f) b (baseline f) := by
  obtain ⟨r,hr,h⟩ := hb
  obtain ⟨ε,he,hε⟩ := positive_rate_menu hf (J_pos hf hne) hr
  refine ⟨ε,he,?_⟩
  filter_upwards [h,hε] with n hn h1
  exact menu_mono h1 hn le_rfl

theorem necessary (hf : H1Density f) {b : ℕ → ℝ} (hb : Beats (fits f) b (baseline f)) :
    PositiveRate b := by
  obtain ⟨ε,he,h⟩ := hb
  obtain ⟨δ,hδ,h'⟩ := small_budget hf (half_pos he)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,h'] with n hn h1
  by_contra! h2
  linarith [h1 _ _ hn h2.le]

end
end OracleCount.Information

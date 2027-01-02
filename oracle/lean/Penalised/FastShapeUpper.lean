module
public import Penalised.FastShapeSeparation
public import Penalised.FastShapeSplit
public import Penalised.FastShapeHeight
public import Penalised.FastScanDominate
import Mathlib.Tactic

/-! A bin meeting the interior of a sloping tile cannot be too long.
The argument compares the actual criterion against a split leaving
a nonempty remainder on each side, even for a bin that extends beyond
the tile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeUpper
open MeasureTheory Set Filter Real Topology ShapeSeparation ScanSampleRate

variable {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {D : Bins}
  {s b U α w h B K p q L z l r t : ℝ}

def sufficient (α b U s B : ℝ) : Prop :=
  1 ≤ B ∧ 8*(2*U)^α + 2 ≤ ShapeSplit.curvature α (b/2) (2*U)*(s/2)^2 * B^3/2

theorem exists_size (α : ℝ) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s) :
    ∃ B, sufficient α b U s B := by
  have hc := ShapeSplit.curvature_pos α (show 0 < b/2 by positivity)
    (show b/2 ≤ 2*U by linarith)
  have hm : 0 < ShapeSplit.curvature α (b/2) (2*U)*(s/2)^2 := by positivity
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).const_mul_atTop hm
  obtain ⟨B,hl,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (eventually_ge_atTop (2*(8*(2*U)^α+2))))).exists
  exact ⟨B,hl,by linarith⟩

theorem deterministic (hfit : NearMax w 1 (criterion α z X) D)
    (ha : 0 ≤ α) (hb : 0 < b) (hs : 0 < s) (hz : z ∈ Icc 0 (2*L)) (hL : 1 ≤ L)
    (hh : 0 < h) (hc : (n:ℝ)*h^3 = L) (hw : 0 < w) (hw' : w ≤ h)
    (hB : sufficient α b U s B) (henv : ShapeHeight.Heights f X w b U K)
    (hgap : ∀ a, p ≤ a → a+B*h+B*h ≤ q →
      s/2*(B*h) ≤ |sampleHeight X (a+B*h) (a+B*h+B*h) - sampleHeight X a (a+B*h)|)
    (he : (l,r) ∈ D) (ht : t ∈ Icc l r)
    (hp : p ≤ t-3*(B*h)) (hq : t+3*(B*h) ≤ q) : r-l < 8*(B*h) := by
  by_contra! htoo
  have hd := hw'.trans (le_mul_of_one_le_left hh.le hB.1)
  obtain ⟨a,ha₁,ha₂,hl,hr⟩ := locate (hw.trans_le hd) ht htoo hp hq
  obtain ⟨h₀,_,h₁⟩ := hfit.valid.1.proper (l,r) he
  change 0 ≤ l at h₀
  change r ≤ 1 at h₁
  have height (u v) (hu : 0 ≤ u) (hv : v ≤ 1) (hw : w ≤ v-u) :=
    (henv u v hu hv hw).2.2
  have hg := hgap a ha₁ ha₂
  rw [abs_sub_comm] at hg
  have high := ShapeSplit.near hfit he ha hz.1 (half_pos hb) (half_pos hs).le hw
    hd (hd.trans hl) (show B*h ≤ a+B*h-a by linarith)
    (show B*h ≤ a+B*h+B*h-(a+B*h) by linarith) (hd.trans hr)
    (height _ _ h₀ h₁ (hfit.valid.2 _ he))
    (height _ _ h₀ (by linarith) (hd.trans hl))
    (height _ _ (by linarith) (by linarith) (by linarith))
    (height _ _ (by linarith) (by linarith) (by linarith))
    (height _ _ (by linarith) h₁ (hd.trans hr)) hg
  have hu : 0 < 2*U := lt_of_lt_of_le (half_pos hb)
    (le_trans (height _ _ h₀ h₁ (hfit.valid.2 _ he)).1 (height _ _ h₀ h₁ (hfit.valid.2 _ he)).2)
  have hlow := mul_le_mul_of_nonneg_right hB.2 (zero_le_one.trans hL)
  rw [← hc] at hlow
  have hx := mul_le_mul_of_nonneg_right hz.2 (rpow_pos_of_pos hu α).le
  rw [← hc] at hx hL
  linarith only [high,hlow,hx,hL]

/-- One event per enlargement works for *all* prices up to twice the level,
all one-unit near maximisers, and even bins crossing the edge of the slope. -/
theorem uniform {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}
    (reg : Regime u N V H W) (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s) :
    ∃ B, 1 ≤ B ∧ ∀ M : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ {f g : ℝ → ℝ} {p q : ℝ},
    Dens f g → Slopes f b U → 0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ M*H i → Steep f p q s →
    ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) (N i)).real E ≤ C/(V i)^6 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) (N i), X ∉ E → ∀ {z : ℝ} {D : Bins},
        z ∈ Icc 0 (2*V i) → NearMax (W i) 1 (criterion α z X) D →
        ∀ l r, (l,r) ∈ D → ∀ t ∈ Icc l r, p ≤ t-3*(B*H i) → t+3*(B*H i) ≤ q →
        r-l < 8*(B*H i) := by
  obtain ⟨B,hB⟩ := exists_size α hb hu hs
  refine ⟨B,hB.1,fun M => ?_⟩
  obtain ⟨C,hC,hg⟩ := ShapeSeparation.uniform reg hs (zero_lt_one.trans_le hB.1) (U*M)
  obtain ⟨K,hK,hk⟩ := ShapeHeight.eventual_dens reg hb (hb.trans_le hu) 6
  refine ⟨C+K,by linarith,?_⟩
  filter_upwards [hg,hk,reg.pos_w,reg.pos,reg.cube,reg.width_eq,
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one),
    reg.level.eventually (eventually_ge_atTop 1)] with i hg hk hw hh hc he hh₁ hL
    f g p q hf hfu hp hpq hq hM ht
  have hw' : W i ≤ H i := by
    rw [he]
    exact mul_le_of_le_one_right hh.le (ScanDominate.width_le_one hL)
  have hn : V i ≤ (N i : ℝ) := by
    rw [← hc]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hh.le hh₁.le)
  have hm := (hfu p q hp hpq hq).2.trans
    (mul_le_mul_of_nonneg_left hM (hb.trans_le hu).le)
  obtain ⟨E,he',hE,hgood⟩ := hg hf hp hpq hq (hm.trans_eq (by ring)) ht
  obtain ⟨hF,hheight⟩ := hk hf hfu
  refine ⟨E ∪ ShapeHeight.exceptional f (N i) (W i) b U 6,
    he'.union (ShapeHeight.exceptional_meas ..),?_,?_⟩
  · rw [add_div]
    refine (measureReal_union_le ..).trans (add_le_add hE (hF.trans ?_))
    have hv := zero_lt_one.trans_le hL
    gcongr
  filter_upwards [hgood] with X hX hne z D hz hd l r hbin t hmem hl hr
  exact deterministic hd ha hb hs hz hL hh hc hw hw' hB
    (hheight X (fun h => hne (.inr h))) (hX (fun h => hne (.inl h))) hbin hmem hl hr

end OracleCount.Penalised.Extreme.Fast.ShapeUpper

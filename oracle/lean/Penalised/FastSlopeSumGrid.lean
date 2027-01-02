module
public import Penalised.FastSlopeSumAverage
import Mathlib.Tactic

/-! Slopes covered by full blocks with margins for exact boundary insertion. A one-sided quadrature inequality works for either sign of tilt. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumGrid
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}

def Separate (G : Finset ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, x ≠ y → x+t ≤ y ∨ y+t ≤ x

def cuts (G : Finset ℝ) (t : ℝ) := G ∪ G.image (fun x => x+t)

theorem mem_cuts {G : Finset ℝ} : x ∈ cuts G t ↔ ∃ y ∈ G, x = y ∨ x = y+t := by
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ⟨x,h,Or.inl rfl⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact ⟨y,hy,Or.inr rfl⟩
  rintro ⟨y,hy,rfl|rfl⟩
  · exact Finset.mem_union_left _ hy
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)

structure Grid (G : Finset ℝ) (a b t : ℝ) : Prop where
  inside : ∀ x ∈ G, a < x ∧ x+t < b
  sep : Separate G t
  size : G.card*t ≤ b-a
  miss : b-a ≤ G.card*t + 2*t
  ends : Separate (cuts G t) t

variable {G : Finset ℝ}

theorem line_le {i j : ℕ} (ht : 0 < t) (h : i < j) (x : ℝ) :
    line x t i + t ≤ line x t j := by
  have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  unfold line
  linarith only [mul_le_mul_of_nonneg_right hi ht.le]

theorem inject (ht : 0 < t) (x : ℝ) : Function.Injective (line x t) :=
  StrictMono.injective fun _ _ h => lt_of_lt_of_le (lt_add_of_pos_right _ ht) (line_le ht h x)

theorem make (ht : 0 < t) (hx : x ∈ Ioo a (a+t))
    (h₁ : (n:ℝ)*t+t ≤ b-a) (h₂ : b-a ≤ n*t+2*t) :
    Grid ((Finset.range n).image (line x t)) a b t := by
  constructor
  · intro _ hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨hx.1.trans_le (le_add_of_nonneg_right (by positivity)),?_⟩
    apply lt_of_le_of_lt (line_le ht (Finset.mem_range.mp hi) x)
    unfold line
    linarith [hx.2]
  · intro _ hu _ hv hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (he ▸ rfl)) with h|h
    · exact Or.inl (line_le ht h x)
    · exact Or.inr (line_le ht h x)
  · rw [Finset.card_image_of_injective _ (inject ht x),Finset.card_range]; linarith
  · rwa [Finset.card_image_of_injective _ (inject ht x),Finset.card_range]

  have point (z : ℝ) (hz : z ∈ cuts ((Finset.range n).image (line x t)) t) :
      ∃ j : ℕ, z = line x t j := by
    obtain ⟨y,hy,he⟩ := mem_cuts.mp hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rcases he with rfl|rfl
    · exact ⟨i,rfl⟩
    exact ⟨i+1,by simp [line]; ring⟩
  intro u hu v hv hne
  obtain ⟨i,rfl⟩ := point u hu
  obtain ⟨j,rfl⟩ := point v hv
  rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (he ▸ rfl)) with h|h
  · exact Or.inl (line_le ht h x)
  · exact Or.inr (line_le ht h x)

theorem choose_grid (ht : 0 < t) (hs : t ≤ b-a)
    (hg : IntervalIntegrable g volume a b) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Ioo a b, g x ≤ M) :
    ∃ G : Finset ℝ, Grid G a b t ∧
      (∫ z in a..b, g z) ≤ (∑ x ∈ G, t*g x) + t*(1+2*M) := by
  let n := ⌊(b-a-t)/t⌋₊
  have h₁ := (le_div_iff₀ ht).mp (Nat.floor_le (show 0 ≤ (b-a-t)/t by
    exact div_nonneg (by linarith) ht.le))
  have h₂ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((b-a-t)/t))
  change (n:ℝ)*t ≤ _ at h₁
  change _ < ((n:ℝ)+1)*t at h₂
  have ha : a ≤ line a t n := le_add_of_nonneg_right (by positivity)
  have hc : line a t n ≤ b := by unfold line; linarith
  have hi := hg.mono_set (show uIcc a (line a t n) ⊆ uIcc a b by
    rw [uIcc_of_le ha,uIcc_of_le (ha.trans hc)]; exact Icc_subset_Icc_right hc)
  have hj := hg.mono_set (show uIcc (line a t n) b ⊆ uIcc a b by
    rw [uIcc_of_le hc,uIcc_of_le (ha.trans hc)]; exact Icc_subset_Icc_left ha)
  obtain ⟨x,hx,hex⟩ := SlopeSumAverage.phase ht hi
  refine ⟨_,make (n := n) ht hx (by linarith) (by linarith),?_⟩
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hc hj
    (intervalIntegrable_const (c := M)) (fun y hy => hb y ⟨ha.trans_lt hy.1,hy.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  have hq := mul_le_mul_of_nonneg_right (show b-line a t n ≤ 2*t by unfold line;linarith) hM
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,Finset.sum_image
    (inject ht x).injOn,← Finset.mul_sum]
  unfold samples at hex
  linarith only [hex,hm,hq]


theorem buffered (ht : 0 < t) (hs : 3*t ≤ b-a)
    (hg : IntervalIntegrable g volume a b) (hM : 0 ≤ M)
    (hb : ∀ x ∈ Ioo a b, g x ≤ M) :
    ∃ G : Finset ℝ, Grid G (a+t) (b-t) t ∧
      (∫ z in a..b, g z) ≤ (∑ x ∈ G, t*g x) + t*(1+4*M) := by
  have hi (x y : ℝ) (hl : a ≤ x) (h : x ≤ y) (hr : y ≤ b) :=
    hg.mono_set (show uIcc x y ⊆ uIcc a b by
      rw [uIcc_of_le h,uIcc_of_le (hl.trans (h.trans hr))]; exact Icc_subset_Icc hl hr)
  have hm (x y : ℝ) (hl : a ≤ x) (h : x ≤ y) (hr : y ≤ b) :
      (∫ z in x..y, g z) ≤ (y-x)*M := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo h (hi x y hl h hr)
      (intervalIntegrable_const (c := M)) (fun z hz => hb _ (Ioo_subset_Ioo hl hr hz))
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hh
  have h₁ := hi a (a+t) le_rfl (by linarith) (by linarith)
  have h₂ := hi (a+t) (b-t) (by linarith) (by linarith) (by linarith)
  have h₃ := hi (b-t) b (by linarith) (by linarith) le_rfl
  obtain ⟨G,hG,hq⟩ := choose_grid ht (by linarith) h₂ hM fun z hz =>
    hb z (Ioo_subset_Ioo (by linarith) (by linarith) hz)
  refine ⟨G,hG,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  linarith only [hq,hm a (a+t) le_rfl (by linarith) (by linarith),
    hm (b-t) b (by linarith) (by linarith) le_rfl]

end OracleCount.Penalised.Extreme.Fast.SlopeSumGrid

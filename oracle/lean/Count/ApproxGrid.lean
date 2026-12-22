module

public import Count.GridSup

/-! Leftward knot rounding preserves the assignment of observations
exactly on all sufficiently fine grids. In particular this includes
observations equal to knots and repeated observations. -/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {B : Bins} {allowed : ℝ → Prop} {x y : ℝ}

namespace GridApprox

def left (G : ℕ) (x : ℝ) : ℝ := (⌊x*G⌋₊:ℝ)/G

def edge (G : ℕ) (e : ℝ × ℝ) := (left G e.1,left G e.2)

def rounded (B : Bins) (G : ℕ) : Bins := B.image (edge G)

theorem mono (G : ℕ) : Monotone (left G) := by
  intro x y h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem left_le {G : ℕ} (hG : 0 < G) (hx : 0 ≤ x) : left G x ≤ x :=
  (div_le_iff₀ (by positivity : 0 < (G:ℝ))).mpr (Nat.floor_le (by positivity))

theorem left_tendsto (hx : 0 ≤ x) : Tendsto (fun G => left G x) atTop (𝓝 x) := by
  have h : Tendsto (fun G : ℕ => x - 1/G) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with G hG
    have hg : 0 < (G:ℝ) := by positivity
    apply (le_div_iff₀ hg).mpr
    rw [sub_mul,div_mul_cancel₀ _ hg.ne']
    linarith only [Nat.lt_floor_add_one (x*G)]
  · filter_upwards [eventually_gt_atTop 0] with G hG
    exact left_le hG hx

theorem leftCDF_eventually (X : Fin n → ℝ) (hx : 0 ≤ x) :
    ∀ᶠ G : ℕ in atTop, leftCDF X (left G x) = leftCDF X x := by
  have he : ∀ᶠ G : ℕ in atTop, ∀ i, X i < left G x ↔ X i < x := by
    apply eventually_all.mpr
    intro i
    by_cases hi : X i < x
    · filter_upwards [(left_tendsto hx).eventually_const_lt hi] with G h
      exact iff_of_true h hi
    · filter_upwards [eventually_gt_atTop 0] with G hG
      exact iff_of_false (fun h => hi (h.trans_le (left_le hG hx))) hi
  filter_upwards [he] with G hG
  simp_rw [leftCDF,hG]

private theorem proper {G : ℕ} (h : PartitionOn allowed B)
    (hp : ∀ e ∈ B, left G e.1 < left G e.2) (hG : 0 < G) :
    PartitionOn (OnGrid G) (rounded B G) ∧ InjOn (edge G) (↑B : Set (ℝ × ℝ)) := by
  have h₁ : left G 1 = 1 := by simp [left,div_self (by positivity : (G:ℝ) ≠ 0)]
  have onGrid (z : ℝ) (hz : z ≤ 1) : OnGrid G (left G z) :=
    ⟨_,Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hz),rfl⟩
  have hsep (e : ℝ × ℝ) (he : e ∈ B) (f : ℝ × ℝ) (hf : f ∈ B) :
      e = f ∨ left G e.2 ≤ left G f.1 ∨ left G f.2 ≤ left G e.1 :=
    (h.sep e he f hf).imp_right (Or.imp (fun h => mono G h) (fun h => mono G h))
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨by change 0 ≤ left G e.1; unfold left; positivity, hp e he,
      (mono G (h.proper e he).2.2).trans_eq h₁⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,hl,hr⟩ := h.proper e he
    exact ⟨onGrid _ (hl.le.trans hr),onGrid _ hr⟩
  · intro a ha b hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
    exact (hsep e he f hf).imp_left (congrArg (edge G))
  · intro t ht
    let S := B.filter fun e => left G e.1 ≤ t
    obtain ⟨a,ha,hat⟩ := h.covers t ht
    have hS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,
      (left_le hG (h.proper a ha).1).trans hat.1⟩⟩
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S (fun e => left G e.1) hS
    obtain ⟨heB,het⟩ := Finset.mem_filter.mp he
    refine ⟨_,Finset.mem_image_of_mem _ heB,het,?_⟩
    change t < left G e.2
    obtain ⟨hl,hlr,hr⟩ := h.proper e heB
    rcases hr.eq_or_lt with heq | hr'
    · rw [heq,h₁]
      exact ht.2
    by_contra! hle
    obtain ⟨f,hf,hft⟩ := h.covers e.2 ⟨hl.trans hlr.le,hr'⟩
    have hfm : f ∈ S := Finset.mem_filter.mpr ⟨hf,(mono G hft.1).trans hle⟩
    have hef : e.2 ≤ f.1 := by
      rcases h.sep e heB f hf with rfl | h' | h'
      · exact (lt_irrefl _ hft.2).elim
      · exact h'
      · exact (hft.2.not_ge (h'.trans hlr.le)).elim
    exact (hp e heB).not_ge ((mono G hef).trans (hmax f hfm))
  · intro e he f hf hef
    have heq : left G e.1 = left G f.1 := congrArg Prod.fst hef
    rcases hsep e he f hf with h' | h' | h'
    · exact h'
    · exact ((hp e he).not_ge (h'.trans_eq heq.symm)).elim
    · exact ((hp f hf).not_ge (h'.trans_eq heq)).elim

private theorem mass_eventually (h : PartitionOn allowed B) (X : Fin n → ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ e ∈ B, left G e.1 < left G e.2 ∧
      sampleMass X (left G e.1) (left G e.2) = sampleMass X e.1 e.2 := by
  apply (eventually_all_finset B).mpr
  intro e he
  obtain ⟨hl,hlr,_⟩ := h.proper e he
  have hr := hl.trans hlr.le
  filter_upwards [(left_tendsto hl).eventually_lt (left_tendsto hr) hlr,
    leftCDF_eventually X hl, leftCDF_eventually X hr] with G hG h₁ h₂
  refine ⟨hG,?_⟩
  rw [sampleMass_eq X hG.le,sampleMass_eq X hlr.le,h₁,h₂]

theorem rounded_eventually (h : PartitionOn allowed B) (X : Fin n → ℝ) :
    ∀ᶠ G : ℕ in atTop, PartitionOn (OnGrid G) (rounded B G) ∧
      occupied X (rounded B G) = occupied X B := by
  filter_upwards [eventually_gt_atTop 0,mass_eventually h X] with G hG hs
  obtain ⟨hp,hi⟩ := proper h (fun e he => (hs e he).1) hG
  refine ⟨hp,?_⟩
  unfold occupied rounded
  rw [Finset.filter_image, Finset.card_image_of_injOn (hi.mono (Finset.filter_subset _ _))]
  congr 1
  exact Finset.filter_congr fun e he => by simp [edge,(hs e he).2]

private theorem bin_tendsto (hx : 0 ≤ x) (hxy : x < y) (p : ℝ) :
    Tendsto (fun G => binLoss (left G x) (left G y) p) atTop (𝓝 (binLoss x y p)) := by
  have hl := left_tendsto hx
  have hr := left_tendsto (hx.trans hxy.le)
  have hw := hr.sub hl
  have hc := (continuous_cdf.continuousAt.tendsto.comp hr).sub
    (continuous_cdf.continuousAt.tendsto.comp hl)
  rw [binLoss_eq hxy]
  refine Tendsto.congr' ?_ (((hw.pow 3).div_const 12).add
    (((tendsto_const_nhds (x := p)).sub hc).pow 2 |>.div hw (sub_ne_zero.mpr hxy.ne')))
  filter_upwards [hl.eventually_lt hr hxy] with G hG
  exact (binLoss_eq hG p).symm

theorem rounded_loss (h : PartitionOn allowed B) (X : Fin n → ℝ) :
    Tendsto (fun G => totalLoss X (rounded B G)) atTop (𝓝 (totalLoss X B)) := by
  have hc : Tendsto (fun G => ∑ e ∈ B, binLoss (left G e.1) (left G e.2)
      (sampleMass X e.1 e.2)) atTop (𝓝 (totalLoss X B)) :=
    tendsto_finsetSum _ fun e he => bin_tendsto (h.proper _ he).1 (h.proper _ he).2.1 _
  apply hc.congr'
  filter_upwards [eventually_gt_atTop 0,mass_eventually h X] with G hG hs
  have hi := (proper h (fun e he => (hs e he).1) hG).2
  rw [totalLoss,rounded,Finset.sum_image hi]
  exact Finset.sum_congr rfl fun e he => by simp [sampleLoss,edge,(hs e he).2]

end GridApprox

/-- Any strict loss comparison with an arbitrary finite partition can
be reproduced on every sufficiently fine grid with the same occupied
count, independently of any restriction on the original knots. -/
theorem PartitionOn.approx_grid (h : PartitionOn allowed B) (X : Fin n → ℝ)
    {v : ℝ} (hv : totalLoss X B < v) :
    ∀ᶠ G : ℕ in atTop, ∃ C, PartitionOn (OnGrid G) C ∧
      occupied X C = occupied X B ∧ totalLoss X C < v := by
  filter_upwards [GridApprox.rounded_eventually h X,
    (GridApprox.rounded_loss h X).eventually_lt_const hv] with G hg hl
  exact ⟨_,hg.1,hg.2,hl⟩

end OracleCount

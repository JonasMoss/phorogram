module
public import ManyFits.Blend
public import GeneralPilot.Compact
import Mathlib.Tactic

/-! Equal bins in a window, some of them halved. Different choices of the halved bins give
different histograms wherever the two halves hold different numbers of observations. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
open GeneralPilot
variable {f g : ℝ → ℝ} {n K s : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {a w : ℝ}

/-- Bin j of the window, whole or in two halves. -/
def tile (a w : ℝ) (j : ℕ) (c : Prop) : Bins :=
  if c then {(a+2*j*w,a+(2*j+1)*w),(a+(2*j+1)*w,a+(2*j+2)*w)} else {(a+2*j*w,a+(2*j+2)*w)}

def row (a w : ℝ) (U : Set ℕ) : ℕ → Bins
  | 0 => ∅
  | s+1 => row a w U s ∪ tile a w s (s ∈ U)

/-- A bound for the loss of bin j, whole or halved. -/
def fee (f g : ℝ → ℝ) (X : Fin n → ℝ) (a w : ℝ) (j : ℕ) : ℝ :=
  (2*w)^2*(∫ x in (a+2*j*w)..(a+(2*j+2)*w), g x^2)+nz f X (a+2*j*w) (a+(2*j+2)*w)+
    nz f X (a+2*j*w) (a+(2*j+1)*w)+nz f X (a+(2*j+1)*w) (a+(2*j+2)*w)

theorem tile_patch (hw : 0 < w) {j : ℕ} (c : Prop) (h0 : allowed (a+2*j*w))
    (h1 : allowed (a+(2*j+1)*w)) (h2 : allowed (a+(2*j+2)*w)) :
    Patch allowed (a+2*j*w) (a+(2*j+2)*w) (tile a w j c) := by
  have e1 : a+2*j*w < a+(2*j+1)*w := by linarith
  have e2 : a+(2*j+1)*w < a+(2*j+2)*w := by linarith
  have single {l r : ℝ} (hl : allowed l) (hr : allowed r) (h : l < r) : Patch allowed l r {(l,r)} := by
    refine ⟨?_,?_,?_,fun t ht => ⟨_,Finset.mem_singleton_self _,ht⟩⟩
    · intro e he; rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl,h,le_rfl⟩
    · intro e he; rw [Finset.mem_singleton.mp he]; exact ⟨hl,hr⟩
    · intro e he e' he'; exact Or.inl ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp he').symm)
  unfold tile
  split
  · exact (single h0 h1 e1).append (single h1 h2 e2) e1.le e2.le
  · exact single h0 h2 (e1.trans e2)

theorem tile_loss (hD : Dens f g) (hw : 0 < w) {j : ℕ} (c : Prop) :
    lossOf f X (tile a w j c) ≤ fee f g X a w j := by
  have e1 : a+2*j*w < a+(2*j+1)*w := by linarith
  have e2 : a+(2*j+1)*w < a+(2*j+2)*w := by linarith
  have hsq (l r : ℝ) : IntervalIntegrable (fun x => g x^2) volume l r := hD.sq l r
  have hi := intervalIntegral.integral_add_adjacent_intervals (hsq (a+2*j*w) (a+(2*j+1)*w))
    (hsq (a+(2*j+1)*w) (a+(2*j+2)*w))
  have p1 : 0 ≤ ∫ x in (a+2*j*w)..(a+(2*j+1)*w), g x^2 :=
    intervalIntegral.integral_nonneg e1.le fun _ _ => sq_nonneg _
  have p2 : 0 ≤ ∫ x in (a+(2*j+1)*w)..(a+(2*j+2)*w), g x^2 :=
    intervalIntegral.integral_nonneg e2.le fun _ _ => sq_nonneg _
  have n1 := nz_nonneg (f := f) (X := X) e1.le
  have n2 := nz_nonneg (f := f) (X := X) e2.le
  have n3 := nz_nonneg (f := f) (X := X) (e1.trans e2).le
  unfold fee
  unfold tile
  split
  · have b1 := hD.loss_le (X := X) e1
    have b2 := hD.loss_le (X := X) e2
    rw [show a+(2*j+1)*w-(a+2*j*w) = w by ring] at b1
    rw [show a+(2*j+2)*w-(a+(2*j+1)*w) = w by ring] at b2
    have hl : lossOf f X {(a+2*j*w,a+(2*j+1)*w),(a+(2*j+1)*w,a+(2*j+2)*w)} =
        binLossOf f X (a+2*j*w) (a+(2*j+1)*w)+binLossOf f X (a+(2*j+1)*w) (a+(2*j+2)*w) := by
      unfold lossOf
      rw [Finset.sum_pair]
      intro h; exact e1.ne (Prod.ext_iff.mp h).1
    rw [hl,← hi]
    unfold nz at *
    rw [show a+(2*j+1)*w-(a+2*j*w) = w by ring] at *
    rw [show a+(2*j+2)*w-(a+(2*j+1)*w) = w by ring] at *
    have := mul_nonneg (sq_nonneg w) p1
    have := mul_nonneg (sq_nonneg w) p2
    linarith
  · have b := hD.loss_le (X := X) (e1.trans e2)
    rw [show a+(2*j+2)*w-(a+2*j*w) = 2*w by ring] at b
    simp only [lossOf,Finset.sum_singleton]
    unfold nz at *
    rw [show a+(2*j+2)*w-(a+2*j*w) = 2*w by ring] at *
    linarith

theorem row_spec (hD : Dens f g) (hw : 0 < w) (U : Set ℕ) (s : ℕ)
    (ha : ∀ k ≤ 2*s, allowed (a+k*w)) :
    Patch allowed a (a+2*s*w) (row a w U s) ∧
      lossOf f X (row a w U s) ≤ ∑ j ∈ Finset.range s, fee f g X a w j ∧
      ∀ j < s, tile a w j (j ∈ U) ⊆ row a w U s := by
  induction s with
  | zero =>
    refine ⟨?_,by simp [row,lossOf],fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    simp only [row,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact ⟨by simp,by simp,by simp,fun t ht => absurd (ht.1.trans_lt ht.2) (lt_irrefl _)⟩
  | succ s ih =>
    obtain ⟨h1,h2,h3⟩ := ih fun k hk => ha k (by omega)
    have t0 := ha (2*s) (by omega)
    have t1 := ha (2*s+1) (by omega)
    have t2 := ha (2*s+2) (by omega)
    push_cast at t0 t1 t2
    have ht := tile_patch hw (s ∈ U) t0 t1 t2
    have e : a+2*((s+1:ℕ):ℝ)*w = a+(2*s+2)*w := by push_cast; ring
    have hsw : 0 ≤ (s:ℝ)*w := by positivity
    refine ⟨by rw [e]; exact h1.append ht (by linarith) (by linarith),?_,fun j hj => ?_⟩
    · rw [Finset.sum_range_succ]
      exact (loss_union (fun e he => (h1.proper e he).2.1.le) fun e he => (ht.proper e he).2.1.le).trans
        (add_le_add h2 (tile_loss hD hw _))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
      · exact (h3 j hj).trans Finset.subset_union_left
      · exact Finset.subset_union_right

/-- Two partitions that disagree on a bin with unequal halves give different functions. -/
theorem fits_differ {C E : Bins} (hC : PartitionOn allowed C) (hE : PartitionOn allowed E)
    (hw : 0 < w) (h0 : 0 ≤ a) {j : ℕ} (h1 : a+(2*j+2)*w ≤ 1) (hCt : tile a w j True ⊆ C)
    (hEt : tile a w j False ⊆ E)
    (ht : sampleMass X (a+2*j*w) (a+(2*j+1)*w) ≠ sampleMass X (a+(2*j+1)*w) (a+(2*j+2)*w)) :
    (histogram_memLp X C).toLp (histogram X C) ≠ (histogram_memLp X E).toLp (histogram X E) := by
  intro h
  have hae := (MemLp.toLp_eq_toLp_iff (histogram_memLp X C) (histogram_memLp X E)).mp h
  have hj : 0 ≤ 2*(j:ℝ)*w := by positivity
  have e1 : a+2*j*w < a+(2*j+1)*w := by linarith
  have e2 : a+(2*j+1)*w < a+(2*j+2)*w := by linarith
  have hsub : Ioo (a+2*j*w) (a+(2*j+1)*w) ⊆ Ioc (0:ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hne : ∃ x ∈ Ioo (a+2*j*w) (a+(2*j+1)*w), histogram X C x = histogram X E x := by
    by_contra! hn
    have hz : unitVol (Ioo (a+2*j*w) (a+(2*j+1)*w)) = 0 :=
      measure_mono_null (fun x hx => hn x hx) (ae_iff.mp hae)
    rw [unitVol,Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
    linarith
  obtain ⟨x,hx,he⟩ := hne
  rw [hC.histogram_eq X (e := (a+2*j*w,a+(2*j+1)*w)) (hCt (by simp [tile])) ⟨hx.1.le,hx.2⟩,
    hE.histogram_eq X (e := (a+2*j*w,a+(2*j+2)*w)) (hEt (by simp [tile])) ⟨hx.1.le,hx.2.trans e2⟩] at he
  apply ht
  have hs := sampleMass_split X e1.le e2.le
  simp only [sampleHeight] at he
  rw [← hs,show a+(2*j+1)*w-(a+2*j*w) = w by ring,show a+(2*j+2)*w-(a+2*j*w) = 2*w by ring,
    div_eq_div_iff hw.ne' (by positivity)] at he
  have := mul_right_cancel₀ hw.ne' (show sampleMass X (a+2*j*w) (a+(2*j+1)*w)*w =
    sampleMass X (a+(2*j+1)*w) (a+(2*j+2)*w)*w by linarith)
  exact this

end OracleCount.ManyFits

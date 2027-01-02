module

public import GridH1.BandProbability
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-! Reversals on visited cells for derivatives with controlled increments. -/
open Set MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {f g U : ℝ → ℝ} {l r c A B L R η : ℝ} {N : ℕ} {P : Bins}

/-- The error c is paid only on visited cells. -/
structure IncrementBound (g U : ℝ → ℝ) (L R c : ℝ) : Prop where
  mono : MonotoneOn U (Icc L R)
  bound : ∀ x ∈ Icc L R, ∀ y ∈ Icc L R, x ≤ y → |g y - g x| ≤ c + (U y - U x)

theorem IncrementBound.of_bv (h : BoundedVariationOn g (Icc L R)) :
    ∃ U, IncrementBound g U L R 0 := by
  obtain ⟨p,q,hp,hq,eq⟩ := h.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  refine ⟨p+q, hp.add hq, ?_⟩
  intro x hx y hy hxy
  rw [eq]
  simp only [Pi.sub_apply, Pi.add_apply]
  exact abs_le.mpr (by constructor <;> linarith [hp hx hy hxy,hq hx hy hxy])

theorem IncrementBound.of_power {k : ℕ} (hc : 0 < c)
    (pow : ∀ x ∈ Icc L R, ∀ y ∈ Icc L R, x ≤ y → |g y - g x|^(k+1) ≤ U y - U x) :
    IncrementBound g (fun t => U t / c^k) L R c := by
  have mono : MonotoneOn U (Icc L R) := fun x hx y hy hxy =>
    sub_nonneg.mp ((by positivity : 0 ≤ |g y-g x|^(k+1)).trans (pow x hx y hy hxy))
  refine ⟨fun x hx y hy hxy => div_le_div_of_nonneg_right (mono hx hy hxy) (by positivity),?_⟩
  intro x hx y hy hxy
  rw [← sub_div]
  rcases le_total |g y-g x| c with h|h
  · exact h.trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (mono hx hy hxy))
      (by positivity)))
  refine le_add_of_nonneg_of_le hc.le ((le_div_iff₀ (by positivity : 0 < c^k)).mpr ?_)
  refine le_trans ?_ (pow x hx y hy hxy)
  rw [pow_succ']
  gcongr

theorem IncrementBound.reversal_le (b : IncrementBound g U L R c) (hf : Dens f g)
    (hl : L ≤ l) (hlr : l ≤ r) (hr : r ≤ R) :
    reversal f g l r ≤ (r-l) * (2*(c+(U r-U l))) := by
  let D := c+(U r-U l)
  have dev (x) (hx : x ∈ Icc l r) : |g x - g l| ≤ D := by
    have hx' : x ∈ Icc L R := Icc_subset_Icc hl hr hx
    exact (b.bound l ⟨hl,hlr.trans hr⟩ x hx' hx.1).trans (by
      unfold D
      linarith [b.mono hx' ⟨hl.trans hlr,hr⟩ hx.2])
  have int (h : ℝ → ℝ) (ih : IntervalIntegrable h volume l r)
      (hh : ∀ x ∈ Icc l r, |g x| ≤ h x + 2*D) :
      (∫ x in l..r, |g x|) ≤ (∫ x in l..r, h x) + (r-l)*(2*D) := by
    have m := intervalIntegral.integral_mono_on hlr (hf.int l r).abs
      (ih.add (intervalIntegrable_const (c := 2*D))) hh
    rwa [intervalIntegral.integral_add ih intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul] at m
  unfold reversal
  rw [hf.ftc]
  change _ ≤ (r-l)*(2*D)
  rcases le_total 0 (g l) with h|h
  · have m := int g (hf.int l r) fun x hx => abs_le.mpr (by
      constructor <;> linarith [(abs_le.mp (dev x hx)).1,(abs_nonneg _).trans (dev x hx)])
    linarith only [m,le_abs_self (∫ x in l..r, g x)]
  · have m := int (fun x => -g x) (hf.int l r).neg fun x hx => abs_le.mpr (by
      constructor <;> linarith [(abs_le.mp (dev x hx)).2,(abs_nonneg _).trans (dev x hx)])
    rw [intervalIntegral.integral_neg] at m
    linarith only [m,neg_le_abs (∫ x in l..r, g x)]

private theorem cell_sum (mono : MonotoneOn U (Icc L R)) (S : Finset ℕ) {r : ℝ}
    (hl : L ≤ r) (hr : r ≤ R)
    (mem : ∀ z ∈ S, L ≤ left N z ∧ right N z ≤ r) :
    ∑ z ∈ S, (U (right N z) - U (left N z)) ≤ U r - U L := by
  induction S using Finset.induction_on_max generalizing r with
  | empty => simpa using mono (left_mem_Icc.mpr (hl.trans hr)) ⟨hl,hr⟩ hl
  | insert a S lt ih =>
    obtain ⟨ha,ha'⟩ := mem a (Finset.mem_insert_self _ _)
    have lr : left N a ≤ right N a := sub_nonneg.mp (by rw [right_sub_left]; exact (width_pos N).le)
    have prev := ih ha (lr.trans (ha'.trans hr)) (by
      intro z hz
      refine ⟨(mem z (Finset.mem_insert_of_mem hz)).1,?_⟩
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show z+1 ≤ a from lt z hz)) (width_pos N).le)
    rw [Finset.sum_insert (fun h => (lt a h).false)]
    linarith only [prev,mono ⟨ha.trans lr,ha'.trans hr⟩ ⟨hl,hr⟩ ha']

theorem extraRuns_increment (hf : Dens f g) (hη : 0 < η)
    (b : IncrementBound g U L R c) (hl : L ≤ A-width N) (hr : B+width N ≤ R) (hlr : L ≤ R) :
    extraRuns f g P N A B η ≤ 2*width N/η *
      (((patchCells P N A B).card:ℝ)*c + (U R-U L)) := by
  have mem (z) (hz : z ∈ patchCells P N A B) : L ≤ left N z ∧ right N z ≤ R := by
    have h := (Finset.mem_filter.mp hz).2
    exact ⟨hl.trans h.1,h.2.trans hr⟩
  have hw := width_pos N
  calc
    _ ≤ ∑ z ∈ patchCells P N A B, 2*width N/η*(c+(U (right N z)-U (left N z))) := by
      apply Finset.sum_le_sum
      intro z hz
      have lr : left N z ≤ right N z := sub_nonneg.mp (by rw [right_sub_left]; exact hw.le)
      refine (Nat.floor_le (div_nonneg (reversal_nonneg hf lr) hη.le)).trans ?_
      refine (div_le_div_of_nonneg_right (b.reversal_le hf (mem z hz).1 lr (mem z hz).2) hη.le).trans_eq ?_
      rw [right_sub_left]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (cell_sum b.mono _ hlr le_rfl mem))
        (by positivity)

theorem extraRuns_bv (hf : Dens f g) (bv : BoundedVariationOn g (Icc L R)) (hlr : L ≤ R) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (P : Bins) (N : ℕ) (A B η : ℝ), 0 < η →
      L ≤ A-width N → B+width N ≤ R → extraRuns f g P N A B η ≤ 2*width N/η*V := by
  obtain ⟨U,b⟩ := IncrementBound.of_bv bv
  refine ⟨U R-U L,sub_nonneg.mpr (b.mono (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr),
    fun P N A B η hη hl hr => ?_⟩
  simpa using extraRuns_increment (P := P) hf hη b hl hr hlr

/-- A uniform reversal floor is inherited by any selection of visited cells. -/
theorem extraRuns_lower (hη : 0 < η)
    (lower : ∀ z ∈ patchCells P N A B, c*width N ≤ reversal f g (left N z) (right N z)) :
    ((patchCells P N A B).card:ℝ) * (c*width N/η - 1) ≤ extraRuns f g P N A B η := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z hz => ?_
  have h := div_le_div_of_nonneg_right (lower z hz) hη.le
  exact sub_le_iff_le_add.mpr (h.trans (Nat.lt_floor_add_one _).le)

open GridMiddle GridFine
variable {n G Q k K m : ℕ} {X : Fin n → ℝ} {O : Set ℝ} {s : ℕ → ℕ}
  {w H M a C D v : ℝ}

theorem BandVisits.increment (event : BandVisits f g A B O X G Q k K N w H M)
    (hf : Dens f g) (fit : GridFit f X G P) (seq : GridSeq P G m s)
    (geom : BandGeometry n G N a C D v η w H) (calm : OracleCount.Calm g a A B O)
    (S : Finset ℕ) (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C D v w H O i x)
    (b : IncrementBound g U L R c) (hc : 0 ≤ c)
    (hl : L ≤ A-width N) (hr : B+width N ≤ R) (hlr : L ≤ R) :
    (S.card:ℝ) ≤ (2*M + 2*width N/η*(M*c + (U R-U L))) *
      (2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P) := by
  have hw := width_pos N
  have he := geom.budget
  refine (event.sites P fit m s seq a C D v η geom calm S sites).trans
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)) le_rfl)
  exact (extraRuns_increment hf he b hl hr hlr).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (event.cells P fit) hc)
      le_rfl) (by positivity))

end OracleCount.GridH1

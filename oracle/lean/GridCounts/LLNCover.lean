module
public import GridCounts.LLNWindow
public import GridCounts.MixCover
import Mathlib.Tactic

/-! # The rounded tiles of Corollary 3 as Step 4 windows

For oracle/notes/ratio-one-general.md §§3 and 5. Rounding adds at most
one cell. An extra unit of natural radius suffices for the midpoint,
with the original grid offset and both endpoint knots unchanged.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} {T G a δ ζ R d : ℝ} {n k m p N : ℕ}

theorem SampleWindow.count_window (v : SampleWindow n T G a δ R f)
    (ht : 0 < T) (hg : 1 ≤ G/T) (hw : v.U-v.L ≤ 2*R/T+1/G) :
    ∃ w : CountWindow T (G/T) (R+1), w.l = v.L ∧ w.r = v.U ∧
      w.x = (v.L+v.U)/2 ∧ ∀ j, (w.t j).val ∈ latticeSites a (1/G) := by
  have htg := (one_le_div ht).mp hg
  have hG := ht.trans_le htg
  obtain ⟨i,hi⟩ := v.start
  obtain ⟨j,hj⟩ := v.stop
  have h : ((j-i:ℤ) : ℝ)/G = v.U-v.L := by
    push_cast
    rw [← hi,← hj]
    ring
  have hpos := (div_pos_iff_of_pos_right hG).mp (h.symm ▸ sub_pos.mpr v.ordered)
  have hij : 0 < j-i := by exact_mod_cast hpos
  let b := (j-i).toNat
  have hb : 0 < b := by unfold b; omega
  have he : (b:ℝ)/G = v.U-v.L := by
    unfold b
    rwa [← Int.cast_natCast,Int.toNat_of_nonneg hij.le]
  let t : Fin (b+1) → Icc v.L v.U := fun u => ⟨v.L+u.val/G,by
    have hu : (u.val:ℝ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.mp u.isLt
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith [div_le_div_of_nonneg_right hu hG.le]⟩⟩
  have hwidth : v.U-v.L ≤ 2*((R+1)/T) := by
    have hle := one_div_le_one_div_of_le ht htg
    rw [add_div]
    rw [mul_div_assoc] at hw
    linarith [one_div_pos.mpr ht]
  have hgrid : WindowGrid T (G/T) ((v.L+v.U)/2) (R+1) t := by
    refine ⟨ht,by positivity,v.lower.trans v.left,v.right.trans v.upper,
      by linarith,by linarith,by simp [t],?_,?_⟩
    · simp only [t,Fin.val_last]
      linarith
    intro u
    simp only [t,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  refine ⟨⟨b,v.L,v.U,(v.L+v.U)/2,t,hb,hgrid⟩,rfl,rfl,rfl,?_⟩
  intro u
  refine ⟨i+u.val,?_⟩
  change a + 1/G*((i+u.val:ℤ):ℝ) = v.L+u.val/G
  push_cast
  rw [← hi]
  ring

theorem GuardedCover.Tiled.count_windows {v : GuardedCover n k m p T G a δ ζ R f}
    (hv : v.Tiled N d) (ht : 0 < T) (hg : 1 ≤ G/T) (hd : d ≤ 2*R/T+1/G) :
    ∃ w : Fin k → CountWindow T (G/T) (R+1),
      (∀ i, (w i).l = (v.W i).L ∧ (w i).r = (v.W i).U ∧
        (w i).x = ((v.W i).L+(v.W i).U)/2 ∧
        ∀ j, ((w i).t j).val ∈ latticeSites a (1/G)) ∧
      (∀ i, ζ ≤ (w i).l ∧ (w i).r ≤ 1-ζ) ∧
      (∀ i, (w i).x ∈ Icc ζ (1-ζ)) ∧ (∀ i, δ/2 ≤ |deriv f (w i).x|) ∧
      (∀ i j, i ≠ j → d ≤ |(w i).x-(w j).x|) := by
  choose w h using fun i => (v.W i).count_window ht hg ((hv.width i).le.trans hd)
  have hstrip (i) : ζ ≤ (w i).l ∧ (w i).r ≤ 1-ζ := by
    obtain ⟨_,_,ha,_,_,hl⟩ := (v.guard i).core
      ⟨(v.W i).left,(v.W i).ordered.le.trans (v.W i).right⟩
    obtain ⟨_,_,_,hb,_,hr⟩ := (v.guard i).core
      ⟨(v.W i).left.trans (v.W i).ordered.le,(v.W i).right⟩
    rw [(h i).1,(h i).2.1]
    exact ⟨by linarith [hl.1],by linarith [hr.2]⟩
  refine ⟨w,h,hstrip,?_,?_,?_⟩
  · intro i
    have hi := hstrip i
    rw [(h i).1,(h i).2.1] at hi
    rw [(h i).2.2.1]
    constructor <;> linarith [(v.W i).ordered,hi.1,hi.2]
  · intro i
    have hx : (w i).x ∈ Ioo (v.W i).A (v.W i).B := by
      rw [(h i).2.2.1]
      constructor <;> linarith [(v.W i).ordered,(v.W i).left,(v.W i).right]
    linarith only [(v.guard i).close _ hx,(v.W i).steep,abs_nonneg (v.W i).σ,
      abs_sub_abs_le_abs_sub (v.W i).σ (deriv f (w i).x),
      abs_sub_comm (v.W i).σ (deriv f (w i).x)]
  · intro i j hij
    rw [(h i).2.2.1,(h j).2.2.1]
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact le_trans (by linarith [hv.width i,hv.width j,v.ordered i j hij]) (neg_le_abs _)
    · exact le_trans (by linarith [hv.width i,hv.width j,v.ordered j i hij]) (le_abs_self _)

end OracleCount.GridCone

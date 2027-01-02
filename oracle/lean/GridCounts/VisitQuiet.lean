module
public import GridCounts.VisitMoment
import Mathlib.Tactic

/-! # Quiet cells in one dyadic block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The tube bound
on a stopping interval pays for all its quiet descendants hit by the
curve. The cost of each generation decays geometrically.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def VisitTube (w : Batch) (d k : ℕ) (K : ℝ) : Prop :=
  let ε := 1/√((w.1:ℝ)*width d)
  ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc ε 1,
    volume.real (timeTubeSet (preState ε (windowJumps (left d k) (width d) w)) u r) ≤ K*r

def VisitContact (w : Batch) (v : ℝ → ℝ) (y : ℝ) : Prop :=
  |before w y - (w.1:ℝ)*y - √(w.1:ℝ)*v y| ≤ 1

variable {w : Batch} {v : ℝ → ℝ} {d m k : ℕ} {E T U : ℝ}

theorem visit_quiet (hinj : Function.Injective w.2) (ht : 0 < T) (hn : (w.1:ℝ) = T^3)
    (hk : k < 2^d) (hm : 1 ≤ (w.1:ℝ)*width (d+m)) (hU : 0 ≤ U)
    (hK : ∀ j ≤ m, ∀ i ∈ descendants k j,
      1 ≤ (4/3:ℝ)^j * U ∧ VisitTube w (d+j) i ((4/3:ℝ)^j * U))
    (hv : HasEnergyOn v 0 1 E) (S : Finset ℕ)
    (hs : ∀ l ∈ S, l ∈ descendants k m ∧ QuietCell w.1 T w (d+m) l ∧
      ∃ y ∈ Ioc (left (d+m) l) (right (d+m) l), VisitContact w v y) :
    (S.card:ℝ) ≤ 900*(1+2*E)*U*√((2:ℝ)^m) := by
  obtain ⟨s,hsub,hcard,hpass,hcov⟩ := visit_stop hv hk m
  let W (j i : ℕ) := S.filter fun l =>
    left (d+j) i ≤ left (d+m) l ∧ right (d+m) l ≤ right (d+j) i
  have hc : S ⊆ (Finset.range (m+1)).biUnion fun j => (s j).biUnion (W j) := by
    intro l hl
    have hr : right (d+m) l ∈ Ioc (left (d+m) l) (right (d+m) l) :=
      ⟨left_lt_right _ _,le_rfl⟩
    obtain ⟨j,hj,i,hi,hy⟩ := hcov _ (ancestor_mem hr (hs l hl).1)
    have h := dyadic_inside (d := d) (k := l) (i := i) hj rfl
      (show right (d+m) l ∈ Ioc (left (d+j) i) (left (d+j) i + width (d+j)) by
        rw [← right_sub_left (d+j) i,add_sub_cancel]; exact hy)
    rw [← right_sub_left,add_sub_cancel] at h
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range_succ_iff.mpr hj,
      Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hl,h⟩⟩⟩
  have hleaf (j) (hj : j ≤ m) (i) (hi : i ∈ s j) :
      ((W j i).card:ℝ) ≤ 45*U*√((2:ℝ)^m)*((4/3:ℝ)^j/√((2:ℝ)^j)) := by
    obtain ⟨h1,htube⟩ := hK j hj i (hsub j hj hi)
    have hjw := width_pos (d+j)
    have hmw := width_pos (d+m)
    have hr : √(width (d+m)/width (d+j)) = √((2:ℝ)^j)/√((2:ℝ)^m) := by
      rw [← sqrt_div (by positivity)]
      congr 1
      rw [div_eq_div_iff hjw.ne' (by positivity)]
      unfold width
      rw [pow_add,pow_add,mul_assoc,← mul_pow,mul_left_comm,← mul_pow]
      norm_num
    suffices h : ((W j i).card:ℝ) * √(width (d+m)/width (d+j)) ≤ 45*((4/3:ℝ)^j * U) by
      rw [hr] at h
      refine ((le_div_iff₀ (by positivity)).mpr h).trans_eq ?_
      field_simp
    rcases hpass j hj i hi with rfl|hen
    · have hsingle (l) (hl : l ∈ W j i) : l = i := by
        obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hl
        have := (left_mono _).le_iff_le.mp ha
        have := (left_mono _).le_iff_le.mp hb
        omega
      have hle : (W j i).card ≤ 1 :=
        Finset.card_le_one.mpr fun l hl t ht => (hsingle l hl).trans (hsingle t ht).symm
      rw [div_self hjw.ne',sqrt_one,mul_one]
      linarith [show ((W j i).card:ℝ) ≤ 1 from Nat.cast_le_one.mpr hle]
    · have he : left (d+j) i + width (d+j) = right (d+j) i := by
        rw [← right_sub_left,add_sub_cancel]
      refine leaf_good_near hinj hjw ht hn hm (width_anti.antitone (by omega))
        (by rw [he]; exact hen) h1 htube ?_
      intro l hl
      obtain ⟨hl,hlo,hhi⟩ := Finset.mem_filter.mp hl
      obtain ⟨_,hq,y,hy,hh⟩ := hs _ hl
      exact ⟨hlo,hhi.trans_eq he.symm,hq,y,hy,le_trans hh (one_le_sqrt.mpr hm)⟩
  have hE := hv.nonneg
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), ∑ i ∈ s j, ((W j i).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hc).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    _ ≤ (1+2*E)*(45*U*√((2:ℝ)^m)) *
        ∑ j ∈ Finset.range (m+1), (4/3:ℝ)^j/√((2:ℝ)^j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have h := Finset.mem_range_succ_iff.mp hj
      refine (Finset.sum_le_sum (hleaf j h)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      gcongr
      exact hcard j h
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (visit_weight_sum m) (by positivity)).trans_eq ?_
      ring

end OracleCount.GridCone

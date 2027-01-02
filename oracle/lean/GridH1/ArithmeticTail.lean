module

public import GridH1.ArithmeticReward
public import GridH1.ActiveReward

/-! Uniform tail over both directions and every bin chosen by the optimizer.
The Poisson walk is tested at a fixed count before returning to the iid law. -/
open Set MeasureTheory Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridFine

variable {f g : ℝ → ℝ} {d : Walker} {c₁ c₂ c : ℝ}

def FewVisits (d : Walker) (f : ℝ → ℝ) (X : Fin d.n → ℝ) (t : ℕ) : Prop :=
  ∀ a b : ℕ, a < b → b ≤ d.G → Agrees f d.G d.τ a b → SafeBin d X a b →
    ¬ BadHeight d.h d.Q (binRate X d.G a b) → ∀ dir : Bool,
    nearIn d dir (if dir then a else b) (b-a) (binRate X d.G a b) (times f X) ≤ d.Q*t

theorem visits_tail : ∃ M : ℝ, 1 ≤ M ∧ ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ {d : Walker} {c₁ c₂ c : ℝ}, Clock d.τ d.n d.G c₁ c₂ → 1 < c → d.c = ENNReal.ofReal c →
    (∀ v : ℝ, ¬ BadHeight d.h d.Q v → d.GoodAt c₁ c₂ v) → ∀ t : ℕ,
    (iidLaw (densLaw f) d.n).real {X | ¬ FewVisits d f X t} ≤
      M*√d.n*(2*d.Q*((d.G:ℝ)+1)^2*(d.n+1)) / c^t := by
  obtain ⟨M,hM,transfer⟩ := failure_transfer
  refine ⟨M,hM,?_⟩
  intro f g hf d c₁ c₂ c clk hc hdc good t
  have := hf.prob
  have hc0 : 0 < c := by linarith
  have hM0 : 0 < M := by linarith
  let J := (Finset.univ (α := Bool) ×ˢ Finset.range d.Q) ×ˢ
    (Finset.range (d.G+1) ×ˢ Finset.range (d.G+1) ×ˢ Finset.range (d.n+1))
  let I := J.filter fun z => 0 < z.2.2.1 ∧ Inside d.G z.1.1 z.2.1 z.2.2.1 ∧
    ¬ BadHeight d.h d.Q ((z.2.2.2:ℝ)/z.2.2.1)
  let F (z : (Bool × ℕ) × ℕ × ℕ × ℕ) :=
    halfBin d z.1.2 z.1.1 z.2.1 z.2.2.1 z.2.2.2
  let A z := {w | d.c^t ≤ F z w}
  have hm (z) : Measurable (F z) := by
    exact fun _ he => region_le (dirCell_meas _ _ _ _ _) _
      (halfBin_meas clk.mono z.1.2 z.1.1 z.2.1 z.2.2.1 z.2.2.2 he)
  have hA : MeasurableSet (⋃ z ∈ I, A z) := MeasurableSet.biUnion I.countable_toSet
    (fun z _ => measurableSet_le measurable_const (hm z))
  have hat (z) (hz : z ∈ I) : (batchLaw d.n).real (A z) ≤ 1/c^t := by
    obtain ⟨_,hq,hi,hb⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,_,h⟩ := halfBin_mean_at
    have h₁ : d.c^t * batchLaw d.n (A z) ≤ 1 :=
      (mul_meas_ge_le_lintegral (hm z) _).trans
        ((h z.1.2 z.1.1 z.2.1 z.2.2.1 z.2.2.2 (good _ hb) hq hi).trans (min_le_left _ _))
    have h₂ := ENNReal.toReal_mono ENNReal.one_ne_top h₁
    rw [hdc,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hc0.le,
      ENNReal.toReal_one] at h₂
    exact (le_div_iff₀' (by positivity)).mpr h₂
  have hu := (measureReal_biUnion_finset_le (μ := batchLaw d.n) I A).trans (Finset.sum_le_sum hat)
  have hcard : (I.card:ℝ) ≤ 2*d.Q*((d.G:ℝ)+1)^2*(d.n+1) := by
    refine (Nat.cast_le.mpr (Finset.card_filter_le J _)).trans_eq ?_
    simp only [J,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool]
    push_cast; ring
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  refine le_trans ?_ ((transfer hf d.n clk.npos _ hA).trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [offTimes_ae hf d.n d.G] with X off
    intro hx
    by_contra bad
    apply hx
    intro a b hab hbg agree safe nonres dir
    let k := gridCum X d.G b-gridCum X d.G a
    let o := if dir then a else b
    have hd := good _ nonres
    refine (nearIn_le hd.qpos _ _ _ _ _).trans ?_
    have es : d.Q*t = ∑ _φ ∈ Finset.range d.Q, t := by simp
    rw [es]
    refine Finset.sum_le_sum fun φ hφ => ?_
    let z := ((dir,φ),o,b-a,k)
    have hz : z ∈ I := by
      have hk : k ≤ d.n := (Nat.sub_le _ _).trans (gridCum_le _ _ _)
      have ins : Inside d.G dir o (b-a) := by cases dir <;> simp [Inside,o] <;> omega
      refine Finset.mem_filter.mpr ⟨?_,Nat.sub_pos_of_lt hab,ins,nonres⟩
      have ho : o ≤ d.G := by unfold o; split <;> omega
      have := Finset.mem_range.mp hφ
      simp only [J,z,Finset.mem_product,Finset.mem_univ,Finset.mem_range]
      simp only [true_and]; exact ⟨this,by omega,by omega,by omega⟩
    have he := lowerBin_spot_at hd (off.counted hf) agree (fun _ _ => True) φ dir hab
      le_rfl le_rfl (fun _ => safe)
    simp only [lowerBin,phaseOf,ite_true,gridCum_mono X d.G hab.le] at he
    by_contra! hlt
    apply bad
    apply mem_iUnion₂.mpr
    refine ⟨z,hz,?_⟩
    change d.c^t ≤ halfBin d φ dir o (b-a) k (times f X)
    rw [show halfBin d φ dir o (b-a) k (times f X) = _ from he]
    exact pow_le_pow_right₀ hd.one hlt.le
  · exact (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
      (by positivity : 0 ≤ M*√d.n)).trans_eq (by ring)

end OracleCount.GridH1

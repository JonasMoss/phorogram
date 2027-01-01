module
public import HistogramAIC.LikelihoodOverhead
import Mathlib.Tactic

/-! One-observation bins for a reference-price trial.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n : ℕ} {X : Sample n} {l r t : ℝ}

/-- A gap in probability coordinates need only have a lower bound.
Its right endpoint supplies the required observation. -/
theorem singleton_trial (hl : 0 ≤ l) (hr : r ≤ 1) (h : l < r)
    (hc : binCount X l r = 1) (ht : 2 ≤ t) (hm : t ≤ mass n l r) :
    Bin X l r ∧ t - log t - 3 ≤ gain X l r := by
  have hn : 0 < (n:ℝ) := by
    by_contra! he
    unfold mass at hm
    rw [show (n:ℝ) = 0 by linarith [Nat.cast_nonneg (α:=ℝ) n]] at hm
    linarith
  have e : Bin X l r := by
    constructor
    · rw [div_le_iff₀ hn]
      have ha : mass n l r ≤ (r-l)*n*2 := by
        unfold mass cdf
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) hn.le)
          (show 0 ≤ 3-l-r by linarith)]
      linarith
    · by_contra! ha
      simp [binCount,ha] at hc
  refine ⟨e, ?_⟩
  have hb : -2 ≤ gain X l r - excess X l r := by
    rw [residual_eq e hl hr,← mul_one (-2:ℝ),← show (binCount X l r:ℝ) = 1 by exact_mod_cast hc]
    unfold binCount
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i hi
      have hp : 0 < density (X i) := by unfold density; linarith [hi.1]
      have hd : 0 < density ((l+r)/2) := by unfold density; linarith
      have ha := log_le_sub_one_of_pos (div_pos hp hd)
      rw [log_div hp.ne' hd.ne'] at ha
      have hu : density (X i) / density ((l+r)/2) ≤ 3 := by
        rw [div_le_iff₀ hd]
        unfold density
        linarith [hi.2]
      linarith
    simp
  have hp : 0 < t := by linarith
  have hd := log_le_sub_one_of_pos (div_pos (hp.trans_le hm) hp)
  rw [log_div (hp.trans_le hm).ne' hp.ne'] at hd
  have hu : mass n l r / t ≤ mass n l r - t + 1 := by
    rw [div_le_iff₀ hp]
    nlinarith
  unfold excess dev at hb
  rw [hc,Nat.cast_one,one_div,log_inv] at hb
  linarith

/-- Snap outwards from an empty probability interval, staying between
the two supplied witnesses. -/
theorem empty_trial (reg : Regular X) {u v : ℝ} (hu : u ≤ v)
    (empty : ∀ i, cdf (X i) ∉ Ioc u v)
    {a b : Fin n} (ha : cdf (X a) ≤ u) (hb : v < cdf (X b))
    (ht : 2 ≤ t) (hm : t ≤ n*(v-u)) :
    ∃ l r, X a ≤ l ∧ r ≤ X b ∧ obs X l ∧ obs X r ∧ Bin X l r ∧
      binCount X l r = 1 ∧ t - log t - 3 ≤ gain X l r := by
  let L := Finset.univ.filter fun i => cdf (X i) ≤ u
  let R := Finset.univ.filter fun i => v < cdf (X i)
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image L X ⟨a, by simp [L,ha]⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_min_image R X ⟨b, by simp [R,hb]⟩
  have hl := hi' a (by simp [L,ha])
  have hr := hj' b (by simp [R,hb])
  simp only [L,R,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
  have h : X i < X j := by
    by_contra! he
    have := strictMonoOn_cdf.monotoneOn (Ioo_subset_Icc_self (reg.inside j))
      (Ioo_subset_Icc_self (reg.inside i)) he
    linarith
  have hc : binCount X (X i) (X j) = 1 := by
    unfold binCount
    rw [Finset.sum_eq_single j]
    · simp [h]
    · intro k _ hk
      apply ite_eq_right
      intro hx
      have hk' : u < cdf (X k) := by
        by_contra! he
        exact hx.1.not_ge (hi' k (by simp [L,he]))
      have hkv : v < cdf (X k) := lt_of_not_ge fun he => empty k ⟨hk',he⟩
      exact hk (reg.inj (le_antisymm hx.2 (hj' k (by simp [R,hkv]))))
    simp
  have hm' : t ≤ mass n (X i) (X j) :=
    hm.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
  obtain ⟨e,g⟩ := singleton_trial (reg.inside i).1.le (reg.inside j).2.le h hc ht hm'
  exact ⟨_,_,hl,hr,⟨i,rfl⟩,⟨j,rfl⟩,e,hc,g⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

module
public import FactorFour.Sample
import Mathlib.Tactic

/-! Measurable fits with any positive tolerance exist, for every sample. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w : ℝ} {s t : Fin (k+1) → ℝ}

/-- Rational numbers plus multiples of w. -/
def Marks (w : ℝ) : Set ℝ := range fun p : ℚ × ℕ => (p.1:ℝ) + p.2 * w

theorem marks_add {x : ℝ} (h : x ∈ Marks w) : x + w ∈ Marks w := by
  obtain ⟨⟨q,j⟩,rfl⟩ := h
  exact ⟨(q,j+1),by push_cast; ring⟩

theorem marks_rat (q : ℚ) : (q:ℝ) ∈ Marks w := ⟨(q,0),by simp⟩

/-- Every feasible cut vector can be moved slightly to the left onto the marks. The widths stay
at least w even when some of them are equal to w. -/
theorem shift_left (ht : t ∈ Cuts k w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ Cuts k w, (∀ j, u j ∈ Marks w) ∧ ∀ j, t j - δ < u j ∧ u j ≤ t j := by
  choose r hr using fun j => exists_rat_btwn (show t j - δ < t j by linarith)
  let u : Fin (k+1) → ℝ := Fin.induction 0 fun i x =>
    if i.succ = Fin.last k then 1 else max (r i.succ:ℝ) (x + w)
  have u0 : u 0 = 0 := rfl
  have us (i : Fin k) : u i.succ =
      if i.succ = Fin.last k then 1 else max (r i.succ:ℝ) (u i.castSucc + w) := by
    unfold u; rw [Fin.induction_succ]
  have hu (j : Fin (k+1)) : u j ∈ Marks w ∧ t j - δ < u j ∧ u j ≤ t j := by
    induction j using Fin.induction with
    | zero => rw [u0,ht.1]; exact ⟨by simpa using marks_rat (w := w) 0,by linarith,le_rfl⟩
    | succ i hi =>
      rw [us]
      split_ifs with h
      · rw [h,ht.2.1]; exact ⟨by simpa using marks_rat (w := w) 1,by linarith,le_rfl⟩
      · refine ⟨?_,(hr _).1.trans_le (le_max_left _ _),max_le (hr _).2.le ?_⟩
        · rcases max_choice (r i.succ:ℝ) (u i.castSucc + w) with e | e <;> rw [e]
          exacts [marks_rat _,marks_add hi.1]
        · linarith [ht.2.2 i,hi.2.2]
  refine ⟨u,⟨u0,?_,fun i => ?_⟩,fun j => (hu j).1,fun j => (hu j).2⟩
  · have hk : k ≠ 0 := by
      rintro rfl
      have h1 := ht.1; have h2 := ht.2.1
      rw [show Fin.last 0 = 0 from rfl,h1] at h2
      exact zero_ne_one h2
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have := us (Fin.last l)
    rwa [Fin.succ_last,ite_eq_left rfl] at this
  · rw [us]
    split_ifs with h
    · have h1 := ht.2.2 i
      rw [h,ht.2.1] at h1
      linarith [(hu i.castSucc).2.2]
    · linarith [le_max_right (r i.succ:ℝ) (u i.castSucc + w)]

theorem exists_marks (hw : 0 < w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) {e : ℝ} (he : 0 < e) :
    ∃ u ∈ Cuts k w, (∀ j, u j ∈ Marks w) ∧ score X (fitted X u) ≤ score X (fitted X t) + e := by
  have hl (j : Fin (k+1)) : ∃ δ > 0, ∀ y, t j - δ < y → y ≤ t j → leftCDF X y = leftCDF X (t j) := by
    obtain ⟨l,hl,hs⟩ := (mem_nhdsLE_iff_exists_Ioc_subset (a := t j)).mp
      (left_const X (t j))
    have hl' : l < t j := hl
    exact ⟨t j - l,by linarith,fun y h1 h2 => hs ⟨by linarith,h2⟩⟩
  choose δ hδ hc using hl
  let ρ := min (Finset.univ.inf' ⟨0,Finset.mem_univ _⟩ δ) (e*w^2/(k+1))
  have hρ : 0 < ρ := lt_min ((Finset.lt_inf'_iff _).mpr fun j _ => hδ j) (by positivity)
  obtain ⟨u,hu,hm,hn⟩ := shift_left ht hρ
  refine ⟨u,hu,hm,?_⟩
  have hq (j) : leftCDF X (u j) = leftCDF X (t j) := by
    refine hc j _ ?_ (hn j).2
    have := (min_le_left _ _ : ρ ≤ _).trans (Finset.inf'_le δ (Finset.mem_univ j))
    linarith [(hn j).1]
  have hf (i) : freq X u i = freq X t i := by
    rw [freq_cdf hw.le hu,freq_cdf hw.le ht,hq,hq]
  rw [score_fitted hw hu,score_fitted hw ht]
  simp only [hf]
  have h1 (i : Fin k) : freq X t i^2/width t i ≤ freq X t i^2/width u i + e/(k+1) := by
    have a := width_pos hw ht i
    have b := width_pos hw hu i
    have c : freq X t i^2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (freq_abs hw.le ht X i)
    have d : width u i - width t i ≤ ρ := by
      unfold width; linarith [(hn i.succ).2,(hn i.castSucc).1]
    have g : freq X t i^2/width t i - freq X t i^2/width u i =
        freq X t i^2*(width u i - width t i)/(width t i*width u i) := by field_simp
    have hww : w^2 ≤ width t i*width u i := by
      rw [sq]; exact mul_le_mul (ht.2.2 i) (hu.2.2 i) hw.le a.le
    have : freq X t i^2*(width u i - width t i)/(width t i*width u i) ≤ e/(k+1) := by
      rw [div_le_iff₀ (mul_pos a b)]
      have h2 : freq X t i^2*(width u i - width t i) ≤ ρ :=
        (mul_le_mul_of_nonneg_left d (sq_nonneg _)).trans (mul_le_of_le_one_left hρ.le c)
      have h3 : e*w^2/(k+1) = e/(k+1)*w^2 := by ring
      exact (h2.trans (min_le_right _ _)).trans
        (h3.trans_le (mul_le_mul_of_nonneg_left hww (by positivity)))
    linarith
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  have h3 : (k:ℝ)*(e/(k+1)) ≤ e := by
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- For every width and positive tolerance there is a measurable fit. -/
theorem exists_fits (hw : 0 < w) (hs : s ∈ Cuts k w) (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ T : (Fin n → ℝ) → Fin (k+1) → ℝ, Fits w e T := by
  classical
  let S : Set (Fin (k+1) → ℝ) := {u | u ∈ Cuts k w ∧ ∀ j, u j ∈ Marks w}
  have hS : S.Countable := by
    have h := Set.countable_univ_pi (s := fun _ : Fin (k+1) => Marks w) fun _ => countable_range _
    exact h.mono fun u hu => mem_univ_pi.mpr hu.2
  have hne : S.Nonempty := by
    obtain ⟨u,hu,hm,_⟩ := shift_left hs one_pos
    exact ⟨u,hu,hm⟩
  obtain ⟨g,hg⟩ := hS.exists_eq_range hne
  have hgm (i) : g i ∈ S := hg ▸ mem_range_self i
  let c := fun (X : Fin n → ℝ) i => score X (fitted X (g i))
  have hc (i) : Measurable fun X => c X i := by
    unfold c
    simp only [score_fitted hw (hgm i).1]
    exact (Finset.measurable_fun_sum _ fun l _ => ((freq_meas (T := fun _ => g i) hw.le
      measurable_const (fun _ => (hgm i).1) l).pow_const 2).div_const _).neg
  have hb (X) (i) : -(k*(1/w)) ≤ c X i := by
    unfold c
    rw [score_fitted hw (hgm i).1,neg_le_neg_iff]
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => freq X (g i) l^2/width (g i) l) (1/w) fun l _ => by
        refine div_le_div₀ zero_le_one ?_ hw ((hgm i).1.2.2 l)
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (freq_abs hw.le (hgm i).1 X l)
    rwa [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
  let P := fun X i => ∀ l, c X i ≤ c X l + e/2
  have hP (X) : ∃ i, P X i := by
    obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt (show ⨅ i, c X i < (⨅ i, c X i) + e/2 by linarith)
    exact ⟨i,fun l => hi.le.trans (add_le_add_left (ciInf_le
      ⟨-(k*(1/w)),by rintro _ ⟨i,rfl⟩; exact hb X i⟩ l) _)⟩
  refine ⟨fun X => g (Nat.find (hP X)),?_,fun X => (hgm _).1,fun X t ht => ?_⟩
  · refine (measurable_from_nat (f := g)).comp (measurable_find hP fun i => ?_)
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le (hc i) ((hc l).add_const _)
  · obtain ⟨u,hu,hm,h⟩ := exists_marks hw ht X (half_pos he)
    obtain ⟨l,rfl⟩ : u ∈ range g := hg ▸ ⟨hu,hm⟩
    have := Nat.find_spec (hP X) l
    change c X _ ≤ _
    change c X l ≤ _ at h
    linarith

end OracleCount.FactorFour

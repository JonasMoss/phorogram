module
public import Penalised.FastUpper
import Mathlib.Tactic

/-! Simultaneous bias and weighted-count bounds for a deterministic competitor. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Real Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {a V C R c d H w L M b B : ℝ} {P D : Bins}

theorem sum_match (h : Regular f g a V C) (ha : 0 ≤ a) (hV : 0 ≤ V)
    (hr : 0 < R) (hr1 : R ≤ 1) (hc : 0 < c) (hd : 0 < d)
    (hm : M = ∫ x in (0:ℝ)..1, profile f g a x) (hD : FreePartition D)
    (hi : IntervalIntegrable (speed f g) volume 0 1)
    (hs : ∀ e ∈ D, SmoothCell f g a R e ∧ ∃ p ∈ P, Fitted (speed f g) (c*d) R H p e) :
    R*c*M ≤ total D (powerWeight f a)/d ∧
    R^2*(total D (powerWeight f a)/d) ≤ c*M+P.card*V/d ∧
    R^6*M ≤ 12*c^2*scaledBias f a d D ∧
    12*R^4*c^2*scaledBias f a d D ≤ M := by
  let v := powerWeight f a
  let m := inc (profile f g a)
  let F := gap f (phi a)
  have pt (e) (he : e ∈ D) :
      R*(c*d)*m e ≤ v e ∧
      R^2*v e ≤ c*d*m e + (if e ∈ P then V else 0) ∧
      R^6*m e ≤ 12*(c*d)^2*F e ∧
      12*R^4*(c*d)^2*F e ≤ m e := by
    obtain ⟨hsm,p,hp,hfit⟩ := hs e he
    have he' : Inside e := hD.proper _ he
    have sub := Icc_subset_Icc he'.1 he'.2.2
    have hi' := hi.mono_set (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
      rw [uIcc_of_le he'.2.1.le,uIcc_of_le zero_le_one]; exact sub)
    have hv : 0 ≤ v e ∧ v e ≤ V := by
      obtain ⟨x,hx,hx'⟩ := avg_attained h.cont he'
      have hx'' := sub (Ioo_subset_Icc_self hx)
      change 0 ≤ avg f e^a ∧ avg f e^a ≤ V
      rw [← hx']
      exact ⟨rpow_nonneg (h.pos _ hx'').le _,h.weight _ hx''⟩
    have hn : 0 ≤ m e := intervalIntegral.integral_nonneg he'.2.1.le
      fun x hx => h.nn x (sub hx)
    have hq : 0 ≤ c*d*inc (speed f g) e := by
      apply mul_nonneg (by positivity)
      apply intervalIntegral.integral_nonneg he'.2.1.le
      intro x hx
      have := h.pos _ (sub hx)
      unfold speed
      positivity
    have hu : c*d*inc (speed f g) e ≤ 1 := by
      rcases hfit with ⟨rfl,hz⟩|h'
      · simp [hz]
      exact h'.2.2
    obtain ⟨h1,h2⟩ := cell_count h he' hsm hi'
    refine ⟨?_,?_,?_,?_⟩
    · unfold v m
      linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ c*d by positivity),
        mul_le_mul_of_nonneg_left hu hv.1]
    · rcases hfit with ⟨rfl,hz⟩|⟨_,hlo,_⟩
      · simp only [hp, ↓reduceIte]
        exact (mul_le_of_le_one_left hv.1 (pow_le_one₀ hr.le hr1)).trans
          (hv.2.trans (le_add_of_nonneg_left (by positivity)))
      have hc' : 0 ≤ (if e ∈ P then V else 0) := by split <;> simp [hV]
      apply le_add_of_le_of_nonneg _ hc'
      unfold v m
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ c*d by positivity),
        mul_le_mul_of_nonneg_left hlo (mul_nonneg hr.le hv.1)]
    · have hl := lower_cell h ha he' hr hsm hi'
      have hlow : R^2*m e ≤ (c*d*inc (speed f g) e)^2*m e := by
        rcases hfit with ⟨rfl,hz⟩|⟨_,hlo,_⟩
        · rw [hz,mul_zero] at h2
          have heq := le_antisymm (nonpos_of_mul_nonpos_right h2 hr) hn
          unfold m; rw [heq,mul_zero,mul_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hlo 2) hn
      unfold F m at *
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (c*d)),
        mul_le_mul_of_nonneg_left hlow (show 0 ≤ R^4 by positivity)]
    · have h3 := upper_cell h ha he' hr hsm hi'
      unfold F m
      linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (c*d)),
        mul_le_mul_of_nonneg_right (pow_le_one₀ hq hu (n := 2)) hn]
  have hm' : ∑ e ∈ D, m e = M := (sum_integral_eq hD h.integ).trans hm.symm
  have h1 := Finset.sum_le_sum (fun e he => (pt e he).1)
  have h2 := Finset.sum_le_sum (fun e he => (pt e he).2.1)
  have h4 := Finset.sum_le_sum (fun e he => (pt e he).2.2.1)
  have h3 := Finset.sum_le_sum (fun e he => (pt e he).2.2.2)
  rw [← Finset.mul_sum,← Finset.mul_sum,hm'] at h4
  rw [← Finset.mul_sum,hm'] at h1 h3
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,hm',← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul] at h2
  have hcard : (D.filter fun e => e ∈ P).card ≤ P.card :=
    Finset.card_le_card fun _ he => (Finset.mem_filter.mp he).2
  have hcap := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (↑_ : ℝ) ≤ _) hV
  unfold total scaledBias
  unfold total
  unfold v at h1 h2
  unfold F at h3 h4
  refine ⟨(le_div_iff₀ hd).mpr (by linarith only [h1]),?_,by linarith only [h4],by linarith only [h3]⟩
  rw [← mul_div_assoc,div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [h2,hcap]

/-- A fixed decomposition into flats and slopes. On slopes the speed
has upper and lower bounds in integral form on all subintervals. -/
structure Layout (f g : ℝ → ℝ) (a b B : ℝ) (P : Bins) (k : ℕ) : Prop where
  lo : 0 < b
  hi : 0 < B
  pieces : Valid b P
  integ : IntervalIntegrable (speed f g) volume 0 1
  bounds : ∀ p ∈ P, inc (speed f g) p = 0 ∨
    ∀ e, Subcell e p → b*(e.2-e.1) ≤ inc (speed f g) e ∧ inc (speed f g) e ≤ B*(e.2-e.1)
  smooth : ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ e, Subcell e p →
    (inc (speed f g) p = 0 ∨ e.2-e.1 ≤ 1/L^k) → SmoothCell f g a (1-1/L) e

variable {k : ℕ}

theorem competitor (h : Regular f g a V C) (ha : 0 ≤ a) (hV : 0 ≤ V)
    (hP : Layout f g a b B P k) (hc : 0 < c) (hd : 0 < d)
    (hm : M = ∫ x in (0:ℝ)..1, profile f g a x)
    (hl : 2 ≤ L) (hsize : L ≤ c*d*(b*b)) (hmesh : L^k ≤ c*d*b)
    (hw : w ≤ 1/(2*c*d*B)) (hu : splitAt d L < 1/(2*c*d*B))
    (hb : 1/(2*c*d*B) ≤ b)
    (hsm : ∀ p ∈ P, ∀ e, Subcell e p →
      (inc (speed f g) p = 0 ∨ e.2-e.1 ≤ 1/L^k) → SmoothCell f g a (1-1/L) e) :
    ∃ D, Valid w D ∧ shorts D (splitAt d L) = ∅ ∧
      (1-1/L)*c*M ≤ priceCount f a L d D ∧
      (1-1/L)^2*priceCount f a L d D ≤ c*M+P.card*V/d ∧
      (1-1/L)^6*M ≤ 12*c^2*scaledBias f a d D ∧
      12*(1-1/L)^4*c^2*scaledBias f a d D ≤ M := by
  have hB := hP.hi
  have hb' := hP.lo
  have hl' : 0 < L := by linarith
  have hr : 1/2 ≤ 1-1/L := by
    have : 1/L ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hl
    linarith
  have hr' : 0 < 1-1/L := by linarith
  have hp : Valid (1/(2*c*d*B)) P :=
    ⟨hP.pieces.1,fun p h => hb.trans (hP.pieces.2 _ h)⟩
  have hi (p) (hx : p ∈ P) : IntervalIntegrable (speed f g) volume p.1 p.2 := by
    obtain ⟨h1,h2,h3⟩ := hp.1.proper _ hx
    apply hP.integ.mono_set
    rw [uIcc_of_le h2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc h1 h3
  obtain ⟨D,hD,he⟩ := construct hp (mul_pos hc hd) hr' hi (H := 1/L^k) (by
    intro p hx
    rcases hP.bounds _ hx with hz|hs
    · exact .inl hz
    have hlow := (mul_le_mul_of_nonneg_left (hP.pieces.2 p hx) hb'.le).trans
      (hs p ⟨le_rfl,(hp.1.proper _ hx).2.1,le_rfl⟩).1
    refine .inr ⟨lt_of_lt_of_le (by positivity) hlow,?_,?_⟩
    · have hle := hsize.trans (mul_le_mul_of_nonneg_left hlow (mul_pos hc hd).le)
      field_simp
      linarith
    intro e hsub
    obtain ⟨h1,h2⟩ := hs _ hsub
    constructor
    · intro hx'
      rw [div_le_iff₀ (by positivity : 0 < 2*c*d*B)]
      linarith only [hr,hx',mul_le_mul_of_nonneg_left h2 (mul_pos hc hd).le]
    intro hx'
    rw [le_div_iff₀ (by positivity : 0 < L^k)]
    linarith only [hx',mul_le_mul_of_nonneg_left h1 (mul_pos hc hd).le,
      mul_le_mul_of_nonneg_right hmesh (sub_nonneg.mpr hsub.2.1.le)])
  have hlong (e) (hx : e ∈ D) := hu.trans_le (hD.2 e hx)
  have hEq : longs D (splitAt d L) = D := Finset.filter_true_of_mem fun e hx => (hlong e hx).not_ge
  refine ⟨D,⟨hD.1,fun e hx => hw.trans (hD.2 _ hx)⟩,
    Finset.filter_eq_empty_iff.mpr (fun e hx => (hlong e hx).not_ge),?_⟩
  unfold priceCount
  rw [hEq]
  apply sum_match h ha hV hr' (by linarith [show 0 < 1/L by positivity]) hc hd hm hD.1 hP.integ
    (P := P) (H := 1/L^k)
  intro e hx
  obtain ⟨p,hp,hsub,hf⟩ := he e hx
  exact ⟨hsm _ hp e hsub (hf.imp And.right And.left),p,hp,hf⟩

end OracleCount.Penalised.Extreme.Fast.Bias

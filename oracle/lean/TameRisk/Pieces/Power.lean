module

public import TameRisk.Pieces.Term

/-! # Finitely many monotone pieces: the class F is an integrable power above 4

Written proof: `oracle/explore/square.md`, Lemma 0. The proof here has no dyadic pieces. By `term`, the term of an
interval with no cut inside is at most the movement of one monotone function W. An interval that crosses a cut costs
at most 1/κ more, and at most one interval crosses each cut. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk SquareRisk SquareRisk.Facts
namespace Pieces

variable {f : ℝ → ℝ} {p s : ℝ}

/-- A power above 4 gives an integral of (1+f²)^s. -/
theorem top_int (h : QDens f) {δ : ℝ} (hδ : 0 < δ)
    (hi : Integrable (fun x => f x ^ (4+δ)) unitVol) : Integrable (top f (2+δ/2)) unitVol := by
  have : IsFiniteMeasure unitVol := by rw [unitVol]; infer_instance
  have hs : 0 ≤ 2+δ/2 := by linarith
  refine ((integrable_const ((2:ℝ)^(2+δ/2))).add (hi.const_mul ((2:ℝ)^(2+δ/2)))).mono'
    (((h.meas.pow_const 2).const_add 1).pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h0 := sq_nonneg' f x
  have e : sq f x ^ (2+δ/2) = f x ^ (4+δ) := by
    rw [SquareRisk.sq, ← Real.rpow_natCast, ← Real.rpow_mul (h.nonneg x)]
    congr 1; push_cast; ring
  simp only [Pi.add_apply, top]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [← e, ← Real.mul_rpow zero_le_two h0]
  have h2 : (0:ℝ) ≤ 2^(2+δ/2) := by positivity
  rcases le_total (sq f x) 1 with h1 | h1
  · have := Real.rpow_le_rpow (by linarith) (show 1 + sq f x ≤ 2 by linarith) hs
    have := Real.rpow_nonneg (mul_nonneg zero_le_two h0) (2+δ/2)
    linarith
  · have := Real.rpow_le_rpow (by linarith) (show 1 + sq f x ≤ 2 * sq f x by linarith) hs
    linarith

/-- If f is monotone on an interval, so is (1+f²)^(-κ). -/
theorem mono_neg {κ : ℝ} (hκ : 0 < κ) (hf : ∀ x, 0 ≤ f x) {t : Set ℝ} (h : Mono f t) :
    Mono (fun x => (1 + sq f x) ^ (-κ)) t := by
  have key {x y : ℝ} (hxy : f x ≤ f y) : (1 + sq f y) ^ (-κ) ≤ (1 + sq f x) ^ (-κ) := by
    have h1 := pow_le_pow_left₀ (hf x) hxy 2
    have h2 := sq_nonneg' f x
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by simp only [SquareRisk.sq]; linarith)
      (by linarith)
  exact h.elim (fun h => Or.inr fun x hx y hy hxy => key (h hx hy hxy))
    (fun h => Or.inl fun x hx y hy hxy => key (h hx hy hxy))

/-- **Finitely many monotone pieces and an integrable power above 4 give a finite roughness.** -/
theorem rough_of (h : QDens f) (hm : MonoPieces f) (hi : Integrable (top f s) unitVol)
    (hp : 2/3 < p) (hp1 : p < 1) (hκ : 0 < kap p s) : ∃ V, RoughLE (sq f) p V := by
  classical
  obtain ⟨E, hE⟩ := hm
  have hu (x : ℝ) : 1 ≤ 1 + sq f x := le_add_of_nonneg_right (sq_nonneg' f x)
  have hG0 (x : ℝ) : 0 < (1 + sq f x) ^ (-kap p s) := Real.rpow_pos_of_pos (by linarith [hu x]) _
  have hG1 (x : ℝ) : (1 + sq f x) ^ (-kap p s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hu x) (by linarith)
  have hw (I : ℝ × ℝ) : ∃ w : ℝ → ℝ, Monotone w ∧ (I ∈ ends E ×ˢ ends E → Free E I.1 I.2 →
      ∀ l r, I.1 ≤ l → l < r → r ≤ I.2 → ∃ d, 0 < d ∧ ∀ x ∈ Ioo l r,
        (1 + sq f x) ^ (-kap p s) ≤ d ∧ d ≤ (1 + sq f x) ^ (-kap p s) + (w r - w l)) := by
    by_cases hI : I ∈ ends E ×ˢ ends E ∧ Free E I.1 I.2 ∧ I.1 < I.2
    · have hI1 := Finset.mem_product.mp hI.1
      obtain ⟨w, h1, h2⟩ := weight hG0 hG1 (mono_neg hκ h.nonneg
        (hE I.1 I.2 (ends_mem hI1.1).1 hI.2.2 (ends_mem hI1.2).2 hI.2.1))
      exact ⟨w, h1, fun _ _ => h2⟩
    · exact ⟨0, monotone_const, fun h1 h2 l r h3 h4 h5 =>
        absurd ⟨h1, h2, h3.trans_lt (h4.trans_le h5)⟩ hI⟩
  choose w hw1 hw2 using hw
  have hii (l r) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : IntervalIntegrable (top f s) volume l r :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi).mono_set
      (uIcc_sub_unit hl hlr hr)
  have ht0 (x : ℝ) : 0 ≤ top f s x := Real.rpow_nonneg (by linarith [hu x]) _
  set P := ends E ×ˢ ends E
  set W : ℝ → ℝ := fun x => (∑ I ∈ P, w I x) / kap p s + ∫ y in (0:ℝ)..x, top f s y
  have hN (l r) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      (∫ y in (0:ℝ)..r, top f s y) - (∫ y in (0:ℝ)..l, top f s y) = ∫ y in l..r, top f s y :=
    intervalIntegral.integral_interval_sub_left (hii 0 r le_rfl (hl.trans hlr) hr)
      (hii 0 l le_rfl hl (hlr.trans hr))
  have hW (l r) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      (∑ I ∈ P, (w I r - w I l)) / kap p s + ∫ y in l..r, top f s y = W r - W l := by
    rw [← hN l r hl hlr hr, Finset.sum_sub_distrib]; simp only [W]; ring
  have hWn (l r) (hlr : l ≤ r) : 0 ≤ ∑ I ∈ P, (w I r - w I l) :=
    Finset.sum_nonneg fun I _ => sub_nonneg.mpr (hw1 I hlr)
  have hWm : MonotoneOn W (Icc 0 1) := fun l hl r hr hlr => by
    rw [← sub_nonneg, ← hW l r hl.1 hlr hr.2]
    exact add_nonneg (div_nonneg (hWn l r hlr) hκ.le)
      (intervalIntegral.integral_nonneg_of_forall hlr ht0)
  refine ⟨W 1 - W 0 + E.card * (1 / kap p s), fun S hS => ?_⟩
  have hT (I) (hI : I ∈ S) : (bias (sq f) I.1 I.2 / (I.2-I.1)) ^ (p/2) * (I.2-I.1) ^ (1-p) ≤
      (W I.2 - W I.1) + if ¬ Free E I.1 I.2 then 1 / kap p s else 0 := by
    obtain ⟨h1, h2, h3⟩ := hS.sub I hI
    rw [← hW _ _ h1 h2.le h3]
    by_cases hF : Free E I.1 I.2
    · obtain ⟨a, ha, b, hb, hal, hrb, hab⟩ := cover h1 h3 hF
      have hmem : (a,b) ∈ P := Finset.mem_product.mpr ⟨ha, hb⟩
      obtain ⟨d, hd, hd'⟩ := hw2 (a,b) hmem hab I.1 I.2 hal h2 hrb
      refine (term h (hii _ _ h1 h2.le h3) hp hp1 hκ h1 h2 h3 hd (sub_nonneg.mpr (hw1 _ h2.le))
        hd').trans ?_
      rw [ite_eq_right (not_not.mpr hF), add_zero]
      gcongr
      exact Finset.single_le_sum (f := fun J => w J I.2 - w J I.1)
        (fun J _ => sub_nonneg.mpr (hw1 J h2.le)) hmem
    · refine (term h (hii _ _ h1 h2.le h3) hp hp1 hκ h1 h2 h3 one_pos zero_le_one fun x _ =>
        ⟨hG1 x, by linarith [hG0 x]⟩).trans ?_
      rw [ite_eq_left hF]
      linarith [div_nonneg (hWn _ _ h2.le) hκ.le]
  refine (Finset.sum_le_sum hT).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add (hS.sum_mono hWm) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast cross_card hS E

end Pieces
open Pieces

/-- **Lemma 0.** For finitely many monotone pieces, f² has a finite roughness of an order above 2/3 if and only if a
power of f above 4 is integrable. -/
theorem piecesPower : PiecesPower := by
  intro f h hm
  constructor
  · rintro ⟨p, V, hp, hV⟩
    obtain ⟨δ, hδ, hi⟩ := moment (nice_cut h) (roughLE_congr (sq_eqOn (cut_eqOn f)) hV) hp
    refine ⟨δ, hδ, hi.congr ?_⟩
    rw [unitVol]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [cut_eqOn f hx]
  · rintro ⟨δ, hδ, hi⟩
    have h1 : 2/3 < (2+δ/2)/(3+δ/2) := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h2 : (2+δ/2)/(3+δ/2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    obtain ⟨p, hp, hp'⟩ := _root_.exists_between h1
    have h3 := (lt_div_iff₀ (by positivity)).mp hp'
    obtain ⟨V, hV⟩ := rough_of h hm (top_int h hδ hi) hp (hp'.trans h2)
      (div_pos (by nlinarith) (by linarith))
    exact ⟨p, V, hp, hV⟩

end OracleCount.TameRisk

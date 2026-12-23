module

public import SharpCount.DeficitPieces
public import SharpCount.SampleCell
import Mathlib.Tactic

/-! # Charges for bad pieces

Each contact owns an up-crossing in each of its two bins. This bounds the number of contacts whose
piece leaves the good intervals, lies in a bin that is too high, has an observation right after or
right before the contact, is long, or lies in a given set. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {P : Bins} {x : ℝ}

/-! ### One piece -/

section One
variable {u v h β : ℝ}

theorem Piece.occ_left (hP : FreePartition P) (p : Piece X P u x v h) : 0 < sampleMass X u x := by
  rw [p.mass_left]; exact mul_pos p.pos (sub_pos.mpr (p.lt hP).2.1)

theorem Piece.occ_right (hP : FreePartition P) (p : Piece X P u x v h) : 0 < sampleMass X x v := by
  rw [p.mass_right]; exact mul_pos p.pos (sub_pos.mpr (p.lt hP).2.2.1)

theorem mass_pos_nat {l r : ℝ} (hn : 0 < sampleMass X l r) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simp [sampleMass] at hn
  · exact hn'

/-- Both bins hold at least one observation. -/
theorem Piece.width (hP : FreePartition P) (p : Piece X P u x v h) :
    1 ≤ n*h*(x-u) ∧ 1 ≤ n*h*(v-x) := by
  obtain ⟨-, h1, h2, -⟩ := p.lt hP
  have a1 := countLt_lt h1.le (p.occ_left hP)
  have a2 := countLt_lt h2.le (p.occ_right hP)
  have b1 := mul_sampleMass X h1.le
  have b2 := mul_sampleMass X h2.le
  rw [p.mass_left] at b1
  rw [p.mass_right] at b2
  have c1 : (countLt X u : ℝ) + 1 ≤ countLt X x := by exact_mod_cast a1
  have c2 : (countLt X x : ℝ) + 1 ≤ countLt X v := by exact_mod_cast a2
  constructor <;> linarith

/-- The gap on the two bins. -/
theorem Piece.gap_right (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i) (p : Piece X P u x v h) {y : ℝ}
    (hy : y ∈ Icc x v) : gap X P y = countLt X y - countLt X x - n*h*(y-x) := by
  have h2 := (sub_pos.mpr (p.lt hP).2.2.1).ne'
  have e : sampleHeight X x v = h := by rw [sampleHeight, p.mass_right, mul_div_cancel_right₀ _ h2]
  rw [gap_bin hP hX p.right hy, binCount]
  simp only [e]; ring

theorem Piece.gap_left (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i) (p : Piece X P u x v h) {y : ℝ}
    (hy : y ∈ Icc u x) : gap X P y = countLt X y - countLt X x + n*h*(x-y) := by
  have h1 := (p.lt hP).2.1
  have h2 := (sub_pos.mpr h1).ne'
  have e : sampleHeight X u x = h := by rw [sampleHeight, p.mass_left, mul_div_cancel_right₀ _ h2]
  have h3 := mul_sampleMass X h1.le
  rw [p.mass_left] at h3
  rw [gap_bin hP hX p.left hy, binCount]
  simp only [e]
  linear_combination -h3

/-- An observation soon after the contact gives an up-crossing that is not β-robust. -/
theorem Piece.weak_right (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i) (p : Piece X P u x v h)
    (hβ1 : β < 1) (ho : ∃ i, X i ∈ Ico x (x + β/(n*h))) :
    ∃ i, X i ∈ Ico x v ∧ gap X P (X i) ∈ Ioc (-1:ℝ) 0 ∧ -β ≤ gap X P (X i) := by
  classical
  obtain ⟨i, hi⟩ := ho
  have hn : (0:ℝ) < n := by exact_mod_cast mass_pos_nat (p.occ_left hP)
  have hnh : 0 < n*h := mul_pos hn p.pos
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun k => x ≤ X k) X
    ⟨i, by simpa using hi.1⟩
  have hj1 : x ≤ X j := (Finset.mem_filter.mp hj).2
  have hj2 : X j < x + β/(n*h) := (hm i (by simpa using hi.1)).trans_lt hi.2
  have h1 : n*h*(X j - x) < β := by
    have : X j - x < β/(n*h) := by linarith
    rw [lt_div_iff₀ hnh] at this; linarith
  have h2 := (p.width hP).2
  have h3 : X j < v := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc x) hnh.le
    linarith
  have h4 : countLt X (X j) = countLt X x := by
    refine le_antisymm (Finset.card_le_card (Finset.monotone_filter_right _ fun k _ hk => ?_))
      (countLt_mono X hj1)
    by_contra hc
    exact (hm k (by simpa using hc)).not_gt hk
  have h5 := p.gap_right hP hX ⟨hj1, h3.le⟩
  have h6 : 0 ≤ n*h*(X j - x) := mul_nonneg hnh.le (sub_nonneg.mpr hj1)
  rw [h4, sub_self, zero_sub] at h5
  exact ⟨j, ⟨hj1, h3⟩, ⟨by linarith, by linarith⟩, by linarith⟩

/-- An observation shortly before the contact gives an up-crossing that is not β-robust. -/
theorem Piece.weak_left (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X)
    (p : Piece X P u x v h) (hβ1 : β < 1) (ho : ∃ i, X i ∈ Ico (x - β/(n*h)) x) :
    ∃ i, X i ∈ Ico u x ∧ gap X P (X i) ∈ Ioc (-1:ℝ) 0 ∧ gap X P (X i) + 1 ≤ β := by
  obtain ⟨i, hio⟩ := ho
  have hn : (0:ℝ) < n := by exact_mod_cast mass_pos_nat (p.occ_left hP)
  have hnh : 0 < n*h := mul_pos hn p.pos
  obtain ⟨q, hq1, hq2, hq3⟩ := prev_obs hio.2
  have h1 : n*h*(x - X q) ≤ β := by
    have : x - X q ≤ β/(n*h) := by linarith [hio.1]
    rw [le_div_iff₀ hnh] at this; linarith
  have h2 := (p.width hP).1
  have h3 : u ≤ X q := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left hc.le x) hnh.le
    linarith
  have h4 : (countLt X x : ℝ) = countLt X (X q) + 1 := by
    exact_mod_cast countLt_step hi hq2 hq3
  have h5 := p.gap_left hP hX ⟨h3, hq2.le⟩
  have h6 : 0 < n*h*(x - X q) := mul_pos hnh (sub_pos.mpr hq2)
  rw [h4] at h5
  exact ⟨q, ⟨h3, hq2⟩, ⟨by linarith, by linarith⟩, by linarith⟩

end One

/-! ### Counting -/

section Family
variable {N : Finset ℝ} {u v h : ℝ → ℝ} {f : ℝ → ℝ} {M β w : ℝ} {I : Set ℝ}

/-- Pieces inside I are at most as many as the up-crossings in I. -/
theorem card_inside (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X)
    (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x)) (hI : ∀ x ∈ N, Ico x (v x) ⊆ I) :
    N.card ≤ ups X P I := by
  refine card_le_right hP hN fun x hx => ?_
  obtain ⟨i, h1, h2⟩ := bin_exists_up hP hX hi (hN x hx).right ((hN x hx).occ_right hP)
  exact ⟨i, h1, hI x hx h1, h2⟩

/-- Pieces that are not inside one of the intervals. -/
theorem card_leaving (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X)
    (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x)) (G : Finset (ℝ × ℝ))
    (hG : ∀ x ∈ N, ∀ p ∈ G, ¬ (p.1 ≤ u x ∧ v x ≤ p.2)) :
    N.card ≤ ups X P (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card := by
  classical
  let A := N.filter fun x => Ico x (v x) ⊆ (⋃ p ∈ G, Icc p.1 p.2)ᶜ
  let E (t : ℝ) := N.filter fun x => t ∈ Icc (u x) (v x)
  have hA : A.card ≤ ups X P (⋃ p ∈ G, Icc p.1 p.2)ᶜ :=
    card_inside hP hX hi (fun x hx => hN x (Finset.mem_filter.mp hx).1)
      fun x hx => (Finset.mem_filter.mp hx).2
  have hsub : N ⊆ A ∪ G.biUnion fun p => E p.1 ∪ E p.2 := by
    intro x hx
    by_cases h1 : Ico x (v x) ⊆ (⋃ p ∈ G, Icc p.1 p.2)ᶜ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
    rw [not_subset] at h1
    obtain ⟨y, hy, hyp⟩ := h1
    simp only [mem_compl_iff, not_not, mem_iUnion, exists_prop] at hyp
    obtain ⟨p, hp, hyp⟩ := hyp
    have h2 := ((hN x hx).lt hP).2.1
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩)
    simp only [E, Finset.mem_union, Finset.mem_filter]
    by_cases h3 : p.1 ≤ u x
    · have h4 : p.2 < v x := lt_of_not_ge fun h => hG x hx p hp ⟨h3, h⟩
      exact .inr ⟨hx, h2.le.trans (hy.1.trans hyp.2), h4.le⟩
    · exact .inl ⟨hx, (not_le.mp h3).le, hyp.1.trans hy.2.le⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hA ?_))
  rw [mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun p _ => (Finset.card_union_le _ _).trans ?_
  exact Nat.add_le_add (card_point hP hN p.1) (card_point hP hN p.2)

theorem card_weak_right (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i)
    (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x)) (hβ1 : β < 1)
    (hI : ∀ x ∈ N, Icc (u x) (v x) ⊆ I) (ho : ∀ x ∈ N, ∃ i, X i ∈ Ico x (x + β/(n*h x))) :
    N.card ≤ weakUps β X P I := by
  refine card_le_right hP hN fun x hx => ?_
  obtain ⟨i, h1, h2, h3⟩ := (hN x hx).weak_right hP hX hβ1 (ho x hx)
  have h4 := ((hN x hx).lt hP).2.1
  exact ⟨i, h1, hI x hx ⟨h4.le.trans h1.1, h1.2.le⟩, h2, .inl h3⟩

theorem card_weak_left (hP : FreePartition P) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X)
    (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x)) (hβ1 : β < 1)
    (hI : ∀ x ∈ N, Icc (u x) (v x) ⊆ I) (ho : ∀ x ∈ N, ∃ i, X i ∈ Ico (x - β/(n*h x)) x) :
    N.card ≤ weakUps β X P I := by
  refine card_le_left hP hN fun x hx => ?_
  obtain ⟨i, h1, h2, h3⟩ := (hN x hx).weak_left hP hX hi hβ1 (ho x hx)
  have h4 := ((hN x hx).lt hP).2.2.1
  exact ⟨i, h1, hI x hx ⟨h1.1, h1.2.le.trans h4.le⟩, h2, .inr h3⟩

/-- Long pieces. The bins of a partition have total length one. -/
theorem card_long (hP : FreePartition P) (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x))
    (hl : ∀ x ∈ N, w ≤ v x - u x) : w*N.card ≤ 2 := by
  classical
  have h1 : ∑ e ∈ P, (e.2-e.1) = 1 := by
    have := (hP.integrate X (fun _ _ => (1:ℝ)) fun _ => continuous_const).2
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
    exact this.symm
  have key (b : ℝ → ℝ × ℝ) (hb : ∀ x ∈ N, b x ∈ P) (hinj : (N : Set ℝ).InjOn b) :
      ∑ x ∈ N, ((b x).2 - (b x).1) ≤ 1 := by
    rw [← h1, ← Finset.sum_image (f := fun e : ℝ × ℝ => e.2-e.1) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hb) fun e he _ => ?_
    exact (sub_pos.mpr (hP.proper e he).2.1).le
  have h2 := key (fun x => (u x, x)) (fun x hx => (hN x hx).left) fun _ _ _ _ h =>
    congrArg Prod.snd h
  have h3 := key (fun x => (x, v x)) (fun x hx => (hN x hx).right) fun _ _ _ _ h =>
    congrArg Prod.fst h
  have h4 := Finset.card_nsmul_le_sum N (fun x => v x - u x) w hl
  have h5 : ∑ x ∈ N, (v x - u x) = ∑ x ∈ N, (x - u x) + ∑ x ∈ N, (v x - x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [nsmul_eq_mul] at h4
  simp only at h2 h3
  linarith

/-- High bins cost loss. -/
theorem card_high (hP : FreePartition P) (hN : ∀ x ∈ N, Piece X P (u x) x (v x) (h x))
    (hf : Continuous f) (hM : 0 < M) (hfM : ∀ x, f x ≤ M/2) (hh : ∀ x ∈ N, M < h x) :
    M*N.card ≤ 4*(n*lossOf f X P) := by
  classical
  have h1 (x) (hx : x ∈ N) : M/4 ≤ n*binLossOf f X x (v x) := by
    have p := hN x hx
    have h2 := (p.lt hP).2.2.1
    have hw := sub_pos.mpr h2
    have e : sampleHeight X x (v x) = h x := by
      rw [sampleHeight, p.mass_right, mul_div_cancel_right₀ _ hw.ne']
    have h3 : (v x - x)*(h x/2)^2 ≤ binLossOf f X x (v x) := by
      rw [binLossOf, ← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on h2.le intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun z _ => ?_
      rw [e, sub_sq_comm]
      have := hfM z
      have := hh x hx
      exact pow_le_pow_left₀ (by linarith [p.pos]) (by linarith) 2
    have h4 := (p.width hP).2
    have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    refine le_trans ?_ h5
    have h6 : M/4*1 ≤ h x/4*(n*h x*(v x - x)) :=
      mul_le_mul (by linarith [hh x hx]) h4 zero_le_one (by linarith [p.pos])
    calc M/4 = M/4*1 := (mul_one _).symm
      _ ≤ _ := h6
      _ = _ := by ring
  have h2 : ∑ x ∈ N, binLossOf f X x (v x) ≤ lossOf f X P := by
    have hinj : (N : Set ℝ).InjOn fun x => (x, v x) := fun _ _ _ _ h => congrArg Prod.fst h
    rw [lossOf, ← Finset.sum_image (f := fun e : ℝ × ℝ => binLossOf f X e.1 e.2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun x hx => (hN x hx).right) fun e he _ => ?_
    exact intervalIntegral.integral_nonneg (hP.proper e he).2.1.le fun _ _ => sq_nonneg _
  have h3 := Finset.card_nsmul_le_sum N (fun x => n*binLossOf f X x (v x)) (M/4) h1
  rw [nsmul_eq_mul, ← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith

end Family

end OracleCount.SharpCount

module

public import TautString.Valley
public import Mathlib.Order.Monotone.Union

/-! # The error of the slope, for all samples at once

`slope_zones`: for a piecewise monotone density and small ε there are finitely many points, which
do not depend on the sample, such that the error of the slope at x is at most O + R_h + R, except
near finitely many points q. There the error is at most M + ΣE + R, with M³ = o(ε), and at most
(2ε + |Γ|)/|x-q|. This is section 3 of the note without the noise. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {f : ℝ → ℝ} {k n : ℕ} {τ : ℕ → ℝ} {c δ : ℝ} {X : Fin n → ℝ} {B : Bins} {u : ℝ × ℝ → ℝ}

/-! ### Alternating pieces -/

/-- A partition of [0,1] into k intervals on which f is monotone. -/
structure Pieces (f : ℝ → ℝ) (k : ℕ) (τ : ℕ → ℝ) : Prop where
  mono : Monotone τ
  zero : τ 0 = 0
  one : τ k = 1
  piece : ∀ i < k, MonotoneOn f (Icc (τ i) (τ (i+1))) ∨ AntitoneOn f (Icc (τ i) (τ (i+1)))

/-- f rises on the piece i. -/
def Rise (f : ℝ → ℝ) (τ : ℕ → ℝ) (i : ℕ) : Prop :=
  τ i < τ (i+1) ∧ MonotoneOn f (Icc (τ i) (τ (i+1))) ∧ f (τ i) < f (τ (i+1))

/-- f falls on the piece i. -/
def Fall (f : ℝ → ℝ) (τ : ℕ → ℝ) (i : ℕ) : Prop :=
  τ i < τ (i+1) ∧ AntitoneOn f (Icc (τ i) (τ (i+1))) ∧ f (τ (i+1)) < f (τ i)

/-- Remove the point i+1. -/
theorem Pieces.drop {i : ℕ} (h : Pieces f k τ) (hi : i+1 < k)
    (hm : MonotoneOn f (Icc (τ i) (τ (i+2))) ∨ AntitoneOn f (Icc (τ i) (τ (i+2)))) :
    Pieces f (k-1) fun j => if j ≤ i then τ j else τ (j+1) where
  mono := monotone_nat_of_le_succ fun j => by
    split_ifs with h1 h2 h2
    · exact h.mono (Nat.le_succ j)
    · exact h.mono (by omega)
    · omega
    · exact h.mono (by omega)
  zero := by simp [h.zero]
  one := by simp only [show ¬ k-1 ≤ i by omega, ite_false, show k-1+1 = k by omega, h.one]
  piece j hj := by
    rcases lt_trichotomy j i with h1 | rfl | h1
    · simp only [h1.le, show j+1 ≤ i from h1, ite_true]; exact h.piece j (by omega)
    · simp only [le_rfl, ite_true, show ¬ j+1 ≤ j by omega, ite_false]; exact hm
    · simp only [show ¬ j ≤ i by omega, show ¬ j+1 ≤ i by omega, ite_false]
      exact h.piece (j+1) (by omega)

/-- A piecewise monotone function is constant, or it alternately rises and falls. -/
theorem exists_pieces (hf : PiecewiseMonotone f) : (∀ x ∈ Icc (0:ℝ) 1, f x = f 0) ∨
    ∃ k τ, Pieces f k τ ∧ (∀ i < k, Rise f τ i ∨ Fall f τ i) ∧
      ∀ i, i+1 < k → (Fall f τ i ∧ Rise f τ (i+1)) ∨ (Rise f τ i ∧ Fall f τ (i+1)) := by
  classical
  have hex : ∃ k τ, Pieces f k τ := by
    obtain ⟨k, τ, h1, h2, h3, h4⟩ := hf; exact ⟨k, τ, h1, h2, h3, h4⟩
  obtain ⟨τ, h⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hle (i) : τ i ≤ τ (i+1) := h.mono (Nat.le_succ i)
  have hun (i) : Icc (τ i) (τ (i+1)) ∪ Icc (τ (i+1)) (τ (i+2)) = Icc (τ i) (τ (i+2)) :=
    Icc_union_Icc_eq_Icc (hle i) (hle (i+1))
  have hmin (i) (hi : i+1 < k) :
      ¬ (MonotoneOn f (Icc (τ i) (τ (i+2))) ∨ AntitoneOn f (Icc (τ i) (τ (i+2)))) := fun hm =>
    Nat.find_min hex (show k-1 < k by omega) ⟨_, h.drop hi hm⟩
  have hMM (i) (hi : i+1 < k) (h1 : MonotoneOn f (Icc (τ i) (τ (i+1))))
      (h2 : MonotoneOn f (Icc (τ (i+1)) (τ (i+2)))) : False :=
    hmin i hi (.inl (hun i ▸ MonotoneOn.union_right h1 h2 (isGreatest_Icc (hle i)) (isLeast_Icc (hle (i+1)))))
  have hAA (i) (hi : i+1 < k) (h1 : AntitoneOn f (Icc (τ i) (τ (i+1))))
      (h2 : AntitoneOn f (Icc (τ (i+1)) (τ (i+2)))) : False :=
    hmin i hi (.inr (hun i ▸ AntitoneOn.union_right h1 h2 (isGreatest_Icc (hle i)) (isLeast_Icc (hle (i+1)))))
  -- a piece with equal values at the ends
  have hconst (i) (hi : i < k) (he : f (τ i) = f (τ (i+1))) :
      ∀ x ∈ Icc (τ i) (τ (i+1)), f x = f (τ i) := fun x hx => by
    have h1 : τ i ∈ Icc (τ i) (τ (i+1)) := ⟨le_rfl, hle i⟩
    have h2 : τ (i+1) ∈ Icc (τ i) (τ (i+1)) := ⟨hle i, le_rfl⟩
    rcases h.piece i hi with h3 | h3
    · exact le_antisymm ((h3 hx h2 hx.2).trans he.ge) (h3 h1 hx hx.1)
    · exact le_antisymm (h3 h1 hx hx.1) (he.le.trans (h3 hx h2 hx.2))
  by_cases hflat : ∃ i < k, f (τ i) = f (τ (i+1))
  · obtain ⟨i, hi, he⟩ := hflat
    have h1 := hconst i hi he
    have h2 : MonotoneOn f (Icc (τ i) (τ (i+1))) := fun x hx y hy _ => by rw [h1 x hx, h1 y hy]
    have h3 : AntitoneOn f (Icc (τ i) (τ (i+1))) := fun x hx y hy _ => by rw [h1 x hx, h1 y hy]
    by_cases hi1 : i+1 < k
    · exact ((h.piece (i+1) hi1).elim (hMM i hi1 h2) (hAA i hi1 h3)).elim
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · left
      have h4 : k = 1 := by omega
      intro x hx
      have := h1 x (by rw [h.zero, zero_add, ← h4, h.one]; exact hx)
      rwa [h.zero] at this
    · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      exact ((h.piece j (by omega)).elim (fun h5 => hMM j hi h5 h2) fun h5 => hAA j hi h5 h3).elim
  · push Not at hflat
    have hdir (i) (hi : i < k) : Rise f τ i ∨ Fall f τ i := by
      have h1 : τ i ∈ Icc (τ i) (τ (i+1)) := ⟨le_rfl, hle i⟩
      have h2 : τ (i+1) ∈ Icc (τ i) (τ (i+1)) := ⟨hle i, le_rfl⟩
      have h3 : τ i < τ (i+1) := lt_of_le_of_ne (hle i) fun he => hflat i hi (by rw [← he])
      exact (h.piece i hi).imp (fun h4 => ⟨h3, h4, lt_of_le_of_ne (h4 h1 h2 h3.le) (hflat i hi)⟩)
        fun h4 => ⟨h3, h4, lt_of_le_of_ne (h4 h1 h2 h3.le) (hflat i hi).symm⟩
    refine .inr ⟨k, τ, h, hdir, fun i hi => ?_⟩
    rcases hdir i (by omega) with h1 | h1 <;> rcases hdir (i+1) hi with h2 | h2
    · exact (hMM i hi h1.2.1 h2.2.1).elim
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact (hAA i hi h1.2.1 h2.2.1).elim

/-! ### The upper error -/

/-- The bound for the upper error v - f at x, for zones at the points Z and errors at the
points D. -/
def ZoneBound (Z D : Finset ℝ) (M ε : ℝ) (E : ℝ → ℝ → ℝ) (O Q R : ℝ → ℝ)
    (x y : ℝ) : Prop :=
  y ≤ O x + Q x + R x ∨ ∃ q ∈ Z, y ≤ M + 2*(∑ d ∈ D, (O d + Q d + R d)) + R x ∧
    y * |x-q| ≤ 2*ε + E (min x q) (max x q)

theorem upper_zones (hs : Slow f) (hP : Pieces f k τ) (h1 : ∀ i < k, Rise f τ i ∨ Fall f τ i)
    (h2 : ∀ i, i+1 < k → (Fall f τ i ∧ Rise f τ (i+1)) ∨ (Rise f τ i ∧ Fall f τ (i+1)))
    (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ (D : Finset ℝ) (M : ℝ), D.card ≤ 2*(k+1) ∧
      ↑D ⊆ Icc (0:ℝ) 1 ∧ 0 ≤ M ∧ M^3 ≤ δ*ε ∧
      ∀ {L U S : ℝ → ℝ} {v a b x h : ℝ} {E : ℝ → ℝ → ℝ} {O Q R : ℝ → ℝ}, Comp L U S ε v a b →
        Noisy L U f E ε h O Q R → 0 < h → x ∈ Icc a b →
        ZoneBound ((Finset.range (k+1)).image τ) D M ε E O Q R x (v - f x) := by
  classical
  have hτ (i) (hi : i ≤ k) : τ i ∈ Icc (0:ℝ) 1 := ⟨hP.zero ▸ hP.mono (Nat.zero_le i), hP.one ▸ hP.mono hi⟩
  -- the valleys
  let W (i : ℕ) : Prop := (i = 0 ∨ Fall f τ (i-1)) ∧ (i = k ∨ Rise f τ i)
  have hv : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i ∈ Finset.range (k+1), W i → ∃ d d' M, Valley f ε d (τ i) d' ∧
      0 ≤ M ∧ M^3 ≤ δ*ε ∧ (∀ s ∈ Icc d d', f s ≤ f (τ i) + M ∧ f (τ i) ≤ f s) ∧
      (τ i ≠ 0 → ∀ x ∈ Icc (τ (i-1)) (τ i), (∫ s in x..τ i, (f x - f s)) < 3*ε → d ≤ x) ∧
      (τ i ≠ 1 → ∀ x ∈ Icc (τ i) (τ (i+1)), (∫ s in τ i..x, (f x - f s)) < 3*ε → x ≤ d') := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi := Finset.mem_range.mp hi
    by_cases hW : W i
    swap; · exact Eventually.of_forall fun ε h => absurd h hW
    refine (valley_zone hs (hτ i (by omega)) hδ ?_ ?_).mono fun ε h _ => h
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inl hP.zero
      · obtain ⟨a1, a2, a3⟩ := hW.1.resolve_left h0.ne'
        rw [Nat.sub_add_cancel h0] at a1 a2 a3
        exact .inr ⟨(hτ (i-1) (by omega)).1, a1, a2, a3⟩
    · rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h0
      · exact .inl hP.one
      · obtain ⟨a1, a2, a3⟩ := hW.2.resolve_left h0.ne
        exact .inr ⟨(hτ (i+1) h0).2, a1, a2, a3⟩
  filter_upwards [hv, self_mem_nhdsWithin] with ε hv hε
  have hε : 0 < ε := hε
  have hex (i : ℕ) : ∃ y : ℝ × ℝ × ℝ, y.1 ∈ Icc (0:ℝ) 1 ∧ y.2.1 ∈ Icc (0:ℝ) 1 ∧ 0 ≤ y.2.2 ∧
      y.2.2^3 ≤ δ*ε ∧ (i ≤ k → W i → Valley f ε y.1 (τ i) y.2.1 ∧
      (∀ s ∈ Icc y.1 y.2.1, f s ≤ f (τ i) + y.2.2 ∧ f (τ i) ≤ f s) ∧
      (τ i ≠ 0 → ∀ x ∈ Icc (τ (i-1)) (τ i), (∫ s in x..τ i, (f x - f s)) < 3*ε → y.1 ≤ x) ∧
      (τ i ≠ 1 → ∀ x ∈ Icc (τ i) (τ (i+1)), (∫ s in τ i..x, (f x - f s)) < 3*ε → x ≤ y.2.1)) := by
    by_cases hW : i ≤ k ∧ W i
    · obtain ⟨d, d', M, b1, b2, b3, b4⟩ := hv i (Finset.mem_range.mpr (by omega)) hW.2
      exact ⟨(d, d', M), ⟨b1.1, b1.2.trans (b1.3.trans b1.4)⟩, ⟨b1.1.trans (b1.2.trans b1.3), b1.4⟩,
        b2, b3, fun _ _ => ⟨b1, b4⟩⟩
    · exact ⟨(0, 0, 0), by simp, by simp, le_rfl, by simpa using (mul_pos hδ hε).le,
        fun h h' => absurd ⟨h, h'⟩ hW⟩
  choose y y1 y2 y3 y4 y5 using hex
  let r := Finset.range (k+1)
  have hr0 : r.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨j₀, -, hj₀⟩ := r.exists_max_image (fun i => (y i).2.2) hr0
  refine ⟨r.image (fun i => (y i).1) ∪ r.image fun i => (y i).2.1, (y j₀).2.2, ?_, ?_, y3 _, y4 _, ?_⟩
  · have := Finset.card_union_le (r.image fun i => (y i).1) (r.image fun i => (y i).2.1)
    have c1 := Finset.card_image_le (s := r) (f := fun i => (y i).1)
    have c2 := Finset.card_image_le (s := r) (f := fun i => (y i).2.1)
    simp only [r, Finset.card_range] at *; omega
  · intro z hz
    simp only [Finset.coe_union, Finset.coe_image, mem_union, mem_image] at hz
    rcases hz with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact y1 i
    · exact y2 i
  intro L U S v a b x h E O Q R hc hN hh hx
  set D := r.image (fun i => (y i).1) ∪ r.image fun i => (y i).2.1
  have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hc.nonneg.trans hx.1, hx.2.trans hc.le_one⟩
  have hD0 : ∀ d ∈ D, 0 ≤ O d + Q d + R d := fun d hd => by
    have hd01 : d ∈ Icc (0:ℝ) 1 := by
      simp only [D, Finset.mem_union, Finset.mem_image] at hd
      rcases hd with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      · exact y1 i
      · exact y2 i
    exact add_nonneg (add_nonneg (hN.O_nonneg hh.le hd01) (hN.Q_nonneg _)) (hN.R_nonneg _)
  -- the bound in a zone
  have zone (i : ℕ) (hi : i ≤ k) (hW : W i) (hxd : x ∈ Icc (y i).1 (y i).2.1) :
      v - f x ≤ (y j₀).2.2 + 2*(∑ d ∈ D, (O d + Q d + R d)) + R x := by
    obtain ⟨b1, b2, -⟩ := y5 i hi hW
    have him := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have b3 := upper_valley hc hN hε hh b1 hx hxd fun s hs => (b2 s hs).1
    have b4 := (b2 x hxd).2
    have b5 := hj₀ i him
    have b6 := Finset.single_le_sum hD0 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ him) :
      (y i).1 ∈ D)
    have b7 := Finset.single_le_sum hD0 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ him) :
      (y i).2.1 ∈ D)
    linarith
  have hZ (i) (hi : i ≤ k) : τ i ∈ (Finset.range (k+1)).image τ :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  -- the piece of x
  obtain ⟨i, hi, hxi⟩ : ∃ i < k, x ∈ Icc (τ i) (τ (i+1)) := by
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
      have := hP.one; rw [h, hP.zero] at this; exact zero_ne_one this
    have hex : ∃ i, x ≤ τ (i+1) := ⟨k-1, by rw [Nat.sub_add_cancel hk, hP.one]; exact hx01.2⟩
    have e1 := Nat.find_min' hex (show x ≤ τ (k-1+1) by rw [Nat.sub_add_cancel hk, hP.one]; exact hx01.2)
    refine ⟨Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with e2 | e2
    · rw [e2, hP.zero]; exact hx01.1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel e2] at this; exact (not_le.mp this).le
  have hex2 : ¬ (Rise f τ i ∧ Fall f τ i) := fun h => h.1.2.2.not_gt h.2.2.2
  rcases h1 i hi with hR | hF
  · refine (upper_mono hc hN hε hh hx hxi (hτ i hi.le).1 hR.2.1).imp id fun h3 =>
      ⟨τ i, hZ i hi.le, ?_, ?_⟩
    · have hW : W i := by
        refine ⟨?_, .inr hR⟩
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · exact .inl h0
        · have := h2 (i-1) (by omega)
          rw [Nat.sub_add_cancel h0] at this
          exact .inr (this.elim And.left fun h => absurd ⟨hR, h.2⟩ hex2)
      have b := y5 i hi.le hW
      exact zone i hi.le hW ⟨b.1.d_le.trans hxi.1, b.2.2.2 (hR.1.trans_le (hτ _ hi).2).ne x hxi h3.1⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hxi.1), min_eq_right hxi.1, max_eq_left hxi.1]; exact h3.2
  · refine (upper_anti hc hN hε hh hx hxi (hτ (i+1) hi).2 hF.2.1).imp id fun h3 =>
      ⟨τ (i+1), hZ (i+1) hi, ?_, ?_⟩
    · have hW : W (i+1) := by
        refine ⟨.inr hF, ?_⟩
        rcases (Nat.succ_le_of_lt hi).eq_or_lt with h0 | h0
        · exact .inl h0
        · exact .inr ((h2 i h0).elim And.right fun h => absurd ⟨h.1, hF⟩ hex2)
      have b := y5 (i+1) hi hW
      exact zone (i+1) hi hW ⟨b.2.2.1 ((hτ i hi.le).1.trans_lt hF.1).ne' x hxi h3.1,
        hxi.2.trans b.1.le_d⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hxi.2), min_eq_left hxi.2, max_eq_right hxi.2, neg_sub]
      exact h3.2

/-! ### Both signs, and the string -/

theorem Pieces.neg (h : Pieces f k τ) : Pieces (fun x => -f x) k τ :=
  ⟨h.mono, h.zero, h.one, fun i hi => (h.piece i hi).symm.imp (fun h => h.neg) fun h => h.neg⟩

theorem rise_neg {i : ℕ} : Rise (fun x => -f x) τ i ↔ Fall f τ i :=
  ⟨fun h => ⟨h.1, fun _ hx _ hy hxy => neg_le_neg_iff.mp (h.2.1 hx hy hxy), neg_lt_neg_iff.mp h.2.2⟩,
    fun h => ⟨h.1, h.2.1.neg, neg_lt_neg h.2.2⟩⟩

theorem fall_neg {i : ℕ} : Fall (fun x => -f x) τ i ↔ Rise f τ i :=
  ⟨fun h => ⟨h.1, fun _ hx _ hy hxy => neg_le_neg_iff.mp (h.2.1 hx hy hxy), neg_lt_neg_iff.mp h.2.2⟩,
    fun h => ⟨h.1, h.2.1.neg, neg_lt_neg h.2.2⟩⟩

/-- A constant f: the upper error is at most R. -/
theorem const_upper {L U S : ℝ → ℝ} {ε v a b x h : ℝ} {E : ℝ → ℝ → ℝ} {O Q R : ℝ → ℝ}
    (hc : Comp L U S ε v a b) (hN : Noisy L U f E ε h O Q R) (hε : 0 ≤ ε) (hx : x ∈ Icc a b)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = c) (hS : S 1 - S 0 = c) : v - c ≤ R x := by
  have h1 (s) (hs : s ∈ Icc a b) : f s ≤ c := (hf s ⟨hc.nonneg.trans hs.1, hs.2.trans hc.le_one⟩).le
  rcases hc.nonneg.eq_or_lt with ha | ha
  · rcases hc.le_one.eq_or_lt with hb | hb
    · have := hc.chord a b le_rfl hc.lt.le le_rfl
      rw [← ha, hb, hS] at this
      linarith [hN.R_nonneg x]
    · linarith [inner_bound hc hN hε hx h1 (.inr hb)]
  · linarith [inner_bound hc hN hε hx h1 (.inl ha)]

/-- **The error of the slope**, section 3 of the note. The points Z and D do not depend on the
sample. -/
theorem slope_zones (hf : H1Density f) (hp : PiecewiseMonotone f) :
    ∃ (Z : Finset ℝ) (N : ℕ), ↑Z ⊆ Icc (0:ℝ) 1 ∧ ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ (D : Finset ℝ) (M : ℝ), D.card ≤ N ∧ ↑D ⊆ Icc (0:ℝ) 1 ∧ 0 ≤ M ∧ M^3 ≤ δ*ε ∧
        ∀ {n : ℕ} {X : Fin n → ℝ} {B : Bins} {u : ℝ × ℝ → ℝ} {h : ℝ} {E : ℝ → ℝ → ℝ}
          {O Q R : ℝ → ℝ}, IsString X ε B u → (∀ i, X i ∈ Ioo (0:ℝ) 1) → 0 < n →
          Noisy (upCdf X) (loCdf X) f E ε h O Q R → 0 < h → ∀ e ∈ B, ∀ x ∈ Icc e.1 e.2,
          ZoneBound Z D M ε E O Q R x |u e - f x| := by
  classical
  rcases exists_pieces hp with hconst | ⟨k, τ, hP, h1, h2⟩
  · refine ⟨∅, 0, by simp, fun δ hδ => ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    refine ⟨∅, 0, by simp, by simp, le_rfl, by simpa using (mul_pos hδ hε).le, ?_⟩
    intro n X B u h E O Q R hs hX hn hN hh e he x hx
    have hc1 : f 0 = 1 := by
      have := hf.mass
      rw [intervalIntegral.integral_congr (g := fun _ => f 0) fun y hy => hconst y (by
        rwa [uIcc_of_le zero_le_one] at hy)] at this
      simpa using this
    rw [hc1] at hconst
    obtain ⟨⟨a, b, hc, hca, hcb⟩, a', b', hc', hca', hcb'⟩ := hs.comps hX hn hε he
    have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hc.nonneg.trans (hca.trans hx.1), (hx.2.trans hcb).trans hc.le_one⟩
    have h3 := const_upper (x := x) hc hN hε.le ⟨hca.trans hx.1, hx.2.trans hcb⟩ hconst
      (by rw [hs.last, path_zero, sub_zero])
    have h4 := const_upper (x := x) (c := -1) hc' hN.neg hε.le ⟨hca'.trans hx.1, hx.2.trans hcb'⟩
      (fun y hy => by rw [hconst y hy]) (by rw [hs.last, path_zero]; ring)
    left
    rw [hconst x hx01, abs_le]
    have := hN.O_nonneg hh.le hx01
    have := hN.Q_nonneg x
    constructor <;> linarith
  refine ⟨(Finset.range (k+1)).image τ, 4*(k+1), ?_, fun δ hδ => ?_⟩
  · intro z hz
    simp only [Finset.coe_image, mem_image, Finset.coe_range, mem_Iio] at hz
    obtain ⟨i, hi, rfl⟩ := hz
    exact ⟨hP.zero ▸ hP.mono (Nat.zero_le i), hP.one ▸ hP.mono (Nat.lt_succ_iff.mp hi)⟩
  have hsl := h1_slow hf
  filter_upwards [upper_zones hsl hP h1 h2 hδ, upper_zones hsl.neg hP.neg
    (fun i hi => (h1 i hi).symm.imp rise_neg.mpr fall_neg.mpr)
    (fun i hi => (h2 i hi).symm.imp (fun h => ⟨fall_neg.mpr h.1, rise_neg.mpr h.2⟩)
      fun h => ⟨rise_neg.mpr h.1, fall_neg.mpr h.2⟩) hδ, self_mem_nhdsWithin]
    with ε ⟨D, M, a1, a2, a3, a4, a5⟩ ⟨D', M', b1, b2, b3, b4, b5⟩ hε
  have hε : 0 < ε := hε
  refine ⟨D ∪ D', max M M', (Finset.card_union_le _ _).trans (by omega), ?_, le_max_of_le_left a3, ?_, ?_⟩
  · rw [Finset.coe_union]; exact union_subset a2 b2
  · rcases max_choice M M' with h | h <;> rw [h] <;> assumption
  intro n X B u h E O Q R hs hX hn hN hh e he x hx
  obtain ⟨⟨a, b, hc, hca, hcb⟩, a', b', hc', hca', hcb'⟩ := hs.comps hX hn hε he
  have hnn (d) (hd : d ∈ D ∪ D') : 0 ≤ O d + Q d + R d := by
    have hd01 : d ∈ Icc (0:ℝ) 1 := (Finset.mem_union.mp hd).elim (fun h => a2 h) fun h => b2 h
    exact add_nonneg (add_nonneg (hN.O_nonneg hh.le hd01) (hN.Q_nonneg _)) (hN.R_nonneg _)
  have s1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₁ := D) (s₂ := D'))
    fun d hd _ => hnn d hd
  have s2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁ := D) (s₂ := D'))
    fun d hd _ => hnn d hd
  have m1 := le_max_left M M'
  have m2 := le_max_right M M'
  rcases le_total (f x) (u e) with h3 | h3
  · rw [abs_of_nonneg (sub_nonneg.mpr h3)]
    refine (a5 hc hN hh ⟨hca.trans hx.1, hx.2.trans hcb⟩).imp id fun ⟨q, hq, h4, h5⟩ =>
      ⟨q, hq, by linarith, h5⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h3)]
    have e1 : -(u e - f x) = -u e - -f x := by ring
    rw [e1]
    refine (b5 hc' hN.neg hh ⟨hca'.trans hx.1, hx.2.trans hcb'⟩).imp id fun ⟨q, hq, h4, h5⟩ =>
      ⟨q, hq, by linarith, h5⟩

end OracleCount.TautString

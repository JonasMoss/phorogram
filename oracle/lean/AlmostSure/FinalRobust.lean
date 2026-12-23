module

public import AlmostSure.FinalWindows
import Mathlib.Tactic

/-! # Few bad up-crossings on an interval, along almost every sequence

The almost sure form of `interval_events`: on an interval where f is positive few up-crossings are
not robust, few lie in a small set, and few have their times in a small number of windows. The
windows may be chosen after the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {l r : ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- The bounds that hold with probability 1/2. -/
theorem interval_half (h : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hf : ∀ x ∈ Icc l r, 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ β δ₀ ς C e : ℝ, 0 < β ∧ 0 < δ₀ ∧ 0 < ς ∧ 0 < C ∧ 0 < e ∧ ∀ D : ℕ → Finset (ℝ × ℝ),
      (∀ᶠ n in atTop, volume.real (⋃ p ∈ D n, Icc p.1 p.2) ≤ δ₀) →
      Mostly f (1/2) fun n X => ∀ B, Excess f X B e → ups X B univ ≤ C*(n:ℝ)^(2/3:ℝ) ∧
        ∀ β' ≤ β, ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
        (badUps f X B β' ((n:ℝ)^(1/3:ℝ)) (D n) S (l,r) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨M₀, hM₀, hbud⟩ := budget_tight h (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨e₁, he₁, hups⟩ := ups_limit h one_pos (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨β, δ₀, ς, h1, h2, h3, h4⟩ := interval_events h hl hlr hr hf
    (show 1 ≤ M₀+1 by linarith) hε (show (0:ℝ) < 1/8 by norm_num)
  set L := countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)
  refine ⟨β, δ₀, ς, |L|+1, min 1 e₁, h1, h2, h3, by positivity, by positivity, fun D hD => ?_⟩
  have m1 : Mostly f (1/8) fun n X => Budget f M₀ n X := Mostly.of_bad hbud
  refine (m1.and (hups.and (h4 D hD))).transfer (by norm_num) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h5, h6, h7⟩ B hB
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  constructor
  · have h8 := (abs_le.mp (h6 B (hB.mono (min_le_right _ _)))).2
    rw [← div_le_iff₀ hR]
    linarith [le_abs_self L]
  · refine h7 B hB.1 ((mul_le_mul_of_nonneg_left (loss_interval h X hB.1 hl hlr.le hr)
      (Nat.cast_nonneg n)).trans ?_)
    have h8 := (hB.mono (min_le_left _ _)).2
    have h9 : n*oracleLoss f X ≤ M₀*(n:ℝ)^(1/3:ℝ) := h5.1
    linarith

theorem win_ext (hl : 0 ≤ l) (hr : r ≤ 1) (T : ℝ) (S : Finset ℕ) : win (ext f) T (l,r) S =
    {x ∈ Icc l r | ∃ s ∈ S.image (Nat.cast : ℕ → ℝ), T*prim f x ∈ Icc s (s+1)} := by
  ext x
  constructor
  · rintro ⟨h1, j, h2, h3⟩
    refine ⟨h1, j, Finset.mem_image_of_mem _ h2, ?_⟩
    rwa [← prim_ext ⟨hl.trans h1.1, h1.2.trans hr⟩]
  · rintro ⟨h1, s, h2, h3⟩
    obtain ⟨j, h4, rfl⟩ := Finset.mem_image.mp h2
    refine ⟨h1, j, h4, ?_⟩
    rwa [prim_ext ⟨hl.trans h1.1, h1.2.trans hr⟩]

/-- Two grid windows cover a window of length one. -/
theorem exists_grid (h : H1Density f) (hl : 0 ≤ l) (hr : r ≤ 1) {T : ℝ} (hT : 0 < T)
    (S : Finset ℝ) : ∃ S' ⊆ Finset.range (⌊T⌋₊+1), S'.card ≤ 2*S.card ∧
      {x ∈ Icc l r | ∃ s ∈ S, T*prim f x ∈ Icc s (s+1)} ⊆ win (ext f) T (l,r) S' := by
  classical
  refine ⟨(S.image (fun s => ⌊s⌋₊) ∪ S.image fun s => ⌊s⌋₊+1).filter (· < ⌊T⌋₊+1),
    fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, ?_, ?_⟩
  · refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 : (S.image fun s => ⌊s⌋₊).card ≤ S.card := Finset.card_image_le
    have h2 : (S.image fun s => ⌊s⌋₊+1).card ≤ S.card := Finset.card_image_le
    omega
  · rintro x ⟨h1, s, h2, h3⟩
    have hx : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans h1.1, h1.2.trans hr⟩
    have h4 : 0 ≤ prim (ext f) x := prim_zero.symm.trans_le (h.dens.mono hx.1)
    have h5 : prim (ext f) x ≤ 1 := (h.dens.mono hx.2).trans_eq h.dens.prim_one
    rw [← prim_ext hx] at h3
    have h6 : 0 ≤ T*prim (ext f) x := by positivity
    refine ⟨h1, ⌊T*prim (ext f) x⌋₊, Finset.mem_filter.mpr ⟨?_, ?_⟩, Nat.floor_le h6,
      (Nat.lt_floor_add_one _).le⟩
    · have h7 : ⌊s⌋₊ ≤ ⌊T*prim (ext f) x⌋₊ := Nat.floor_mono h3.1
      have h8 : ⌊T*prim (ext f) x⌋₊ ≤ ⌊s⌋₊+1 := by
        refine Nat.lt_succ_iff.mp ((Nat.floor_lt h6).mpr (h3.2.trans_lt ?_))
        push_cast
        linarith [Nat.lt_floor_add_one s]
      simp only [Finset.mem_union, Finset.mem_image]
      rcases (by omega : ⌊T*prim (ext f) x⌋₊ = ⌊s⌋₊ ∨ ⌊T*prim (ext f) x⌋₊ = ⌊s⌋₊+1) with h9 | h9
      · exact .inl ⟨s, h2, h9.symm⟩
      · exact .inr ⟨s, h2, h9.symm⟩
    · exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_of_le_one_right hT.le h5))

/-- **Few windows**, along almost every sequence and for windows chosen after the sample. -/
theorem windows_ae (h : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hf : ∀ x ∈ Icc l r, 0 < f x) {ε ς C e : ℝ} (hε : 0 < ε) (hς : 0 < ς) (hC : 0 < C) (he : 0 < e)
    (hyp : Mostly f (1/2) fun n X => ∀ B, Excess f X B e → ups X B univ ≤ C*(n:ℝ)^(2/3:ℝ) ∧
      ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
        (ups X B {x ∈ Icc l r | ∃ s ∈ S, (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)} : ℝ) ≤
          ε*(n:ℝ)^(2/3:ℝ)) :
    ∃ e' : ℝ, 0 < e' ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n : ℕ in atTop, ∀ B, Excess f (first n ω) B e' →
      ∀ S : Finset ℝ, (S.card:ℝ) ≤ ε*ς/(4*C)*(n:ℝ)^(1/3:ℝ) →
        (ups (first n ω) B {x ∈ Icc l r | ∃ s ∈ S, (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)} : ℝ) ≤
          4*ε*(n:ℝ)^(2/3:ℝ) := by
  classical
  obtain ⟨lo, hlo, hlo'⟩ := exists_lower h hl hlr.le hr hf
  have hlo1 : ∀ x ∈ Icc l r, lo ≤ ext f x := fun x hx => by
    rw [ext_eq ⟨hl.trans hx.1, hx.2.trans hr⟩]; exact hlo' x hx
  have hF := h.dens.cont
  have hreg (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X :=
    (sample_regular h n).mono fun _ hX => ⟨hX.1.mem, reg_injective hX.1⟩
  obtain ⟨e', h1, h2⟩ := upgrade h (A := fun n _ => winCount (ext f) ((n:ℝ)^(1/3:ℝ)) (l,r)
      (C/ς*(n:ℝ)^(1/3:ℝ)) (⌊(n:ℝ)^(1/3:ℝ)⌋₊+1))
    (fun n J _ => isCount_win hF _ _ (by positivity) _) (s := ε) he
    ((mostly_ae hyp hreg).transfer le_rfl (Eventually.of_forall fun n X ⟨h3, h4, h5⟩ B hB hF => by
      obtain ⟨h6, h7⟩ := h3 B hB
      refine total_win_le (k := ς*(n:ℝ)^(1/3:ℝ)) hB.1 h4 h5 hF (by positivity) (by positivity) h6
        (le_of_eq ?_) fun S hS => ?_
      · have e1 : (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3:ℝ) := by
          rw [← sq]; exact cube_sq n
        rw [e1]; field_simp
      · rw [win_ext hl hr]
        exact h7 _ ((Nat.cast_le.mpr Finset.card_image_le).trans hS))) hε
  refine ⟨e', h1, ?_⟩
  filter_upwards [h2, ae_regular h] with ω h2 h3
  filter_upwards [h2, eventually_gt_atTop 0, blocks_small hε,
    (blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).eventually_lt_const hlo]
    with n h2 hn hb hb' B hB S hS
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_lt_iff₀ hT] at hb'
  obtain ⟨h4, h5⟩ := h3 n
  obtain ⟨P, c1, c2, c3, -⟩ := exists_noContact hB.1 fun i => (h4 i).1.le
  have hF' := noContact_full c1 (fun i => (h4 i).1.le) c3
  have h6 := h2 P ⟨c1, by rw [histLoss_congr c2]; exact hB.2⟩ hF'
  obtain ⟨S', s1, s2, s3⟩ := exists_grid h hl hr hT S
  have h7 := ups_win_le (q := (l,r)) (c := C/ς*(n:ℝ)^(1/3:ℝ)) hF hlo1 hT hn hb' c1 h4 h5 hF'
    (by positivity) s1
  have h8 : (ups (first n ω) B {x ∈ Icc l r | ∃ s ∈ S, (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)} : ℝ) ≤
      ups (first n ω) P (win (ext f) ((n:ℝ)^(1/3:ℝ)) (l,r) S') := by
    rw [ups_eq_of_histogram h4 c2]
    exact_mod_cast kindUps_mono s3 le_rfl le_rfl
  have h9 : 2*(C/ς*(n:ℝ)^(1/3:ℝ))*S'.card ≤ ε*(n:ℝ)^(2/3:ℝ) := by
    have s4 : (S'.card:ℝ) ≤ 2*(ε*ς/(4*C)*(n:ℝ)^(1/3:ℝ)) := by
      have : (S'.card:ℝ) ≤ 2*S.card := by exact_mod_cast s2
      linarith
    refine (mul_le_mul_of_nonneg_left s4 (by positivity)).trans_eq ?_
    have e1 : (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3:ℝ) := by
      rw [← sq]; exact cube_sq n
    rw [e1]; field_simp; ring
  linarith

/-- **The three sources of bad up-crossings on one interval**, along almost every sequence. -/
theorem interval_ae (h : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hf : ∀ x ∈ Icc l r, 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ β δ₀ ς : ℝ, 0 < β ∧ 0 < δ₀ ∧ 0 < ς ∧ ∀ D : ℕ → Finset (ℝ × ℝ),
      (∀ᶠ n in atTop, volume.real (⋃ p ∈ D n, Icc p.1 p.2) ≤ δ₀) →
      ∃ e : ℝ, 0 < e ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n : ℕ in atTop, ∀ B, Excess f (first n ω) B e →
        ∀ β' ≤ β, ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
        (badUps f (first n ω) B β' ((n:ℝ)^(1/3:ℝ)) (D n) S (l,r) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  set ε₁ := ε/16 with hε₁
  have h0 : 0 < ε₁ := by positivity
  obtain ⟨β₀, δ₀, ς, C, e, h1, h2, h3, h4, h5, h6⟩ := interval_half h hl hlr hr hf h0
  let β := min (β₀/2) (1/2)
  have hβ : 0 < β := by positivity
  have hβ0 : 2*β ≤ β₀ := by linarith [min_le_left (β₀/2) (1/2)]
  have hβ1 : β ≤ 1/2 := min_le_right _ _
  refine ⟨β, δ₀, ε₁*ς/(4*C), hβ, h2, by positivity, fun D hD => ?_⟩
  have h7 := h6 D hD
  have hT (n : ℕ) : 0 ≤ ς*(n:ℝ)^(1/3:ℝ) := by positivity
  -- up-crossings with a gap near 0, with a gap near -1, in the small set, and in the windows
  obtain ⟨e₁, p1, q1⟩ := kind_ae h (Z := fun _ => Icc l r) (α := -(2*β)) (β := 0) (σ := 1)
    (s := ε₁) (fun _ => measurableSet_Icc) (by linarith) le_rfl (by norm_num) h5
    (h7.transfer le_rfl (Eventually.of_forall fun n X hX B hB => by
      have h8 := (hX B hB).2 (2*β) hβ0 ∅ (by simpa using hT n)
      have h9 : kindUps X B (Icc l r) (-(2*β)) 0 ≤ weakUps (2*β) X B (Icc l r) :=
        Set.ncard_le_ncard (fun i hi => ⟨hi.1, ⟨by linarith [hi.2.1], hi.2.2⟩, .inl hi.2.1.le⟩)
          (Set.toFinite _)
      have h9' : (kindUps X B (Icc l r) (-(2*β)) 0 : ℝ) ≤ weakUps (2*β) X B (Icc l r) := by
        exact_mod_cast h9
      simp only [badUps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h8
      rw [one_mul]
      refine le_trans ?_ h8
      have := Nat.cast_nonneg (α := ℝ) (weakUps (2*β) X B (Icc l r))
      linarith [Nat.cast_nonneg (α := ℝ) (ups X B ((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc l r)),
        Nat.cast_nonneg (α := ℝ) (ups X B
          {x ∈ Icc l r | ∃ s ∈ (∅ : Finset ℝ), (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)})])) h0
  obtain ⟨e₂, p2, q2⟩ := kind_ae h (Z := fun _ => Icc l r) (α := -1) (β := β-1) (σ := 1)
    (s := ε₁) (fun _ => measurableSet_Icc) le_rfl (by linarith) (by norm_num) h5
    (h7.transfer le_rfl (Eventually.of_forall fun n X hX B hB => by
      have h8 := (hX B hB).2 (2*β) hβ0 ∅ (by simpa using hT n)
      have h9 : kindUps X B (Icc l r) (-1) (β-1) ≤ weakUps (2*β) X B (Icc l r) :=
        Set.ncard_le_ncard (fun i hi => ⟨hi.1, ⟨hi.2.1, by linarith [hi.2.2]⟩,
          .inr (by linarith [hi.2.2])⟩) (Set.toFinite _)
      have h9' : (kindUps X B (Icc l r) (-1) (β-1) : ℝ) ≤ weakUps (2*β) X B (Icc l r) := by
        exact_mod_cast h9
      simp only [badUps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h8
      rw [one_mul]
      refine le_trans ?_ h8
      have := Nat.cast_nonneg (α := ℝ) (weakUps (2*β) X B (Icc l r))
      linarith [Nat.cast_nonneg (α := ℝ) (ups X B ((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc l r)),
        Nat.cast_nonneg (α := ℝ) (ups X B
          {x ∈ Icc l r | ∃ s ∈ (∅ : Finset ℝ), (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)})])) h0
  obtain ⟨e₃, p3, q3⟩ := kind_ae h (Z := fun n => (⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc l r) (α := -1)
    (β := 0) (σ := 1) (s := ε₁) (fun n => (Finset.measurableSet_biUnion _ fun _ _ =>
      measurableSet_Icc).inter measurableSet_Icc) le_rfl le_rfl (by norm_num) h5
    (h7.transfer le_rfl (Eventually.of_forall fun n X hX B hB => by
      have h8 := (hX B hB).2 (2*β) hβ0 ∅ (by simpa using hT n)
      simp only [badUps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h8
      rw [one_mul, kindUps_ups]
      refine le_trans ?_ h8
      linarith [Nat.cast_nonneg (α := ℝ) (weakUps (2*β) X B (Icc l r)),
        Nat.cast_nonneg (α := ℝ) (ups X B
          {x ∈ Icc l r | ∃ s ∈ (∅ : Finset ℝ), (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)})])) h0
  obtain ⟨e₄, p4, q4⟩ := windows_ae h hl hlr hr hf h0 h3 h4 h5
    (h7.transfer le_rfl (Eventually.of_forall fun n X hX B hB => ⟨(hX B hB).1, fun S hS => by
      have h8 := (hX B hB).2 (2*β) hβ0 S hS
      simp only [badUps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h8
      refine le_trans ?_ h8
      linarith [Nat.cast_nonneg (α := ℝ) (weakUps (2*β) X B (Icc l r)),
        Nat.cast_nonneg (α := ℝ) (ups X B ((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc l r))]⟩))
  refine ⟨min (min e₁ e₂) (min e₃ e₄), by positivity, ?_⟩
  filter_upwards [q1, q2, q3, q4] with ω q1 q2 q3 q4
  filter_upwards [q1, q2, q3, q4] with n q1 q2 q3 q4 B hB β' hβ' S hS
  have a1 := q1 B (hB.mono ((min_le_left _ _).trans (min_le_left _ _)))
  have a2 := q2 B (hB.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have a3 := q3 B (hB.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have a4 := q4 B (hB.mono ((min_le_right _ _).trans (min_le_right _ _))) S hS
  have a5 : weakUps β' (first n ω) B (Icc l r) ≤ kindUps (first n ω) B (Icc l r) (-(2*β)) 0 +
      kindUps (first n ω) B (Icc l r) (-1) (β-1) := by
    refine (Set.ncard_le_ncard (fun i hi => ?_) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    obtain ⟨h8, h9, h10 | h10⟩ := hi
    · exact .inl ⟨h8, by linarith, h9.2⟩
    · exact .inr ⟨h8, h9.1, by linarith⟩
  have a6 : (weakUps β' (first n ω) B (Icc l r) : ℝ) ≤
      kindUps (first n ω) B (Icc l r) (-(2*β)) 0 + kindUps (first n ω) B (Icc l r) (-1) (β-1) := by
    exact_mod_cast a5
  rw [one_mul] at a1 a2 a3
  rw [kindUps_ups] at a3
  simp only [badUps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hR : 0 ≤ (n:ℝ)^(2/3:ℝ) := by positivity
  have e1 : ε*(n:ℝ)^(2/3:ℝ) = 16*(ε₁*(n:ℝ)^(2/3:ℝ)) := by rw [hε₁]; ring
  have := mul_nonneg h0.le hR
  linarith

end OracleCount.AlmostSure

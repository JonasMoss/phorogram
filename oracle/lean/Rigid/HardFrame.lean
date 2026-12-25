module

public import Rigid.HardList
public import Rigid.HardCore
import Mathlib.Tactic

/-!
# The places of the cuts

The anchors are 0, 1, the critical points in (0,1), and a dense finite set of other points. All have
a distance of at least D from each other. Near each anchor that is not critical there is one knot,
and around each critical point there are two. `list_of_knots`: only the intervals around the
critical points are hard.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount OracleCount.CLT
  OracleCount.GeneralPilot OracleCount.AlmostSure
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace Rigid

variable {g : ℝ → ℝ} {n : ℕ} {δ D ℓ : ℝ} {w : Batch} {Z W : Finset ℝ}

/-- The anchors W ∪ Z. -/
structure Frame (Z W : Finset ℝ) (δ D : ℝ) : Prop where
  pos : 0 < D
  small : D ≤ δ
  zero : 0 ∈ W
  one : 1 ∈ W
  unit : ∀ c ∈ W ∪ Z, c ∈ Icc (0:ℝ) 1
  other : ∀ z ∈ Z, z ∉ W
  sep : ∀ c ∈ W ∪ Z, ∀ c' ∈ W ∪ Z, c ≠ c' → D ≤ |c - c'|
  dense : ∀ a b, 0 ≤ a → b ≤ 1 → a + δ < b → ∃ c ∈ W, a + δ/4 < c ∧ c < b - δ/4

theorem exists_frame (hZ : ∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) : ∃ W D, Frame Z W δ D := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (4/δ)
  have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
  have hN1 : 1/(N:ℝ) ≤ δ/4 := by
    rw [div_lt_iff₀ hδ] at hN
    rw [div_le_iff₀ hN0]; linarith
  have hy (i : ℕ) : ∃ y : ℝ, y ∈ Ioo ((i:ℝ)/N) ((i+1:ℝ)/N) ∧ y ∉ Z :=
    (Ioo_infinite (by gcongr; linarith)).exists_notMem_finset Z
  choose y hy hyZ using hy
  have hy1 (i : ℕ) (hi : i < N) : y i ∈ Icc (0:ℝ) 1 := by
    refine ⟨le_trans (by positivity) (hy i).1.le, (hy i).2.le.trans ?_⟩
    rw [div_le_one hN0]; exact_mod_cast hi
  let W : Finset ℝ := insert 0 (insert 1 ((Finset.range N).image y))
  obtain ⟨D, hD, hsep⟩ := exists_sep (W ∪ Z)
  refine ⟨W, min D δ, lt_min hD hδ, min_le_right _ _, by simp [W], by simp [W], fun c hc => ?_,
    fun z hz hzW => ?_, fun c hc c' hc' h => (min_le_left _ _).trans (hsep c hc c' hc' h),
    fun a b ha hb hab => ?_⟩
  · rcases Finset.mem_union.mp hc with hc | hc
    · simp only [W, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hc
      rcases hc with rfl | rfl | ⟨i, hi, rfl⟩
      · simp
      · simp
      · exact hy1 i hi
    · exact Ioo_subset_Icc_self (hZ c hc)
  · simp only [W, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hzW
    rcases hzW with rfl | rfl | ⟨i, -, rfl⟩
    · exact lt_irrefl _ (hZ _ hz).1
    · exact lt_irrefl _ (hZ _ hz).2
    · exact hyZ i hz
  · set i := ⌊(a+δ/4)*N⌋₊ + 1
    have h1 : (a+δ/4)*N < i := by
      simp only [i]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : (i:ℝ) ≤ (a+δ/4)*N + 1 := by
      simp only [i]; push_cast
      linarith [Nat.floor_le (show 0 ≤ (a+δ/4)*N by positivity)]
    have h3 : a + δ/4 < (i:ℝ)/N := by rwa [lt_div_iff₀ hN0]
    have h4 : ((i:ℝ)+1)/N < b - δ/4 := by
      have h5 : ((i:ℝ)+1)/N ≤ a + δ/4 + 2*(1/N) := by
        rw [div_le_iff₀ hN0]
        have : (a + δ/4 + 2*(1/N))*N = (a+δ/4)*N + 2 := by field_simp
        linarith
      linarith
    have h6 : i < N := by
      have : ((i:ℝ)+1)/N < 1 := by linarith
      rw [div_lt_one hN0] at this
      exact_mod_cast (by linarith : (i:ℝ) < N)
    exact ⟨y i, by simp only [W, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
                   exact .inr (.inr ⟨i, h6, rfl⟩), h3.trans (hy i).1, (hy i).2.trans h4⟩

/-- **The list of cuts.** -/
theorem list_of_knots (h : Frame Z W δ D)
    (hmono : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ z ∈ Z, z ∉ Ioo a b) →
      StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b))
    {s : ℝ → ℝ} (hs0 : s 0 = 0) (hs1 : s 1 = 1) (hs : ∀ c ∈ W, |s c - c| ≤ D/4)
    (hs' : ∀ c ∈ W, s c ∈ Icc (0:ℝ) 1)
    (hsk : ∀ c ∈ W, c ≠ 0 → c ≠ 1 → AllHave g n 0 1 w (s c)) {ρ : ℝ → ℝ}
    (hρ0 : ∀ z ∈ Z, 0 < ρ z) (hρ : ∀ z ∈ Z, ρ z ≤ D/4) (hℓ : ∀ z ∈ Z, ℓ ≤ 3/4*ρ z) (hℓD : ℓ ≤ D/2)
    (hc : ∀ z ∈ Z, CoreKnots g n z (ρ z) w) (hfill : Filled g n ℓ w) :
    ∃ K, CutList g n w K ∧ hardCount g n δ w K ≤ ∑ z ∈ Z, winHi g n (z - ρ z) (z + ρ z) w := by
  classical
  choose! u v hu hv hu' hv' huv using hc
  have hD := h.pos
  let F : Finset ℝ := W.image s ∪ (Z.image u ∪ Z.image v)
  have mem (a : ℝ) : a ∈ F ↔ (∃ c ∈ W, s c = a) ∨ (∃ z ∈ Z, u z = a) ∨ ∃ z ∈ Z, v z = a := by
    simp only [F, Finset.mem_union, Finset.mem_image]
  -- each knot has an anchor
  have anchor (a : ℝ) (ha : a ∈ F) : ∃ c ∈ W ∪ Z, |a - c| ≤ D/4 ∧
      ((c ∈ W ∧ a = s c) ∨ (c ∈ Z ∧ (a = u c ∨ a = v c))) := by
    rcases (mem a).mp ha with ⟨c, hc, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨c, Finset.mem_union_left _ hc, hs c hc, .inl ⟨hc, rfl⟩⟩
    · refine ⟨z, Finset.mem_union_right _ hz, abs_le.mpr ⟨?_, ?_⟩, .inr ⟨hz, .inl rfl⟩⟩ <;>
        linarith [(hu z hz).1, (hu z hz).2, hρ z hz, hρ0 z hz]
    · refine ⟨z, Finset.mem_union_right _ hz, abs_le.mpr ⟨?_, ?_⟩, .inr ⟨hz, .inr rfl⟩⟩ <;>
        linarith [(hv z hz).1, (hv z hz).2, hρ z hz, hρ0 z hz]
  have crit_in (z : ℝ) (hz : z ∈ Z) : D ≤ z ∧ D ≤ 1 - z := by
    have h1 := h.sep z (Finset.mem_union_right _ hz) 0 (Finset.mem_union_left _ h.zero)
      fun e => h.other z hz (e ▸ h.zero)
    have h2 := h.sep z (Finset.mem_union_right _ hz) 1 (Finset.mem_union_left _ h.one)
      fun e => h.other z hz (e ▸ h.one)
    have h3 := h.unit z (Finset.mem_union_right _ hz)
    rw [sub_zero, abs_of_nonneg h3.1] at h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith [h3.2])] at h2
    exact ⟨h1, h2⟩
  have unit (a : ℝ) (ha : a ∈ F) : a ∈ Icc (0:ℝ) 1 := by
    rcases (mem a).mp ha with ⟨c, hc, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact hs' c hc
    · constructor <;> linarith [(hu z hz).1, (hu z hz).2, hρ z hz, hρ0 z hz, crit_in z hz]
    · constructor <;> linarith [(hv z hz).1, (hv z hz).2, hρ z hz, hρ0 z hz, crit_in z hz]
  -- the distance of two knots
  have dist (a : ℝ) (ha : a ∈ F) (b : ℝ) (hb : b ∈ F) (hab : a < b) : ℓ ≤ b - a := by
    obtain ⟨c, hc, h1, h2⟩ := anchor a ha
    obtain ⟨c', hc', h3, h4⟩ := anchor b hb
    by_cases e : c = c'
    · subst e
      rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases h4 with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · exact absurd (h6.trans h8.symm) hab.ne
      · exact absurd h5 (h.other c h7)
      · exact absurd h7 (h.other c h5)
      · have k1 := hu c h5
        have k2 := hv c h5
        have k3 := hρ0 c h5
        have k4 := hℓ c h5
        rcases h6 with rfl | rfl <;> rcases h8 with rfl | rfl
        · exact absurd hab (lt_irrefl _)
        · linarith [k1.2, k2.1]
        · linarith [k1.2, k2.1]
        · exact absurd hab (lt_irrefl _)
    · have h5 := h.sep c hc c' hc' e
      have h6 := abs_sub_le c a c'
      have h7 := abs_sub_le a b c'
      rw [abs_sub_comm c a] at h6
      rw [abs_sub_comm a b, abs_of_pos (sub_pos.mpr hab)] at h7
      linarith
  refine exists_list (F := F) (Z := Z) (B := fun z => winHi g n (z - ρ z) (z + ρ z) w)
    (fun z => Nat.cast_nonneg _) ((mem 0).mpr (.inl ⟨0, h.zero, hs0⟩))
    ((mem 1).mpr (.inl ⟨1, h.one, hs1⟩)) unit (fun x hx h0 h1 => ?_)
    fun a ha b hb hab hno => ?_
  · rcases (mem x).mp hx with ⟨c, hc, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact hsk c hc (by rintro rfl; rw [hs0] at h0; exact lt_irrefl _ h0)
        (by rintro rfl; rw [hs1] at h1; exact lt_irrefl _ h1)
    · exact hu' z hz
    · exact hv' z hz
  by_cases hex : ∃ z ∈ Z, z ∈ Ioo a b
  · -- the interval around z
    obtain ⟨z, hz, hzI⟩ := hex
    refine .inr ⟨z, hz, hzI, ?_⟩
    have k1 := hu z hz
    have k2 := hv z hz
    have k3 := hρ0 z hz
    have k4 := hρ z hz
    have l1 : u z ≤ a := by
      by_contra! h1
      exact hno (u z) ((mem _).mpr (.inr (.inl ⟨z, hz, rfl⟩))) ⟨h1, by linarith [k1.2, hzI.2]⟩
    have l2 : b ≤ v z := by
      by_contra! h1
      exact hno (v z) ((mem _).mpr (.inr (.inr ⟨z, hz, rfl⟩))) ⟨by linarith [k2.1, hzI.1], h1⟩
    have near (x : ℝ) (hx : x ∈ F) (h1 : u z ≤ x) (h2 : x ≤ v z) : x = u z ∨ x = v z := by
      obtain ⟨c, hc, h3, h4⟩ := anchor x hx
      have h5 : |x - z| ≤ D/8 := abs_le.mpr ⟨by linarith [k1.1], by linarith [k2.2]⟩
      have h6 : c = z := by
        by_contra hne
        have h7 := h.sep c hc z (Finset.mem_union_right _ hz) hne
        have h8 := abs_sub_le c x z
        rw [abs_sub_comm c x] at h8
        linarith
      subst h6
      exact h4.elim (fun h4 => absurd h4.1 (h.other c hz)) fun h4 => h4.2
    have ea : a = u z := (near a ha l1 (by linarith [hzI.1, k2.1])).resolve_right fun e => by
      linarith [hzI.1, k2.1]
    have eb : b = v z := (near b hb (by linarith [hzI.2, k1.2]) l2).resolve_left fun e => by
      linarith [hzI.2, k1.2]
    rw [ea, eb]; exact huv z hz
  · -- an easy interval
    push Not at hex
    refine .inl ⟨?_, hmono a b (unit a ha).1 hab (unit b hb).2 hex,
      hfill a b (unit a ha).1 (unit b hb).2 (dist a ha b hb hab)⟩
    by_contra! h1
    obtain ⟨c, hc, h2, h3⟩ := h.dense a b (unit a ha).1 (unit b hb).2 h1
    have h4 := abs_le.mp (hs c hc)
    have h5 := h.small
    exact hno (s c) ((mem _).mpr (.inl ⟨c, hc, rfl⟩)) ⟨by linarith [h4.1], by linarith [h4.2]⟩

end Rigid

module

public import TameBins.ProfileLlnClose
public import TameBins.ProfileLlnMean
public import TameBins.ProfileLlnTally
import Mathlib.Tactic

/-!
# The law of large numbers: one good stretch of a sample

If a stretch has local sites near both ends, if the guards do not fail outside of the stretch, and
if the best lists are stable there, then the bins of all near fits are the entries of the best
list, up to the points near the two ends of the stretch.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame num)

variable {f S : ℝ → ℝ} {D Ξ : Set ℝ} {n : ℕ} {M z r₀ Y κ h lam : ℝ} {r₁ : EReal} {X : Fin n → ℝ}
  {P : Bins} {G s L a b z₀ : ℕ}

theorem num_seen {c d c' d' : ℝ} (hc : 0 ≤ c) (hd : d ≤ L) (e1 : a + c = c') (e2 : a + d = d') :
    num (seen Ξ a L) (Ioc c d) = num Ξ (Ioc c' d') := by
  subst e1 e2
  rw [num, num, ← ncard_image_of_injective _ (add_right_injective (a : ℝ))]
  congr 1; ext y
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(mem_seen.1 h1).1, by simpa using h2, by simpa using h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨y - a, ⟨mem_seen.2 ⟨by simpa using h1, ?_, ?_⟩, ?_, ?_⟩, by simp⟩ <;> linarith

/-- The guards of all sites at the distance `s` and more, for places in `[a, a + L]`. -/
def Guards (Ξ : Set ℝ) (G s a L : ℕ) : Prop := ∀ b : ℕ, a ≤ b → b ≤ a + L → ∀ m : ℕ, s ≤ m →
  (num Ξ (Ioc (b - m - 1) b) : ℝ) ≤ 3 / 2 * m + 20 ∧
  (num Ξ (Ioc (b + 2 * G + 1) (b + 2 * G + 1 + m + 1)) : ℝ) ≤ 20 + 2 * m

/-- A local site is a block of the whole process, if the guards do not fail far away. -/
theorem loc_block (hΞ : Ξ.Finite) (hint : ∀ ξ ∈ Ξ, ∀ j : ℕ, ξ ≠ j) (hg : Guards Ξ G s a L)
    (hb : Loc G s L (seen Ξ a L) b) : Block Ξ 20 G h ((a + b : ℕ) : ℝ) := by
  obtain ⟨h1, h2, hs⟩ := hb
  have hL : (b : ℝ) + 2 * G + 1 + s ≤ L := by exact_mod_cast h2
  have hb0 := b.cast_nonneg (α := ℝ)
  have hG := G.cast_nonneg (α := ℝ)
  have hs0 := s.cast_nonneg (α := ℝ)
  have hsb : (s : ℝ) ≤ b := by exact_mod_cast h1
  have ico : ∀ j j' : ℕ, num Ξ (Ico (j : ℝ) j') = num Ξ (Ioc (j : ℝ) j') := fun j j' => by
    rw [num, num]; congr 1; ext y
    exact ⟨fun ⟨h, h3, h4⟩ => ⟨h, lt_of_le_of_ne h3 (hint y h j).symm, h4.le⟩,
      fun ⟨h, h3, h4⟩ => ⟨h, h3.le, lt_of_le_of_ne h4 (hint y h j')⟩⟩
  have fin : ∀ I : Set ℝ, (Ξ ∩ I).Finite := fun I => hΞ.inter_of_left I
  refine ⟨?_, ?_, ?_, fun a' h0 ha' => ?_, fun u hu _ => ?_⟩
  · have := ico (a + b) (a + b + G)
    push_cast at this ⊢
    rw [this]
    exact (num_seen hb0 (by linarith) (by ring) (by ring)).symm.trans hs.before
  · have := ico (a + b + G) (a + b + G + 1)
    push_cast at this ⊢
    rw [this]
    exact (num_seen (by linarith) (by linarith) (by ring) (by ring)).symm.trans hs.one
  · have := ico (a + b + G + 1) (a + b + 2 * G + 1)
    push_cast at this ⊢
    rw [this]
    exact (num_seen (by linarith) (by linarith) (by ring) (by ring)).symm.trans hs.after
  · have h3 := Nat.floor_le (sub_nonneg.2 ha')
    have h4 := Nat.lt_floor_add_one (((a + b : ℕ) : ℝ) - a')
    set m := ⌊((a + b : ℕ) : ℝ) - a'⌋₊
    have h5 : (num Ξ (Icc a' ((a + b : ℕ) : ℝ)) : ℝ) ≤
        num Ξ (Ioc (((a + b : ℕ) : ℝ) - m - 1) ((a + b : ℕ) : ℝ)) :=
      Nat.cast_le.2 (num_mono (fin _) fun y hy => ⟨by linarith [hy.1], hy.2⟩)
    refine h5.trans (le_trans ?_ (show 3 / 2 * (m : ℝ) + 20 ≤ _ by linarith))
    rcases lt_or_ge m b with hm | hm
    · have := hs.left m hm
      have hm' : (m : ℝ) + 1 ≤ b := by exact_mod_cast hm
      rwa [num_seen (c' := ((a + b : ℕ) : ℝ) - m - 1) (d' := ((a + b : ℕ) : ℝ)) (by linarith)
        (by linarith) (by push_cast; ring) (by push_cast; ring)] at this
    · exact (hg (a + b) (by omega) (by omega) m (h1.trans hm)).1
  · have h3 := Nat.floor_le hu
    have h4 := Nat.lt_floor_add_one u
    set m := ⌊u⌋₊
    have h5 : (num Ξ (Icc (((a + b : ℕ) : ℝ) + 2 * G + 1) (((a + b : ℕ) : ℝ) + 2 * G + 1 + u)) : ℝ)
        ≤ num Ξ (Ioc (((a + b : ℕ) : ℝ) + 2 * G + 1) (((a + b : ℕ) : ℝ) + 2 * G + 1 + m + 1)) := by
      refine Nat.cast_le.2 (ncard_le_ncard (fun y hy => ⟨hy.1, ?_, by linarith [hy.2.2]⟩) (fin _))
      refine lt_of_le_of_ne hy.2.1 fun e => hint y hy.1 (a + b + 2 * G + 1) ?_
      rw [← e]; push_cast; ring
    refine h5.trans (le_trans ?_ (show 20 + 2 * (m : ℝ) ≤ _ by linarith))
    rcases lt_or_ge m (L - (b + 2 * G + 1)) with hm | hm
    · have := hs.right m hm
      have hm' : (b : ℝ) + 2 * G + 1 + m + 1 ≤ L := by
        exact_mod_cast (by omega : b + 2 * G + 1 + m + 1 ≤ L)
      have hm0 := m.cast_nonneg (α := ℝ)
      rwa [num_seen (c' := ((a + b : ℕ) : ℝ) + 2 * G + 1)
        (d' := ((a + b : ℕ) : ℝ) + 2 * G + 1 + m + 1) (by linarith) (by linarith)
        (by push_cast; ring) (by push_cast; ring)] at this
    · exact (hg (a + b) (by omega) (by omega) m (by omega)).2

/-- Two local sites give a first and a last one. -/
theorem exists_ends {b b' : ℕ} (h : Loc G s L Ξ b) (h' : Loc G s L Ξ b')
    (hbb : b + 2 * G + 1 ≤ b') : ∃ c c', Ends G s L Ξ c c' ∧ c ≤ b ∧ b' ≤ c' := by
  classical
  have hex : ∃ c, Loc G s L Ξ c := ⟨b, h⟩
  have hle : ∀ c, Loc G s L Ξ c → c ≤ L := fun c hc => by have := hc.2.1; omega
  have h1 := Nat.find_min' hex h
  have h2 := Nat.le_findGreatest (hle b' h') h'
  exact ⟨Nat.find hex, Nat.findGreatest (Loc G s L Ξ) L, ⟨Nat.find_spec hex,
    fun c hc => Nat.find_min hex hc, Nat.findGreatest_spec (hle b' h') h', fun c hc hL =>
      Nat.findGreatest_is_greatest hc (hle c hL) hL, by omega⟩, h1, h2⟩

/-- What `block_goal` says about one fit. -/
def Known (f S : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) (P : Bins) (G : ℕ) (h Y c : ℝ) :
    Prop :=
  ∀ b, c ≤ b → b + 2 * G + 1 + h < Y → Block (marks f r₀ r₁ X) 20 G h b →
    ∀ σ ∈ marks f r₀ r₁ X ∩ Ico (b + G) (b + G + 1), lastAt f r₀ r₁ {σ} X P 1 = 1 ∧
      ∀ b', b + 2 * G + 1 ≤ b' → b' + 2 * G + 1 + h < Y → Block (marks f r₀ r₁ X) 20 G h b' →
      ∀ σ' ∈ marks f r₀ r₁ X ∩ Ico (b' + G) (b' + G + 1),
      ∀ cs, Between S (marks f r₀ r₁ X) σ σ' cs →
        ∀ k, lastAt f r₀ r₁ (Ioc σ σ') X P k = cs.count k

theorem marks_card (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) :
    (marks f r₀ r₁ X).ncard ≤ n := by
  refine (ncard_image_le ((finite_range X).inter_of_left _)).trans
    ((ncard_le_ncard inter_subset_left (finite_range X)).trans ?_)
  rw [← image_univ]
  exact (ncard_image_le finite_univ).trans (by simp)

/-- **One good stretch.** -/
theorem stretch_good (hF : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) (hP : OracleCount.LineFit X P)
    {c : ℝ} (hK : Known f S r₀ r₁ X P G h Y c) (hca : c ≤ a) (haY : a + L + h < Y)
    (hint : ∀ ξ ∈ marks f r₀ r₁ X, ∀ j : ℕ, ξ ≠ j) (hg : Guards (marks f r₀ r₁ X) G s a L)
    {t t' : ℕ} (ht : Loc G s L (seen (marks f r₀ r₁ X) a L) t)
    (ht' : Loc G s L (seen (marks f r₀ r₁ X) a L) t') (htt : t + 2 * G + 1 ≤ t')
    (htz : t + 2 * G + 1 ≤ z₀) (htz' : L ≤ t' + z₀) (hl : 0 < lam) (hκ : 0 < κ)
    (hfine : Fine κ L lam (seen (marks f r₀ r₁ X) a L))
    (hS : Close κ (Ioc 0 (L : ℝ)) (model lam) fun y => S (a + y)) (k : ℕ) :
    1 ≤ tallyAt f r₀ r₁ (Ioc a (a + L)) X P 0 ∧
    |(tallyAt f r₀ r₁ (Ioc a (a + L)) X P k : ℝ) -
      Z G s L k lam (seen (marks f r₀ r₁ X) a L)| ≤
        num (marks f r₀ r₁ X) (Ioc a (a + z₀)) +
          num (marks f r₀ r₁ X) (Ioc (a + L - z₀) (a + L)) := by
  set Ξ := marks f r₀ r₁ X
  have hΞ : Ξ.Finite := marks_finite f r₀ r₁ X
  obtain ⟨b, b', he, hbt, hbt'⟩ := exists_ends ht ht' htt
  have hB := loc_block (h := h) hΞ hint hg he.1
  have hB' := loc_block (h := h) hΞ hint hg he.2.2.1
  have hbL : (b : ℝ) + 2 * G + 1 ≤ L := by
    have := he.1.2.1; exact_mod_cast (by omega : b + 2 * G + 1 ≤ L)
  have hbL' : (b' : ℝ) + 2 * G + 1 ≤ L := by
    have := he.2.2.1.2.1; exact_mod_cast (by omega : b' + 2 * G + 1 ≤ L)
  have hbb : (b : ℝ) + 2 * G + 1 ≤ b' := by exact_mod_cast he.2.2.2.2
  have hG := G.cast_nonneg (α := ℝ)
  have hb0 := b.cast_nonneg (α := ℝ)
  obtain ⟨σ, hσ⟩ : (seen Ξ a L ∩ Ioc (b + G : ℝ) (b + G + 1)).Nonempty :=
    nonempty_of_ncard_ne_zero (by have := he.1.2.2.one; rw [num] at this; omega)
  obtain ⟨σ', hσ'⟩ : (seen Ξ a L ∩ Ioc (b' + G : ℝ) (b' + G + 1)).Nonempty :=
    nonempty_of_ncard_ne_zero (by have := he.2.2.1.2.2.one; rw [num] at this; omega)
  have hlt : σ < σ' := by linarith [hσ.2.2, hσ'.2.1]
  obtain ⟨cs, hcs⟩ := hfine σ hσ.1 σ' hσ'.1 hlt
  have hbest : Best G s L lam (seen Ξ a L) cs :=
    ⟨b, b', he, σ, hσ, σ', hσ', hcs _ (Move.close_refl hκ hl _)⟩
  have hbet : Between S Ξ (a + σ) (a + σ') cs := between_shift hσ.1 hσ'.1 (hcs _ hS)
  have m1 : a + σ ∈ Ξ ∩ Ico (((a + b : ℕ) : ℝ) + G) (((a + b : ℕ) : ℝ) + G + 1) := by
    refine ⟨(mem_seen.1 hσ.1).1, by push_cast; linarith [hσ.2.1], lt_of_le_of_ne
      (by push_cast; linarith [hσ.2.2]) fun e => hint _ (mem_seen.1 hσ.1).1 (a + b + G + 1) ?_⟩
    rw [e]; push_cast; ring
  have m2 : a + σ' ∈ Ξ ∩ Ico (((a + b' : ℕ) : ℝ) + G) (((a + b' : ℕ) : ℝ) + G + 1) := by
    refine ⟨(mem_seen.1 hσ'.1).1, by push_cast; linarith [hσ'.2.1], lt_of_le_of_ne
      (by push_cast; linarith [hσ'.2.2]) fun e => hint _ (mem_seen.1 hσ'.1).1 (a + b' + G + 1) ?_⟩
    rw [e]; push_cast; ring
  have hcount := ((hK ((a + b : ℕ) : ℝ) (by push_cast; linarith) (by push_cast; linarith) hB _ m1).2
    ((a + b' : ℕ) : ℝ) (by push_cast; linarith) (by push_cast; linarith) hB' _ m2 cs hbet)
  obtain ⟨s1, s2, s3⟩ := between_sum hbet
  have hsn : cs.sum ≤ n := by
    have := ncard_le_ncard (inter_subset_left (s := Ξ) (t := Icc (a + σ) (a + σ'))) hΞ
    have := marks_card f r₀ r₁ X
    change Ξ.ncard ≤ n at this
    omega
  have ht := tally_list hF.one_le s3 hsn hcount
  have hsplit : ∀ k, tallyAt f r₀ r₁ (Ioc a (a + L)) X P k =
      tallyAt f r₀ r₁ (Ioc a (a + σ)) X P k + size k cs +
        tallyAt f r₀ r₁ (Ioc (a + σ') (a + L)) X P k := fun k => by
    rw [← ht, ← tally_union, ← tally_union, Ioc_union_Ioc_eq_Ioc, Ioc_union_Ioc_eq_Ioc]
    · linarith [(mem_seen.1 hσ.1).2.1]
    · linarith [(mem_seen.1 hσ'.1).2.2]
    · linarith [(mem_seen.1 hσ.1).2.1]
    · linarith
    · rw [Ioc_union_Ioc_eq_Ioc (by linarith [(mem_seen.1 hσ.1).2.1]) (by linarith)]
      exact disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1)
    · exact disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1)
  constructor
  · rw [hsplit]
    have : 1 ≤ size 0 cs := by
      rw [size, ite_eq_left rfl]
      rcases cs with _ | ⟨c, cs⟩
      · simp at s1
      · simp
    omega
  · rw [Z_eq hbest, hsplit k]
    have fin : ∀ I : Set ℝ, (Ξ ∩ I).Finite := fun I => hΞ.inter_of_left I
    have e1 : tallyAt f r₀ r₁ (Ioc a (a + σ)) X P k ≤ num Ξ (Ioc a (a + z₀)) := by
      refine (tally_le hF hM hP).trans (num_mono (fin _) (Ioc_subset_Ioc_right ?_))
      have : (b : ℝ) + 2 * G + 1 ≤ z₀ := by exact_mod_cast (by omega : b + 2 * G + 1 ≤ z₀)
      linarith [hσ.2.2]
    have e2 : tallyAt f r₀ r₁ (Ioc (a + σ') (a + L)) X P k ≤
        num Ξ (Ioc (a + L - z₀) (a + L)) := by
      refine (tally_le hF hM hP).trans (num_mono (fin _) (Ioc_subset_Ioc_left ?_))
      have : (L : ℝ) ≤ b' + z₀ := by exact_mod_cast (by omega : L ≤ b' + z₀)
      linarith [hσ'.2.1]
    push_cast
    rw [show ∀ x y t : ℝ, x + y + t - y = x + t from fun x y t => by ring,
      abs_of_nonneg (by positivity)]
    exact add_le_add (Nat.cast_le.2 e1) (Nat.cast_le.2 e2)

end TameBins.Profile.Lln

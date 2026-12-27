module

public import HaarRisk.KnotFreeMove
import Mathlib.Tactic

/-! # Simultaneous free-cut improvements in all good blocks

See oracle/notes/knot-stein.md, "Counting the successful changes".
A site is chosen from the candidate alone, before seeing the path.
We change one block at a time. A change preserves all knots in every
other block, even for an original bin spanning several blocks. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
variable {δ L A p : ℝ} {B : Bins}

theorem one {a : ℝ} (hd : 0 < δ) (hp : 0 ≤ p) (hA : 2 < A)
    (hbig : 1 ≤ 2*(A-2)^2/(3*δ)-24/δ-3*p)
    (hB : Valid δ L B) (ha : 0 ≤ a) (hb : a+26*δ ≤ L) :
    ∃ s : Site a δ, ∀ (Y : ℝ → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      Success Y a δ A → ¬ Missing Y s A ε →
      ∀ C, Valid δ L C → Same a δ B C → Improves Y p δ L a ε C := by
  by_cases h : ∀ c, Center a δ c → Hit B δ c
  · obtain ⟨s,he,hf⟩ := site hd ha hb hB h
    refine ⟨s,?_⟩
    intro Y ε hε _ hs hg C hC heq
    have hel := heq.bin hB hC s.ha (by linarith [s.hr,s.hb]) he
    have her := heq.bin hB hC (by linarith [s.ha,s.hl]) s.hb hf
    exact move s hd hC hel her hs hε hg p
  push Not at h
  obtain ⟨c,hc,hmiss⟩ := h
  refine ⟨⟨a,a+δ,a+3*δ,le_rfl,by linarith,by linarith,by linarith⟩,?_⟩
  intro Y ε _ he hs _ C hC heq
  refine miss hd hp hA hbig hC ha hb hs hc ?_ he
  intro t hk
  by_contra! ht
  obtain ⟨h1,h2⟩ := abs_lt.mp ht
  obtain ⟨h3,h4⟩ := center_inside hd hc
  exact hmiss ⟨t,(heq t (by linarith) (by linarith)).mpr hk,ht⟩

private theorem separate {n : ℕ} {i j : Fin n} {t : ℝ} (hd : 0 < δ) (hij : i ≠ j)
    (hl : (j:ℝ)*(26*δ) ≤ t) (hr : t ≤ (j:ℝ)*(26*δ)+26*δ) :
    t ≤ (i:ℝ)*(26*δ) ∨ (i:ℝ)*(26*δ)+26*δ ≤ t := by
  rcases lt_or_gt_of_ne hij with h|h
  · have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    right
    linarith [mul_le_mul_of_nonneg_right h' hd.le]
  · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    left
    linarith [mul_le_mul_of_nonneg_right h' hd.le]

/-- For any feasible partition, choose sites deterministically. Every subset
of successful blocks passing both signed increment tests admits simultaneous
feasible edits with additive gain. -/
theorem gain {n : ℕ} (hd : 0 < δ) (hp : 0 ≤ p) (hA : 2 < A)
    (hbig : 1 ≤ 2*(A-2)^2/(3*δ)-24/δ-3*p)
    (hB : Valid δ L B) (hn : (n:ℝ)*(26*δ) ≤ L) :
    ∃ s : (j : Fin n) → Site ((j:ℝ)*(26*δ)) δ,
      ∀ (Y : ℝ → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ I : Finset (Fin n),
      (∀ j ∈ I, Success Y ((j:ℝ)*(26*δ)) δ A ∧ ¬ Missing Y (s j) A ε) →
      ∃ B', Valid δ L B' ∧ score Y p B + ε * I.card ≤ score Y p B' := by
  have hb (j : Fin n) : (j:ℝ)*(26*δ)+26*δ ≤ L := by
    have h : (j:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    linarith [mul_le_mul_of_nonneg_right h hd.le]
  choose s hs using fun j => one hd hp hA hbig hB (by positivity) (hb j)
  refine ⟨s,?_⟩
  intro Y ε hε he I hI
  suffices H : ∃ C, Valid δ L C ∧ score Y p B + ε * I.card ≤ score Y p C ∧
      ∀ j ∉ I, Same ((j:ℝ)*(26*δ)) δ B C by
    obtain ⟨C,hC,h,_⟩ := H
    exact ⟨C,hC,h⟩
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨B,hB,by simp,fun _ _ _ _ _ => Iff.rfl⟩
  | @insert i I hi ih =>
    obtain ⟨C,hC,hsc,hagree⟩ := ih (fun j hj => hI j (Finset.mem_insert_of_mem hj))
    obtain ⟨h1,h2⟩ := hI i (Finset.mem_insert_self ..)
    obtain ⟨D,hD,hsd,hout⟩ := hs i Y ε hε he h1 h2 C hC (hagree i hi)
    refine ⟨D,hD,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [hsc,hsd]
    intro j hj t ht ht'
    obtain ⟨hne,hj'⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
    exact (hagree j hj' t ht ht').trans (hout t (separate hd (Ne.symm hne) ht ht')).symm

end OracleCount.Knot.Free

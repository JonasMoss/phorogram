module

public import PseudoRegular.NetProbability
import Mathlib.Tactic

/-! Reindex real placements by the ordered bins of each nonempty rounded run. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

abbrev Slot (S : Finset Code) := Σ c : ↥S, Fin c.val.m

def rounded (D : ℕ) {S : Finset Code} (i : Slot S) : ℝ × ℝ :=
  (i.1.val.knot D i.2.val, i.1.val.knot D (i.2.val+1))

private theorem rounded_mono {D : ℕ} {S : Finset Code} (hd : 0 < D) (hp : Packed D S)
    (c : ↥S) : Monotone (c.val.knot D) := by
  have h := (hp.valid _ c.property).1.trans_le (hp.valid _ c.property).2.1
  have hs : 0 ≤ c.val.step D := by
    unfold Code.step
    exact div_nonneg (sub_nonneg.mpr (by gcongr)) (Nat.cast_nonneg _)
  intro i j hij
  unfold Code.knot
  gcongr

theorem rounded_nonneg {D : ℕ} {S : Finset Code} (hd : 0 < D) (hp : Packed D S)
    (i : Slot S) : 0 ≤ (rounded D i).1 := by
  refine le_trans ?_ (rounded_mono hd hp i.1 (Nat.zero_le i.2.val))
  simp only [Code.knot,Nat.cast_zero,zero_mul,add_zero]
  positivity

theorem rounded_disjoint {D : ℕ} {S : Finset Code} (hd : 0 < D) (hp : Packed D S) :
    Pairwise (fun i j : Slot S => Disjoint (Ico (rounded D i).1 (rounded D i).2)
      (Ico (rounded D j).1 (rounded D j).2)) := by
  have mono := rounded_mono hd hp
  have sep (c z : ↥S) (i : Fin c.val.m) (j : Fin z.val.m) (h : c.val.r ≤ z.val.l) :
      c.val.knot D (i.val+1) ≤ z.val.knot D j.val := by
    have hm : 0 < c.val.m := Nat.zero_lt_of_lt i.isLt
    refine (mono c i.isLt).trans (le_trans ?_ (mono z (Nat.zero_le j.val)))
    simp only [Code.knot,Code.step,Nat.cast_zero,zero_mul,add_zero,
      mul_div_cancel₀ _ (show (c.val.m:ℝ) ≠ 0 by positivity),add_sub_cancel]
    gcongr
  rintro ⟨c,i⟩ ⟨z,j⟩ hij
  simp only [rounded,Ico_disjoint_Ico]
  rcases hp.sep _ c.property _ z.property with h|h|h
  · have he : c = z := Subtype.ext h
    subst z
    have hne : i ≠ j := fun eq => hij (by rw [eq])
    rcases lt_or_gt_of_ne hne with a|a
    · exact (min_le_left _ _).trans ((mono c a).trans (le_max_right _ _))
    · exact (min_le_right _ _).trans ((mono c a).trans (le_max_left _ _))
  · exact (min_le_left _ _).trans ((sep c z i j h).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans ((sep z c j i h).trans (le_max_left _ _))

theorem failure_slots {f : ℝ → ℝ} {n D : ℕ} {a ε : ℝ} {S : Finset Code} {w : Batch}
    (hn : 0 < n) (hd : 0 < D) (ha : scale n / D ≤ a) (hw : w ∈ codeFailure f n D a ε S) :
    ∃ (X : Fin n → ℝ) (e : Slot S → ℝ × ℝ), draw n X = w ∧
      (∀ i, 0 ≤ (e i).1 ∧ (e i).2 ≤ 1 ∧ a ≤ scale n * width (e i) ∧
        (e i).1 - (rounded D i).1 ∈ Ico (0:ℝ) (1/D) ∧
        (e i).2 - (rounded D i).2 ∈ Ico (0:ℝ) (1/D)) ∧ ε < |∑ i, sampleGap f X (e i)| := by
  classical
  obtain ⟨X,R,d,m,hX,hr,hmin,hm,hS,hbad⟩ := hw
  let A := R.filter fun e => 0 < m e
  let g := fun e : ℝ × ℝ => encode D e.1 (d e) (m e)
  have hsmall (e) (he : e ∈ R) : 1/(D:ℝ) ≤ d e := by
    apply le_of_mul_le_mul_left _ (scale_pos hn)
    rw [← mul_div_assoc,mul_one]
    exact ha.trans (hmin e he)
  obtain ⟨_,_,hinj,hk⟩ := net_cover hd hr (le_refl R.card) hsmall hm
  have hpre (c : Code) (hc : c ∈ S) : ∃ e ∈ A, g e = c :=
    Finset.mem_image.mp (hS.symm ▸ hc)
  choose! z hz hg using hpre
  let cell (c : Code) (j : ℕ) := tile (z c).1 (d (z c)) j
  refine ⟨X,fun i => cell i.1.val i.2.val,hX,?_,?_⟩
  · rintro ⟨⟨c,hc⟩,j⟩
    have hzc := hz c hc
    have hmem := (Finset.mem_filter.mp hzc).1
    have heq := hg c hc
    have hj : j.val < m (z c) := j.isLt.trans_eq (congrArg Code.m heq.symm)
    have hpos := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/D) (hsmall _ hmem)
    obtain ⟨hl,_,hu⟩ := hr.proper _ hmem
    obtain ⟨h1,_,h2⟩ := tile_bounds (a := (z c).1) hpos hj
    have hb := hm _ hmem
    unfold width at hb
    have happ (i : ℕ) (hi : i ≤ m (z c)) :
        (z c).1 + i*d (z c) - c.knot D i ∈ Ico (0:ℝ) (1/D) := by
      have h := hk _ hzc i hi
      change (z c).1 + i*d (z c) - (g (z c)).knot D i ∈ _ at h
      rwa [heq] at h
    exact ⟨hl.trans h1,h2.trans (by linarith),by simpa only [cell,tile_width] using hmin _ hmem,
      happ j.val hj.le,happ (j.val+1) hj⟩
  · let F (c : Code) := ∑ j ∈ Finset.range c.m, sampleGap f X (cell c j)
    have heq (e) (he : e ∈ A) : z (g e) = e := by
      have hc : g e ∈ S := hS ▸ Finset.mem_image_of_mem g he
      exact hinj (hz _ hc) he (hg _ hc)
    have hsum : ∑ i : Slot S, sampleGap f X (cell i.1.val i.2.val) = ∑ c ∈ S, F c := by
      rw [Fintype.sum_sigma,← Finset.sum_coe_sort S F]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact
        Fin.sum_univ_eq_sum_range (fun j => sampleGap f X (cell i.val j)) i.val.m
    rw [hsum,← hS,Finset.sum_image hinj]
    have hF (e) (he : e ∈ A) :
        F (g e) = ∑ j ∈ Finset.range (m e), sampleGap f X (tile e.1 (d e) j) := by
      unfold F cell
      rw [heq e he]
      rfl
    rw [Finset.sum_congr rfl hF,Finset.sum_filter_of_ne]
    · exact hbad
    · intro e _ he
      exact Nat.pos_of_ne_zero (fun h => he (by simp [h]))

end OracleCount.PseudoRegular

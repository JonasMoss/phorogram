module
public import Penalised.FastSlopeSumForce
import Mathlib.Tactic

/-! A whole family of prescribed knots shares a single scan excess. The intermediate partitions and their cuts can depend on the sample. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMany
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}

structure Spaced (w : ℝ) (G : Finset ℝ) : Prop where
  margin : ∀ x ∈ G, 3*w ≤ x ∧ x+3*w ≤ 1
  sep : SlopeSumGrid.Separate G (6*w)

theorem Spaced.subset {G' : Finset ℝ} (h : Spaced w G) (hs : G' ⊆ G) : Spaced w G' :=
  ⟨fun _ hx => h.margin _ (hs hx),fun _ hx _ hy => h.sep _ (hs hx) _ (hs hy)⟩

theorem many (hb : Valid w B) (hw : 0 < w) (hK : 0 ≤ K) (hs : Splits w K F)
    (hg : LocalCost w M F H) (hG : Spaced w G) :
    ∃ (C : Bins) (D : ℝ → Bins), Valid w C ∧ (∀ x ∈ G, Strip w x (D x)) ∧
      (∀ x ∈ G, IsKnot C x) ∧
      (∑ e ∈ B, F e) ≤ (∑ e ∈ C, F e) + G.card*(2*K+M) + ∑ x ∈ G, ∑ e ∈ D x, H e := by
  induction G using Finset.induction_on with
  | empty => exact ⟨B,fun _ => ∅,hb,by simp⟩
  | @insert x G hx ih =>
    have h₁ := Finset.subset_insert x G
    obtain ⟨C,D,hC,hD,hk,hr⟩ := ih (hG.subset h₁)
    obtain ⟨hl,hu⟩ := hG.margin _ (Finset.mem_insert_self x G)
    obtain ⟨E,I,hE,hI,hkx,hkeep,hq⟩ := SlopeSumForce.force hC hw hK hs hg hl hu
    let J := Function.update D x I
    have hj (y : ℝ) (hy : y ∈ G) : J y = D y :=
      Function.update_of_ne (show y ≠ x by rintro rfl;exact hx hy) _ _
    have hj' : J x = I := Function.update_self ..
    refine ⟨E,J,hE,?_,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · rwa [hj']
      rw [hj _ h]
      exact hD _ h
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact hkx
      apply hkeep _ (hk _ h)
      rcases hG.sep x (Finset.mem_insert_self x G) y (h₁ h) (fun he => hx (he.symm ▸ h)) with h|h
      · left;linarith
      right;linarith
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,Finset.sum_insert hx,hj',
      Finset.sum_congr (s₁ := G) (s₂ := G) rfl
        (g := fun y => ∑ e ∈ D y, H e) (fun y hy => by rw [hj _ hy])]
    linarith only [hr,hq]

theorem apart {D : ℝ → Bins} (hG : Spaced w G) (hD : ∀ x ∈ G, Strip w x (D x))
    (hw : 0 < w) (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y)
    {e d : ℝ × ℝ} (he : e ∈ D x) (hd : d ∈ D y) :
    e ≠ d ∧ Disjoint (Ico e.1 e.2) (Ico d.1 d.2) := by
  obtain ⟨hl,hr⟩ := (hD _ hx).window _ he
  obtain ⟨hl',hr'⟩ := (hD _ hy).window _ hd
  have h : Disjoint (Ico e.1 e.2) (Ico d.1 d.2) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases hG.sep x hx y hy hne with h|h <;> linarith [hz.1,hz.2,hz'.1,hz'.2]
  refine ⟨?_,h⟩
  rintro rfl
  have ht := sub_pos.mp (hw.trans_le ((hD _ hx).proper _ he).2.2.1)
  exact Set.disjoint_left.mp h ⟨le_rfl,ht⟩ ⟨le_rfl,ht⟩


theorem sum_noise {D : ℝ → Bins} (hG : Spaced w G) (hD : ∀ x ∈ G, Strip w x (D x))
    (hw : 0 < w) (hu : 6*w ≤ u) (hT : 0 ≤ T)
    (hp : ShapePairRate.Packing Q w u T Y R) :
    (∑ x ∈ G, ∑ e ∈ D x, ShapePacking.square Q Y e) ≤ G.card * 6 * T + R := by
  have hd : (G : Set ℝ).PairwiseDisjoint D := by
    intro x hx y hy hne
    exact Finset.disjoint_left.mpr fun _ he hf => (apart hG hD hw hx hy hne he hf).1 rfl
  let I := G.biUnion D
  have hc : (I.card:ℝ) ≤ G.card * 6 := by
    have h := Finset.sum_le_sum fun x hx => (hD x hx).count
    rw [Finset.sum_const,smul_eq_mul,← Finset.card_biUnion hd] at h
    exact_mod_cast h
  have ht := hp ∅ I (by simp) (by simp [separated]) (by
    intro e he
    obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hl,hr,hw,he'⟩ := (hD x hx).proper _ he
    exact ⟨hl,hr,hw,he'.trans hu⟩) (by
    intro e he d hd hne
    obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp (show e ∈ I from he)
    obtain ⟨y,hy,hd⟩ := Finset.mem_biUnion.mp (show d ∈ I from hd)
    by_cases h : x = y
    · subst y; exact (hD x hx).sep he hd hne
    exact (apart hG hD hw hx hy h he hd).2)
  rw [Finset.sum_empty,zero_add] at ht
  have h := Finset.sum_le_sum (s := I)
    (fun e _ => le_max_left (ShapePacking.square Q Y e - T) 0)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  rw [← Finset.sum_biUnion hd]
  exact (sub_le_iff_le_add'.mp (h.trans ht)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hc hT) _)

theorem prescribe (hb : Valid w B) (hw : 0 < w) (hK : 0 ≤ K) (hs : Splits w K F)
    (hα : 0 ≤ α)
    (hg : LocalCost w M F (fun e => α*ShapePacking.square Q Y e))
    (hG : Spaced w G) (hu : 6*w ≤ u) (hT : 0 ≤ T)
    (hp : ShapePairRate.Packing Q w u T Y R) :
    ∃ C, Valid w C ∧ (∀ x ∈ G, IsKnot C x) ∧
      (∑ e ∈ B, F e) ≤ (∑ e ∈ C, F e) + G.card*(2*K+M) + α*(G.card * 6 * T + R) := by
  obtain ⟨C,D,hC,hD,hk,hh⟩ := many hb hw hK hs hg hG
  simp only [← Finset.mul_sum] at hh
  exact ⟨C,hC,hk,hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_noise hG hD hw hu hT hp) hα))⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumMany

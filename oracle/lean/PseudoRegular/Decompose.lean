module

public import PseudoRegular.Subdivision
public import PseudoRegular.Averages
import Mathlib.Tactic

/-! Maximal decomposition. A run starts at a bin with missing predecessor
and ends at the first missing forward step of the same width. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B : Bins} {s e : ℝ × ℝ} {m i : ℕ}

def spanBin (s : ℝ × ℝ) (m : ℕ) : ℝ × ℝ :=
  (s.1,s.1 + m*(s.2-s.1))

def consecutive (B : Bins) (s : ℝ × ℝ) (m : ℕ) : Prop :=
  0 < m ∧ (∀ i < m, tile s.1 (s.2-s.1) i ∈ B) ∧ tile s.1 (s.2-s.1) m ∉ B

@[simp] theorem tile_initial (s : ℝ × ℝ) : tile s.1 (s.2-s.1) 0 = s := by
  simp [tile]

theorem consecutive_exists (hb : FreePartition B) (hs : s ∈ B) :
    ∃ m, consecutive B s m := by
  have hw := sub_pos.mpr (hb.proper _ hs).2.1
  have hex : ∃ i, tile s.1 (s.2-s.1) i ∉ B := by
    obtain ⟨i,hi⟩ := exists_nat_gt ((1-s.1)/(s.2-s.1))
    refine ⟨i,fun h => ?_⟩
    have hl := (hb.proper _ h).2.1.trans_le (hb.proper _ h).2.2
    change s.1+i*(s.2-s.1) < 1 at hl
    linarith [(div_lt_iff₀ hw).mp hi]
  refine ⟨Nat.find hex, Nat.pos_of_ne_zero ?_,fun i hi => not_not.mp (Nat.find_min hex hi),
    Nat.find_spec hex⟩
  intro he
  have h := Nat.find_spec hex
  rw [he,tile_initial] at h
  exact h hs

theorem span_proper (hb : FreePartition B) (hs : s ∈ B) (hc : consecutive B s m) :
    0 ≤ (spanBin s m).1 ∧ (spanBin s m).1 < (spanBin s m).2 ∧ (spanBin s m).2 ≤ 1 := by
  have hw := sub_pos.mpr (hb.proper _ hs).2.1
  have hm := hc.1
  have hh := (hb.proper _ (hc.2.1 (m-1) (by omega))).2.2
  simp only [tile,Nat.sub_add_cancel hm] at hh
  exact ⟨(hb.proper _ hs).1, lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hm) hw),hh⟩

theorem no_other_start (hb : FreePartition B) (hs : s ∈ B) (hc : consecutive B s m)
    (he : e ∈ runStarts B) (hx : e.1 ∈ Ico (spanBin s m).1 (spanBin s m).2) : e = s := by
  have hw := sub_pos.mpr (hb.proper _ hs).2.1
  obtain ⟨j,hj,ht⟩ := tile_covers (a := s.1) (m := m) hw hx
  obtain ⟨he,hp⟩ := mem_runStarts.mp he
  have eq := (atBin_eq hb he (show e.1 ∈ Ico e.1 e.2 from
    ⟨le_rfl,(hb.proper _ he).2.1⟩)).symm.trans (atBin_eq hb (hc.2.1 j hj) ht)
  cases j with
  | zero => simpa using eq
  | succ j =>
    rw [eq,tile_prev] at hp
    exact (hp (hc.2.1 j (by omega))).elim

/-- Any bin belongs to a forward chain from a start. -/
theorem from_start (hb : FreePartition B) (he : e ∈ B) :
    ∃ s ∈ runStarts B, ∃ i, tile s.1 (s.2-s.1) i = e ∧
      ∀ j ≤ i, tile s.1 (s.2-s.1) j ∈ B := by
  classical
  let Good := fun a => ∃ s ∈ runStarts B, ∃ i, tile s.1 (s.2-s.1) i = a ∧
      ∀ j ≤ i, tile s.1 (s.2-s.1) j ∈ B
  change Good e
  by_contra h
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (B.filter fun a => ¬ Good a) Prod.fst
    ⟨e,Finset.mem_filter.mpr ⟨he,h⟩⟩
  obtain ⟨ha,hbad⟩ := Finset.mem_filter.mp ha
  apply hbad
  by_cases hp : prev a ∈ B
  · have hg : Good (prev a) := by
      by_contra hg
      exact (hb.proper _ hp).2.1.not_ge (hmin _ (Finset.mem_filter.mpr ⟨hp,hg⟩))
    obtain ⟨s,hs,j,hj,hall⟩ := hg
    have eq : tile s.1 (s.2-s.1) (j+1) = a := by
      have eq' := (tile_prev s.1 (s.2-s.1) j).trans hj
      have hl := congrArg Prod.snd eq'
      have hr := congrArg Prod.fst eq'
      simp only [prev] at hl hr
      exact Prod.ext hl (by linarith)
    refine ⟨s,hs,j+1,eq,fun k hk => ?_⟩
    rcases hk.eq_or_lt with rfl|hh
    · rwa [eq]
    · exact hall k (by omega)
  · exact ⟨a,mem_runStarts.mpr ⟨ha,hp⟩,0,tile_initial _,fun j hj => by
      rw [Nat.eq_zero_of_le_zero hj,tile_initial]; exact ha⟩

theorem maximal_regions (hb : FreePartition B) :
    ∃ R : Bins, FreePartition R ∧ R.card = runs B ∧
      ∃ M, (∀ e ∈ R, 0 < M e) ∧ subdivide R M = B := by
  classical
  choose! m hm using fun s (hs : s ∈ B) => consecutive_exists hb hs
  let g := fun s => spanBin s (m s)
  let R := (runStarts B).image g
  have mem (s) (hs : s ∈ runStarts B) := (mem_runStarts.mp hs).1
  have cov (e) (he : e ∈ B) :
      ∃ s ∈ runStarts B, ∃ i < m s, tile s.1 (s.2-s.1) i = e := by
    obtain ⟨s,hs,i,hi,hall⟩ := from_start hb he
    exact ⟨s,hs,i,lt_of_not_ge (fun h => (hm s (mem s hs)).2.2 (hall _ h)),hi⟩
  have hr : FreePartition R := by
    refine ⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
    · intro e he
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
      exact span_proper hb (mem s hs) (hm s (mem s hs))
    · intro e he f hf
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
      by_cases heq : s = t
      · exact Or.inl (congrArg g heq)
      rcases le_total s.1 t.1 with h|h
      · exact Or.inr (Or.inl (le_of_not_gt fun hl =>
          heq (no_other_start hb (mem s hs) (hm s (mem s hs)) ht ⟨h,hl⟩).symm))
      · exact Or.inr (Or.inr (le_of_not_gt fun hl =>
          heq (no_other_start hb (mem t ht) (hm t (mem t ht)) hs ⟨h,hl⟩)))
    · intro x hx
      obtain ⟨e,he,hl,hu⟩ := hb.covers _ hx
      obtain ⟨s,hs,i,hi,rfl⟩ := cov _ he
      have hw := sub_pos.mpr (hb.proper _ (mem s hs)).2.1
      obtain ⟨h1,_,h2⟩ := tile_bounds (a := s.1) hw hi
      exact ⟨_,Finset.mem_image_of_mem g hs,h1.trans hl,hu.trans_le h2⟩
  have pick (r) (hr : r ∈ R) : ∃ s ∈ runStarts B, g s = r := Finset.mem_image.mp hr
  choose! first hf using pick
  let M := fun r => m (first r)
  have pos (r) (hr : r ∈ R) : 0 < M r := (hm _ (mem _ (hf r hr).1)).1
  have sub : subdivide R M ⊆ B := by
    intro e he
    obtain ⟨r,hrr,he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,hi,rfl⟩ := mem_tiles.mp he'
    let s := first r
    have heq : spanBin s (M r) = r := (hf r hrr).2
    have hl : s.1 = r.1 := by exact (congrArg Prod.fst heq : (spanBin s (M r)).1 = r.1)
    have hu : s.1 + M r * (s.2-s.1) = r.2 := congrArg Prod.snd heq
    have hw : rateWidth r (M r) = s.2-s.1 := by
      have hn : (0:ℝ) < M r := by exact_mod_cast pos r hrr
      rw [rateWidth,div_eq_iff hn.ne']
      linarith
    rw [hw,← hl]
    exact (hm _ (mem s (hf r hrr).1)).2.1 _ hi
  have eq : subdivide R M = B := by
    refine Finset.Subset.antisymm sub fun e he => ?_
    have h := hb.proper _ he
    obtain ⟨d,hd,hx⟩ := (subdivide_free hr pos).covers e.1 ⟨h.1,h.2.1.trans_le h.2.2⟩
    have eq := (atBin_eq hb (sub hd) hx).symm.trans
      (atBin_eq hb he (show e.1 ∈ Ico e.1 e.2 from ⟨le_rfl,h.2.1⟩))
    exact eq ▸ hd
  refine ⟨R,hr,le_antisymm Finset.card_image_le ?_,M,pos,eq⟩
  exact eq ▸ runs_subdivide_le R M

theorem run_budget_iff (hb : FreePartition B) (k : ℕ) :
    runs B ≤ k ↔ ∃ R : Bins, FreePartition R ∧ R.card ≤ k ∧
      ∃ M, (∀ e ∈ R, 0 < M e) ∧ subdivide R M = B := by
  constructor
  · intro hk
    obtain ⟨R,hr,hc,hM⟩ := maximal_regions hb
    exact ⟨R,hr,hc.trans_le hk,hM⟩
  · rintro ⟨R,_,hc,M,_,rfl⟩
    exact (runs_subdivide_le R M).trans hc

end OracleCount.PseudoRegular

module

public import PseudoRegular.Chains
import Mathlib.Tactic

/-! Equal subdivisions of a region and assembly of a histogram from regions. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {a d x : ℝ} {m i : ℕ} {B R : Bins}

def tile (a d : ℝ) (i : ℕ) : ℝ × ℝ := (a+i*d, a+(i+1:ℕ)*d)

def tiles (a d : ℝ) (m : ℕ) : Bins := (Finset.range m).image (tile a d)

@[simp] theorem mem_tiles {e} : e ∈ tiles a d m ↔ ∃ i < m, tile a d i = e := by
  simp [tiles]

theorem tile_bounds (hd : 0 < d) (hi : i < m) :
    a ≤ (tile a d i).1 ∧ (tile a d i).1 < (tile a d i).2 ∧
      (tile a d i).2 ≤ a+m*d := by
  unfold tile
  dsimp
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hd) _,
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd.le) _⟩

theorem tile_prev (a d : ℝ) (i : ℕ) : prev (tile a d (i+1)) = tile a d i := by
  apply Prod.ext
  · simp only [tile,prev]
    push_cast
    ring
  · rfl

theorem tile_covers (hd : 0 < d) (hx : x ∈ Ico a (a+m*d)) :
    ∃ i < m, x ∈ Ico (tile a d i).1 (tile a d i).2 := by
  let i := ⌊(x-a)/d⌋₊
  have hl : (i:ℝ) ≤ (x-a)/d := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hd.le)
  have hr : (x-a)/d < i+1 := Nat.lt_floor_add_one _
  have hi : (i:ℝ) < m := hl.trans_lt ((div_lt_iff₀ hd).mpr (by linarith [hx.2]))
  refine ⟨i,by exact_mod_cast hi,?_,?_⟩
  · change a + i*d ≤ x
    linarith [(le_div_iff₀ hd).mp hl]
  · change x < a + (i+1:ℕ)*d
    push_cast
    linarith [(div_lt_iff₀ hd).mp hr]

theorem tiles_sep (hd : 0 < d) (i j : ℕ) :
    tile a d i = tile a d j ∨ (tile a d i).2 ≤ (tile a d j).1 ∨
      (tile a d j).2 ≤ (tile a d i).1 := by
  rcases lt_trichotomy i j with h|h|h
  · exact Or.inr (Or.inl (tile_bounds (a := a) hd h).2.2)
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inr (tile_bounds (a := a) hd h).2.2)

def rateWidth (e : ℝ × ℝ) (m : ℕ) := (e.2-e.1)/m

def subdivide (R : Bins) (M : ℝ × ℝ → ℕ) : Bins :=
  R.biUnion fun e => tiles e.1 (rateWidth e (M e)) (M e)

variable {M : ℝ × ℝ → ℕ}

theorem width_spec (hr : FreePartition R) (hm : ∀ e ∈ R, 0 < M e) {e} (he : e ∈ R) :
    0 < rateWidth e (M e) ∧ e.1 + M e * rateWidth e (M e) = e.2 := by
  have hn : (0:ℝ) < M e := by exact_mod_cast hm e he
  unfold rateWidth
  exact ⟨div_pos (sub_pos.mpr (hr.proper _ he).2.1) hn,
    by rw [mul_div_cancel₀ _ hn.ne',add_sub_cancel]⟩

theorem subdivide_free (hr : FreePartition R) (hm : ∀ e ∈ R, 0 < M e) :
    FreePartition (subdivide R M) := by
  have h (e) (he : e ∈ R) (i) (hi : i < M e) :
      e.1 ≤ (tile e.1 (rateWidth e (M e)) i).1 ∧
      (tile e.1 (rateWidth e (M e)) i).1 < (tile e.1 (rateWidth e (M e)) i).2 ∧
      (tile e.1 (rateWidth e (M e)) i).2 ≤ e.2 := by
    obtain ⟨hd,hw⟩ := width_spec hr hm he
    simpa only [hw] using (tile_bounds (a := e.1) hd hi)
  refine ⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro a ha
    obtain ⟨e,he,hi0⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_tiles.mp hi0
    obtain ⟨hl,hw,hu⟩ := h e he i hi
    exact ⟨(hr.proper _ he).1.trans hl,hw,hu.trans (hr.proper _ he).2.2⟩
  · intro a ha b hb
    obtain ⟨e,he,hi0⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_tiles.mp hi0
    obtain ⟨f,hf,hj0⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨j,hj,rfl⟩ := mem_tiles.mp hj0
    rcases hr.sep _ he _ hf with rfl|hle|hle
    · exact tiles_sep (width_spec hr hm he).1 i j
    · exact Or.inr (Or.inl ((h e he i hi).2.2.trans (hle.trans (h f hf j hj).1)))
    · exact Or.inr (Or.inr ((h f hf j hj).2.2.trans (hle.trans (h e he i hi).1)))
  · intro x hx
    obtain ⟨e,he,hx⟩ := hr.covers x hx
    obtain ⟨hd,hw⟩ := width_spec hr hm he
    obtain ⟨i,hi,ht⟩ := tile_covers (a := e.1) (m := M e) hd (x := x) (by rwa [hw])
    exact ⟨_,Finset.mem_biUnion.mpr ⟨e,he,mem_tiles.mpr ⟨i,hi,rfl⟩⟩,ht⟩

theorem runs_subdivide_le (R : Bins) (M : ℝ × ℝ → ℕ) : runs (subdivide R M) ≤ R.card := by
  let g := fun e : ℝ × ℝ => tile e.1 (rateWidth e (M e)) 0
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := R) (f := g))
  intro a ha
  obtain ⟨ha,hp⟩ := mem_runStarts.mp ha
  obtain ⟨e,he,hi0⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨i,hi,rfl⟩ := mem_tiles.mp hi0
  cases i with
  | zero => exact Finset.mem_image_of_mem g he
  | succ j =>
    rw [tile_prev] at hp
    exact (hp (Finset.mem_biUnion.mpr ⟨e,he,mem_tiles.mpr ⟨j,by omega,rfl⟩⟩)).elim

end OracleCount.PseudoRegular

module

public import Penalised.Basic
public import Count.ApproxGrid

/-!
# A countable score comparison for arbitrary positive widths

Round every interior cut down to a multiple of w/G. This preserves every
gap of at least w, including a chain of exactly tight gaps. Fix the right
endpoint. For any fixed sample even observations on cuts keep their bins
eventually, by the strict-left convention.
-/

open Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.Penalised

variable {w x y : ℝ} {G n : ℕ} {B : Bins}

namespace WidthApprox

def cut (w : ℝ) (G : ℕ) (x : ℝ) : ℝ :=
  if x = 1 then 1 else w * GridApprox.left G (x/w)

def edge (w : ℝ) (G : ℕ) (e : ℝ × ℝ) := (cut w G e.1, cut w G e.2)

def rounded (B : Bins) (w : ℝ) (G : ℕ) : Bins := B.image (edge w G)

theorem cut_le (hw : 0 < w) (hG : 0 < G) (hx : 0 ≤ x) : cut w G x ≤ x := by
  unfold cut
  split
  · exact le_of_eq ‹x = 1›.symm
  exact (mul_le_mul_of_nonneg_left (GridApprox.left_le hG (div_nonneg hx hw.le)) hw.le).trans_eq
    (mul_div_cancel₀ x hw.ne')

theorem cut_mono (hw : 0 < w) (hG : 0 < G) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    cut w G x ≤ cut w G y := by
  rcases hy.eq_or_lt with rfl | h
  · simpa [cut] using (cut_le hw hG hx).trans hxy
  · rw [cut, cut, ite_eq_right (hxy.trans_lt h).ne, ite_eq_right h.ne]
    exact mul_le_mul_of_nonneg_left (GridApprox.mono G
      (div_le_div_of_nonneg_right hxy hw.le)) hw.le

theorem cut_width (hw : 0 < w) (hG : 0 < G) (hx : 0 ≤ x) (hxy : w ≤ y-x)
    (hy : y ≤ 1) : w ≤ cut w G y - cut w G x := by
  rcases hy.eq_or_lt with rfl | h
  · have h1 : cut w G 1 = 1 := by simp [cut]
    rw [h1]
    linarith [cut_le hw hG hx]
  have hne : x ≠ 1 := by linarith
  rw [cut, cut, ite_eq_right h.ne, ite_eq_right hne, ← mul_sub]
  apply le_mul_of_one_le_right hw.le
  unfold GridApprox.left
  have hw' : x/w + 1 ≤ y/w := by
    rw [div_add_one hw.ne']
    exact div_le_div_of_nonneg_right (by linarith) hw.le
  have he : (x/w)*G + G ≤ (y/w)*G := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) G)
  have hg := Nat.floor_mono he
  rw [Nat.floor_add_natCast (by positivity)] at hg
  rw [← sub_div, le_div_iff₀ (show (0:ℝ) < G by positivity), one_mul, le_sub_iff_add_le',
    ← Nat.cast_add]
  exact Nat.cast_le.mpr hg

theorem cut_tendsto (hw : 0 < w) (hx : 0 ≤ x) :
    Tendsto (fun G => cut w G x) atTop (𝓝 x) := by
  by_cases h : x = 1
  · subst x
    simp [cut]
  · simpa [cut, h, mul_div_cancel₀ x hw.ne'] using
      (GridApprox.left_tendsto (div_nonneg hx hw.le)).const_mul w

theorem leftCDF_eventually (hw : 0 < w) (X : Fin n → ℝ) (hx : 0 ≤ x) :
    ∀ᶠ G : ℕ in atTop, leftCDF X (cut w G x) = leftCDF X x := by
  have he : ∀ᶠ G : ℕ in atTop, ∀ i, X i < cut w G x ↔ X i < x := by
    apply eventually_all.mpr
    intro i
    by_cases hi : X i < x
    · filter_upwards [(cut_tendsto hw hx).eventually_const_lt hi] with G h
      exact iff_of_true h hi
    · filter_upwards [eventually_gt_atTop 0] with G hG
      exact iff_of_false (fun h => hi (h.trans_le (cut_le hw hG hx))) hi
  filter_upwards [he] with G hG
  simp_rw [leftCDF,hG]

theorem valid (h : Valid w B) (hw : 0 < w) (hG : 0 < G) :
    Valid w (rounded B w G) ∧ InjOn (edge w G) (↑B : Set (ℝ × ℝ)) := by
  have h₁ : cut w G 1 = 1 := by simp [cut]
  have hwidth (e) (he : e ∈ B) := cut_width hw hG (h.1.proper e he).1
    (h.2 e he) (h.1.proper e he).2.2
  have hp (e) (he : e ∈ B) := sub_pos.mp (hw.trans_le (hwidth e he))
  have hsep (e : ℝ × ℝ) (he : e ∈ B) (f : ℝ × ℝ) (hf : f ∈ B) :
      e = f ∨ cut w G e.2 ≤ cut w G f.1 ∨ cut w G f.2 ≤ cut w G e.1 := by
    obtain ⟨hl,hlr,hr⟩ := h.1.proper _ he
    obtain ⟨hl',hlr',hr'⟩ := h.1.proper _ hf
    exact (h.1.sep e he f hf).imp_right (Or.imp
      (fun h => cut_mono hw hG (hl.trans hlr.le) h (hlr'.le.trans hr'))
      (fun h => cut_mono hw hG (hl'.trans hlr'.le) h (hlr.le.trans hr)))
  refine ⟨⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hl,hlr,hr⟩ := h.1.proper _ he
    refine ⟨?_,hp e he,(cut_le hw hG (hl.trans hlr.le)).trans hr⟩
    change 0 ≤ cut w G e.1
    unfold cut GridApprox.left
    split <;> positivity
  · intro a ha b hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
    exact (hsep e he f hf).imp_left (congrArg (edge w G))
  · intro t ht
    let S := B.filter fun e => cut w G e.1 ≤ t
    obtain ⟨a,ha,hat⟩ := h.1.covers t ht
    have hS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,
      (cut_le hw hG (h.1.proper a ha).1).trans hat.1⟩⟩
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S (fun e => cut w G e.1) hS
    obtain ⟨heB,het⟩ := Finset.mem_filter.mp he
    refine ⟨_,Finset.mem_image_of_mem _ heB,het,?_⟩
    change t < cut w G e.2
    obtain ⟨hl,hlr,hr⟩ := h.1.proper e heB
    rcases hr.eq_or_lt with heq | hr'
    · rw [heq,h₁]
      exact ht.2
    by_contra! hle
    obtain ⟨f,hf,hft⟩ := h.1.covers e.2 ⟨hl.trans hlr.le,hr'⟩
    have hfm : f ∈ S := Finset.mem_filter.mpr ⟨hf,
      (cut_mono hw hG (h.1.proper f hf).1 hft.1 hr).trans hle⟩
    have hef : e.2 ≤ f.1 := by
      rcases h.1.sep e heB f hf with rfl | h' | h'
      · exact (lt_irrefl _ hft.2).elim
      · exact h'
      · exact (hft.2.not_ge (h'.trans hlr.le)).elim
    have hf1 := (h.1.proper f hf).2.1.le.trans (h.1.proper f hf).2.2
    exact (hp e heB).not_ge ((cut_mono hw hG (hl.trans hlr.le) hef hf1).trans (hmax f hfm))
  · intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact hwidth e he
  · intro e he f hf hef
    have heq : cut w G e.1 = cut w G f.1 := congrArg Prod.fst hef
    rcases hsep e he f hf with h' | h' | h'
    · exact h'
    · exact ((hp e he).not_ge (h'.trans_eq heq.symm)).elim
    · exact ((hp f hf).not_ge (h'.trans_eq heq)).elim

theorem score_tendsto (h : Valid w B) (hw : 0 < w) (X : Fin n → ℝ) (price : ℝ) :
    Tendsto (fun G => lsScore X price (rounded B w G)) atTop (𝓝 (lsScore X price B)) := by
  have mass (e : ℝ × ℝ) (he : e ∈ B) :
      Tendsto (fun G => sampleMass X (cut w G e.1) (cut w G e.2)) atTop
        (𝓝 (sampleMass X e.1 e.2)) := by
    obtain ⟨hl,hlr,hr⟩ := h.1.proper e he
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0, leftCDF_eventually hw X hl,
      leftCDF_eventually hw X (hl.trans hlr.le)] with G hG h₁ h₂
    have hs := cut_mono hw hG hl hlr.le hr
    rw [sampleMass_eq X hs, sampleMass_eq X hlr.le, h₁, h₂]
  have width (e : ℝ × ℝ) (he : e ∈ B) :
      Tendsto (fun G => cut w G e.2 - cut w G e.1) atTop (𝓝 (e.2 - e.1)) := by
    obtain ⟨hl,hlr,_⟩ := h.1.proper e he
    exact (cut_tendsto hw (hl.trans hlr.le)).sub (cut_tendsto hw hl)
  have height (e : ℝ × ℝ) (he : e ∈ B) :
      Tendsto (fun G => sampleHeight X (cut w G e.1) (cut w G e.2)) atTop
        (𝓝 (sampleHeight X e.1 e.2)) :=
    (mass e he).div (width e he) (sub_ne_zero.mpr (h.1.proper e he).2.1.ne')
  have hE : Tendsto (fun G => ∑ e ∈ B,
      (cut w G e.2 - cut w G e.1) * sampleHeight X (cut w G e.1) (cut w G e.2)^2)
      atTop (𝓝 (energy X B)) :=
    tendsto_finsetSum B (fun e he => (width e he).mul ((height e he).pow 2))
  have hW : Tendsto (fun G => ∑ e ∈ B,
      sampleHeight X (cut w G e.1) (cut w G e.2) *
        (1 - sampleMass X (cut w G e.1) (cut w G e.2)))
      atTop (𝓝 (weight X B)) :=
    tendsto_finsetSum B (fun e he => (height e he).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub (mass e he)))
  apply ((hE.const_mul (n:ℝ)).sub (hW.const_mul price)).congr'
  filter_upwards [eventually_gt_atTop 0] with G hG
  have hi := (valid h hw hG).2
  rw [lsScore, energy, weight, rounded, Finset.sum_image hi, Finset.sum_image hi]
  rfl

/-- The exceptional right endpoint is coded by none. -/
def decode (w : ℝ) (G : ℕ) (a : Option ℕ) : ℝ :=
  match a with
  | none => 1
  | some i => w * ((i:ℝ) / G)

def code (w : ℝ) (G : ℕ) (x : ℝ) : Option ℕ :=
  if x = 1 then none else some ⌊(x/w)*G⌋₊

theorem decode_code (w : ℝ) (G : ℕ) (x : ℝ) : decode w G (code w G x) = cut w G x := by
  by_cases hx : x = 1 <;> simp [decode, code, cut, hx, GridApprox.left]

def candidates (w : ℝ) (p : ℕ × Finset (Option ℕ × Option ℕ)) : Bins :=
  p.2.image fun e => (decode w p.1 e.1, decode w p.1 e.2)

theorem rounded_mem (B : Bins) (w : ℝ) (G : ℕ) :
    rounded B w G ∈ Set.range (candidates w) := by
  refine ⟨(G, B.image fun e => (code w G e.1, code w G e.2)), ?_⟩
  simp [candidates, Finset.image_image, Function.comp_def, decode_code, rounded]
  rfl

end WidthApprox

open WidthApprox

/-- A single countable comparison family for all samples, including ties. -/
theorem exists_countable_competitors (n : ℕ) (price : ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ s : Set Bins, s.Countable ∧ (∀ B ∈ s, Valid w B) ∧
      ∀ (X : Fin n → ℝ) B, Valid w B → ∀ t, t < lsScore X price B →
        ∃ C ∈ s, t < lsScore X price C := by
  refine ⟨Set.range (candidates w) ∩ {B | Valid w B}, (Set.countable_range _).mono
    Set.inter_subset_left, fun _ h => h.2, ?_⟩
  intro X B h t ht
  obtain ⟨G,hG,hlt⟩ := ((eventually_gt_atTop 0).and
    ((score_tendsto h hw X price).eventually_const_lt ht)).exists
  exact ⟨_, ⟨rounded_mem B w G, (valid h hw hG).1⟩, hlt⟩

end OracleCount.Penalised

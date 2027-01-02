module

public import GridH1.StripSample
public import Count.CrossSlots
public import H1Counts.Inject

/-! Robust crossings on a fine grid for either sign of the local slope. -/
open Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open CrossSlots SharpRisk
variable {n G : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {l r u v m M a w A B lo hi η β R : ℝ} {O : Set ℝ}

theorem pair_geometry (fit : GridFit f X G P) (he : (l,r) ∈ P)
    (hf : Dens f g) (hc : Calm g a A B O) (ha : a ≠ 0) (hG : 0 < G)
    (hM : 0 < M) (mesh : 8*M*(3/G) ≤ m)
    (hh : sampleHeight X l r ≤ M)
    (hl : A ≤ l) (hr : r ≤ B) (hu : l ≤ u) (hv : v ≤ r) (huv : u < v)
    (near : ∃ z ∈ Icc A B, z ∉ O ∧ |u-z| ≤ 1/(G:ℝ))
    (cu : RobustCrossing X l r m u) (cv : RobustCrossing X l r m v) :
    m/M ≤ v-u ∧ ∃ t ∈ Ioo u v, |a| *((t-l)*(r-t))/4 < 2*M*(3/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨h0,hlr,h1⟩ := fit.1.proper _ he
  let z := fun t => fittedCDF X l r t - leftCDF X t
  have inc (s t : ℝ) (hst : s ≤ t) :
      fittedCDF X l r t - fittedCDF X l r s ≤ M*(t-s) := by
    unfold fittedCDF
    linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hst)]
  have start (t : ℝ) (ht : u < t) : z t ≤ -m + M*(t-u) := by
    unfold z
    linarith [inc _ _ ht.le, rightCDF_le_leftCDF X ht, cu.2]
  have rise (s t : ℝ) (hst : s ≤ t) : z t - z s ≤ M*(t-s) := by
    unfold z
    linarith [inc _ _ hst, leftCDF_mono X hst]
  have endv : m ≤ z v := cv.1
  have pos : 0 < M*(3/G) := by positivity
  have sep : m/M ≤ v-u := (div_le_iff₀ hM).mpr (by linarith [start v huv])
  refine ⟨sep,?_⟩
  obtain ⟨y,hy,hO,hyu⟩ := near
  have small : 1/(G:ℝ) ≤ m/M := (le_div_iff₀ hM).mpr (by linarith [show 1/(G:ℝ)*M = M*(3/G)/3 by ring])
  have ns := hc.near hf hl hlr hr hy hO (by linarith [(abs_le.mp hyu).2])
    (by linarith [(abs_le.mp hyu).1])
  -- Shift the target down three mesh units for a negative slope.
  let b := if a < 0 then -3*M*(3/G) else 0
  have b1 : -m/2 ≤ b := by unfold b; split <;> linarith
  have b2 : b ≤ 0 := by unfold b; split <;> linarith
  obtain ⟨t,ht,hut,htv,-,-,hz,hz'⟩ := exists_grid_crossing
    (z := fun x => (z x-b)/M) (m := (m/2)/M) hG (h0.trans hu) huv (hv.trans h1)
    le_rfl ((le_div_iff₀ hM).mpr (by linarith))
    (fun x hx => by
      rw [← neg_div, div_le_iff₀ hM, add_mul, div_mul_cancel₀ _ hM.ne']
      linarith [start x hx, mul_pos hM (sub_pos.mpr hx)])
    ((div_le_div_iff_of_pos_right hM).mpr (by linarith))
    (fun x y hxy => by
      rw [← sub_div, div_le_iff₀ hM]
      linarith [rise x y hxy, mul_nonneg hM.le (sub_nonneg.mpr hxy)])
  rw [le_div_iff₀ hM] at hz
  rw [div_le_iff₀ hM] at hz'
  have target : ∃ d : ℝ, 0 < d ∧ d ≤ 2*M*(3/G) ∧ z t = SignType.sign a * d := by
    rcases ha.lt_or_gt with h | h
    · rw [show b = -3*M*(3/G) by simp [b,h]] at hz hz'
      exact ⟨-z t,by linarith,by linarith,by simp [sign_neg h]⟩
    rw [show b = 0 by simp [b,h.not_gt]] at hz hz'
    exact ⟨z t,by linarith,by linarith,by simp [sign_pos h]⟩
  obtain ⟨d,hd,hd',eq⟩ := target
  refine ⟨t,⟨hut,htv⟩,?_⟩
  by_contra! big
  have hs := hd'.trans big
  have lt := hu.trans_lt hut
  have tr := htv.trans_le hv
  have gain := hf.gain_small ns lt tr hd.le hs eq
  have := sub_pos.mpr hlr
  exact (by positivity : 0 < (r-l)*d*|a|/4).not_ge
    (gain.trans (fit_split fit hf.cont he ht lt tr))

/-- In a bin of length d the edge width can be reduced to 48 M / (G |a| d).
The uniform square-root width is still available for short bins. -/
theorem pair_bound_adaptive (fit : GridFit f X G P) (he : (l,r) ∈ P)
    (hf : Dens f g) (hc : Calm g a A B O) (ha : a ≠ 0) (hG : 0 < G)
    (hM : 0 < M) (hw : 0 < w) (mesh : 8*M*(3/G) ≤ m)
    (size : 2*M*(3/G) ≤ |a| * max (w^2) (w*(r-l)/2)/4) (hh : sampleHeight X l r ≤ M)
    (hl : A ≤ l) (hr : r ≤ B) (hu : l ≤ u) (hv : v ≤ r) (huv : u < v)
    (near : ∃ z ∈ Icc A B, z ∉ O ∧ |u-z| ≤ 1/(G:ℝ))
    (cu : RobustCrossing X l r m u) (cv : RobustCrossing X l r m v) :
    m/M ≤ v-u ∧ (u-l < w ∨ r-v < w) := by
  obtain ⟨sep,t,⟨hut,htv⟩,small⟩ := pair_geometry fit he hf hc ha hG hM mesh hh
    hl hr hu hv huv near cu cv
  refine ⟨sep,?_⟩
  by_contra! edge
  have h₁ : w ≤ t-l := by linarith [edge.1]
  have h₂ : w ≤ r-t := by linarith [edge.2]
  have prod : max (w^2) (w*(r-l)/2) ≤ (t-l)*(r-t) := by
    apply max_le
    · rw [sq]; exact mul_le_mul h₁ h₂ hw.le (hw.trans_le h₁).le
    · nlinarith [mul_le_mul_of_nonneg_right h₁ (hw.trans_le h₂).le,
        mul_le_mul_of_nonneg_left h₂ (hw.trans_le h₁).le]
  exact small.not_ge (size.trans (by gcongr))

theorem pair_bound (fit : GridFit f X G P) (he : (l,r) ∈ P)
    (hf : Dens f g) (hc : Calm g a A B O) (ha : a ≠ 0) (hG : 0 < G)
    (hM : 0 < M) (hw : 0 < w) (mesh : 8*M*(3/G) ≤ m)
    (size : 2*M*(3/G) ≤ |a| *w^2/4) (hh : sampleHeight X l r ≤ M)
    (hl : A ≤ l) (hr : r ≤ B) (hu : l ≤ u) (hv : v ≤ r) (huv : u < v)
    (near : ∃ z ∈ Icc A B, z ∉ O ∧ |u-z| ≤ 1/(G:ℝ))
    (cu : RobustCrossing X l r m u) (cv : RobustCrossing X l r m v) :
    m/M ≤ v-u ∧ (u-l < w ∨ r-v < w) := by
  exact pair_bound_adaptive fit he hf hc ha hG hM hw mesh
    (size.trans (by gcongr; exact le_max_left _ _)) hh hl hr hu hv huv near cu cv

/-- Two edge strips of width w, plus at most one interior crossing. -/
theorem RobustSupply.pack (supply : RobustSupply f X P G A B lo η β R O)
    (fit : GridFit f X G P) (hf : Dens f g) (s : Spot f lo hi A B)
    (hc : Calm g a A B O) (ha : a ≠ 0) (hn : 0 < n) (hg : 0 < G)
    (hb : 0 < β) (hM : 2*hi + 4*(lo*η^2)/β ≤ M) (hw : 0 < w)
    (mesh : 8*M*(3/G) ≤ β/n) (size : 2*M*(3/G) ≤ |a| *w^2/4) :
    R ≤ (occupied X P:ℝ) * ((2*⌈w/(β/n/M)⌉₊+1:ℕ):ℝ) := by
  obtain ⟨U,hcard,hU⟩ := supply
  choose! k hk using fun x hx => (hU x hx).2
  have hlo := s.pos
  have hhi := s.hi_pos
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  let b := β/n/M
  have hb' : 0 < b := by unfold b; positivity
  refine hcard.trans ?_
  suffices U.card ≤ occupied X P * (2*⌈w/b⌉₊+1) by exact_mod_cast this
  rw [occupied,← Finset.card_range (2*⌈w/b⌉₊+1),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => (k t,slot (k t).1 (k t).2 w b t))
  · intro t ht
    obtain ⟨he,_,_,_,hmem,hr⟩ := hk t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨he,hr.occupied_bin
      (by positivity) (fit.1.proper _ he).2.1 hmem.1⟩,
      Finset.mem_range.mpr (slot_lt hb' ⟨hmem.1,hmem.2.le⟩)⟩
  · have ne (x y) (hx : x ∈ U) (hy : y ∈ U) (hlt : x < y) (he : k x = k y) :
        slot (k x).1 (k x).2 w b x ≠ slot (k y).1 (k y).2 w b y := by
      obtain ⟨he1,e2,e3,e4,e5,e6⟩ := hk x hx
      obtain ⟨-, -, -, -, f5, f6⟩ := hk y hy
      rw [← he] at f5 f6 ⊢
      have hlr := (fit.1.proper _ he1).2.1
      have hh := (s.height hf.cont hn hb e2 hlr e3 e4 e6 e5.1 e5.2.le).trans hM
      obtain ⟨h1,h2⟩ := pair_bound fit he1 hf hc ha hg hm hw mesh size hh e2 e3
        e5.1 f5.2.le hlt (hU x hx).1 e6 f6
      exact slot_ne hb' e5.1 f5.2.le h1 h2
    intro x hx y hy he
    obtain ⟨e,h⟩ := Prod.mk.inj he
    exact le_antisymm (le_of_not_gt (fun h' => ne y x hy hx h' e.symm h.symm))
      (le_of_not_gt (fun h' => ne x y hx hy h' e h))

end OracleCount.GridH1

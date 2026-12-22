module

public import H1Counts.Cells
public import Count.Starts

/-! First observations of the occupied bins, for a density with zeros. The
fitted curve is used in probability time. Where the distribution function is
flat its inverse is chosen to return the knots. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g u v : ℝ → ℝ} {e k n : ℕ} {T l r E : ℝ} {X : Fin n → ℝ} {P : Bins} {allowed : ℝ → Prop}

theorem HasEnergyOn.shrink (hu : HasEnergyOn u (T*l) (T*r) E) (hT : 0 < T) :
    HasEnergyOn (fun t => u (T*t)/√T) l r E := by
  refine ⟨hu.nonneg, ?_⟩
  intro ι _ s t h
  have h' : DisjointIntervals (T*l) (T*r) (fun i => T*s i) (fun i => T*t i) :=
    ⟨fun i => mul_le_mul_of_nonneg_left (h.left i) hT.le, fun i => mul_lt_mul_of_pos_left (h.lt i) hT,
      fun i => mul_le_mul_of_nonneg_left (h.right i) hT.le, fun i j hij =>
      (h.sep hij).imp (fun h => mul_le_mul_of_nonneg_left h hT.le)
        fun h => mul_le_mul_of_nonneg_left h hT.le⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hu.bound h')
  have := sub_pos.mpr (h.lt i)
  rw [← sub_div, div_pow, sq_sqrt hT.le, ← mul_sub, div_div]

theorem HasEnergyOn.congr_on (hu : HasEnergyOn u l r E) (h : ∀ t ∈ Icc l r, v t = u t) :
    HasEnergyOn v l r E := by
  refine ⟨hu.nonneg, ?_⟩
  intro ι _ s t hd
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hu.bound hd)
  rw [h _ ⟨(hd.left i).trans (hd.lt i).le, hd.right i⟩, h _ ⟨hd.left i, (hd.lt i).le.trans (hd.right i)⟩]

/-- Position with a given probability time, a knot if possible. -/
def place (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (t : ℝ) : ℝ :=
  if h : ∃ e ∈ P, 0 < sampleMass X e.1 e.2 ∧ prim f e.1 = t then (Classical.choose h).1
  else if h : ∃ x ∈ Icc (0:ℝ) 1, prim f x = t then Classical.choose h else 0

def timeCurve (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (T t : ℝ) : ℝ :=
  T^2*((∫ z in (0:ℝ)..place f X P t, histogram X P z) - prim f (place f X P t))/√T

theorem leading {e : ℝ × ℝ} (he : 0 < sampleMass X e.1 e.2) :
    ∃ i, X i ∈ Ico e.1 e.2 ∧ ∀ j, X j < X i → X j < e.1 := by
  rw [sampleMass_card] at he
  let S := Finset.univ.filter fun i => X i ∈ Ico e.1 e.2
  have hp : S.Nonempty := by
    by_contra hn
    have : S.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hn]; rfl
    change 0 < (S.card : ℝ) / n at he
    simp [this] at he
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S X hp
  have h := (Finset.mem_filter.mp hi).2
  refine ⟨i, h, fun j hj => lt_of_not_ge fun hj' => hj.not_ge (hmin j ?_)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', hj.trans h.2⟩

theorem Dens.occupied_lt (hD : Dens f g) (hpos : ∀ i, 0 < f (X i)) {e : ℝ × ℝ}
    (he : 0 < sampleMass X e.1 e.2) : prim f e.1 < prim f e.2 := by
  obtain ⟨i, hi, -⟩ := leading he
  exact (hD.mono hi.1).trans_lt (hD.prim_lt hi.2 (.inl (hpos i)))

theorem Dens.place_knot (hD : Dens f g) (hP : PartitionOn allowed P) (hpos : ∀ i, 0 < f (X i))
    {e : ℝ × ℝ} (he : e ∈ P) (ho : 0 < sampleMass X e.1 e.2) : place f X P (prim f e.1) = e.1 := by
  have h : ∃ d ∈ P, 0 < sampleMass X d.1 d.2 ∧ prim f d.1 = prim f e.1 := ⟨e, he, ho, rfl⟩
  rw [place, dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  set d := Classical.choose h
  rcases hP.sep d h1 e he with h4 | h4 | h4
  · rw [h4]
  · exact ((hD.occupied_lt hpos h2).trans_le (hD.mono h4)).ne h3 |>.elim
  · exact ((hD.occupied_lt hpos ho).trans_le (hD.mono h4)).ne h3.symm |>.elim

theorem Dens.place_mem (hD : Dens f g) (hP : PartitionOn allowed P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    place f X P t ∈ Icc (0:ℝ) 1 ∧ prim f (place f X P t) = t := by
  unfold place
  by_cases h : ∃ e ∈ P, 0 < sampleMass X e.1 e.2 ∧ prim f e.1 = t
  · rw [dite_eq_left h]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    obtain ⟨h4, h5, h6⟩ := hP.proper _ h1
    exact ⟨⟨h4, h5.le.trans h6⟩, h3⟩
  · have h' : ∃ x ∈ Icc (0:ℝ) 1, prim f x = t :=
      intermediate_value_Icc zero_le_one (prim_cont hD.cont).continuousOn
        (by rw [prim_zero, hD.prim_one]; exact ht)
    rw [dite_eq_right h, dite_eq_left h']
    exact Classical.choose_spec h'

/-- On a cell where the loss is below the infimum of f the curve has energy at most one. -/
theorem Dens.cell_energy (hD : Dens f g) (hP : PartitionOn allowed P) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hk : k < 2^e) (hp : 0 < cellMin f e k)
    (hl : (n:ℝ)*cellInt f (fun x => (histogram X P x - f x)^2) e k ≤ cellMin f e k) :
    HasEnergyOn (timeCurve f X P T) (left e k) (right e k) 1 := by
  obtain ⟨hi, A, B, s, hA, hB, hS⟩ := hD.cell_spot hk hp
  have h1 := s.curve_energy (X := X) hD hT hn hP le_rfl s.lt.le le_rfl
  rw [hA, hB] at h1
  have h2 : (n:ℝ)*(∫ z in A..B, (histogram X P z - f z)^2)/cellMin f e k ≤ 1 := by
    rw [div_le_one hp, intervalIntegral.integral_of_le s.lt.le, ← hS]; exact hl
  have h3 := (h1.shrink hT).mono le_rfl le_rfl h2
  refine h3.congr_on fun t ht => ?_
  obtain ⟨h4, h5⟩ := hD.place_mem (X := X) hP
    (show t ∈ Icc (0:ℝ) 1 from ⟨(left_nonneg _ _).trans ht.1, ht.2.trans (right_le hk)⟩)
  have h6 : place f X P t ∈ Icc A B := by
    constructor
    · refine le_of_not_gt fun hlt => ?_
      have := hD.prim_lt hlt (.inr (s.fpos (left_mem_Icc.mpr s.lt.le)))
      rw [h5, hA] at this; exact ht.1.not_gt this
    · refine le_of_not_gt fun hlt => ?_
      have := hD.prim_lt hlt (.inl (s.fpos (right_mem_Icc.mpr s.lt.le)))
      rw [h5, hB] at this; exact ht.2.not_gt this
  have h7 := s.curve_eq (X := X) (P := P) hD hT h6
  rw [h5] at h7
  change _ = curve f X P T A B (T*t)/√T
  rw [h7, timeCurve, h5]

theorem Dens.starts (hD : Dens f g) (hP : PartitionOn allowed P) (hX : Reg f X)
    (hpos : ∀ i, 0 < f (X i)) (hT : 0 < T) (hn : (n:ℝ) = T^3) :
    ∃ (s : Finset ℝ) (l : ℝ → ℝ), s.card = occupied X P ∧
      Starts (times f X) (timeCurve f X P T) s l := by
  have hn0 : 0 < (n:ℝ) := hn.symm ▸ (by positivity : 0 < T^3)
  let A := P.filter fun e => 0 < sampleMass X e.1 e.2
  have hf (e : ↥A) := leading (X := X) (e := e.val) (Finset.mem_filter.mp e.2).2
  choose z hz hmin using hf
  let F := fun e : ↥A => prim f (X (z e))
  let L := fun e : ↥A => prim f e.val.1
  have hB (e : ↥A) := (Finset.mem_filter.mp e.2).1
  have hO (e : ↥A) := (Finset.mem_filter.mp e.2).2
  have hFi : Function.Injective F := by
    intro e d hed
    have h1 : z e = z d := hX.inj hed
    by_contra hne
    exact Set.disjoint_left.mp (hP.disjoint (hB e) (hB d) (fun eq => hne (Subtype.ext eq)))
      (hz e) (h1 ▸ hz d)
  let s := Finset.univ.image F
  let l := fun t => if ht : t ∈ s then L (Classical.choose (Finset.mem_image.mp ht)) else 0
  have hl (e : ↥A) : l (F e) = L e := by
    have he : F e ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [l, dite_eq_left he]
    exact congrArg L (hFi (Classical.choose_spec (Finset.mem_image.mp he)).2)
  have lt_of (i j : Fin n) (h : prim f (X i) < prim f (X j)) : X i < X j :=
    lt_of_not_ge fun hle => (hD.mono hle).not_gt h
  refine ⟨s, l, ?_, ?_⟩
  · unfold s
    rw [Finset.card_image_of_injective _ hFi, Finset.card_univ, Fintype.card_coe]
    rfl
  have lift {p : ℝ → Prop} (hp : ∀ e, p (F e)) : ∀ t ∈ s, p t := by
    intro t ht
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
    exact hp e
  constructor
  · exact lift fun e => Ioo_subset_Ioc_self (hX.tmem _)
  · exact lift fun e => ⟨z e, rfl⟩
  · apply lift; intro e; rw [hl]; exact hD.mono (hz e).1
  · apply lift; intro e; apply lift; intro d hed
    rw [hl]
    rcases hP.sep _ (hB e) _ (hB d) with he | he | he
    · exact (hed.ne (congrArg F (Subtype.ext he))).elim
    · exact hD.prim_lt ((hz e).2.trans_le he) (.inl (hpos _))
    · exact (hed.not_ge (hD.mono ((hz d).2.le.trans (he.trans (hz e).1)))).elim
  · apply lift; intro e i hi
    rw [hl]
    exact hD.prim_lt (hmin e i (lt_of _ _ hi)) (.inl (hpos _))
  · apply lift; intro e
    rw [hl]
    have h1 : place f X P (L e) = e.val.1 := hD.place_knot hP hpos (hB e) (hO e)
    change √(n:ℝ) * timeCurve f X P T (L e) =
      (∑ i, if prim f (X i) < prim f e.val.1 then (1:ℝ) else 0) - (n:ℝ)*prim f e.val.1
    have h2 (i : Fin n) : prim f (X i) < prim f e.val.1 ↔ X i < e.val.1 :=
      ⟨fun h => lt_of_not_ge fun hle => (hD.mono hle).not_gt h, fun h => hD.prim_lt h (.inl (hpos i))⟩
    have h3 : √(n:ℝ) = T*√T := by
      rw [hn, show T^3 = T^2*T by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]
    rw [timeCurve, h1, hP.integral_eq_fittedCDF (fun i => (hX.mem i).1.le) (hB e)
      ⟨le_rfl, (hP.proper _ (hB e)).2.1.le⟩, fittedCDF, sub_self, zero_mul, add_zero, leftCDF, h3]
    simp_rw [h2]
    have h4 : 0 < √T := sqrt_pos.mpr hT
    field_simp
    rw [hn]

end OracleCount

module

public import GridH1.GridForce
public import GridH1.ZeroCompare
public import GridH1.VisitCells
public import GridCounts.Seq

/-! # The energy of a minimizer inside a shell

Between its first and its last knot in a shell, a minimizer on the grid is at least as good as every
other partition with the same ends. So `shell_cheap` bounds its loss there. The fit gives a curve on
[0,1] that is constant outside these two knots and has energy of order τ. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lo hi u v a ρ τ l r E T : ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins}
  {k : ℕ → ℕ}

/-- The value of w at the nearest point of [l,r]. -/
def clampTo (w : ℝ → ℝ) (l r x : ℝ) : ℝ := w (max l (min x r))

theorem energy_clamp {w : ℝ → ℝ} (hw : HasEnergyOn w l r E) (hlr : l ≤ r) (l' r' : ℝ) :
    HasEnergyOn (clampTo w l r) l' r' E := by
  refine ⟨hw.nonneg, ?_⟩
  intro ι _ s t h
  let c (x : ℝ) : ℝ := max l (min x r)
  have hc {x y : ℝ} (hxy : x ≤ y) : c x ≤ c y := max_le_max le_rfl (min_le_min hxy le_rfl)
  have hc1 (x) : l ≤ c x := le_max_left _ _
  have hc2 (x) : c x ≤ r := max_le hlr (min_le_right _ _)
  have hc3 {x y : ℝ} (hxy : x ≤ y) : c y - c x ≤ y - x := by
    simp only [c]
    rcases max_cases l (min x r) with h1 | h1 <;> rcases max_cases l (min y r) with h2 | h2 <;>
      rcases min_cases x r with h3 | h3 <;> rcases min_cases y r with h4 | h4 <;> linarith
  have hd : DisjointIntervals l r (fun i : {i // c (s i) < c (t i)} => c (s i))
      (fun i => c (t i)) := by
    refine ⟨fun i => hc1 _, fun i => i.2, fun i => hc2 _, fun i j hij => ?_⟩
    exact (h.sep (fun e => hij (Subtype.ext e))).imp (fun h => hc h) (fun h => hc h)
  have h1 := hw.bound hd
  refine le_trans ?_ h1
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => c (s i) < c (t i)) (fun i => by simp)
    (fun i => (w (c (t i)) - w (c (s i)))^2/(c (t i) - c (s i))), Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  have hst := h.lt i
  change (w (c (t i)) - w (c (s i)))^2/(t i - s i) ≤ _
  split_ifs with hi
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hi) (hc3 hst.le)
  · rw [le_antisymm (hc hst.le) (not_lt.mp hi)]; simp

theorem energy_mono {w : ℝ → ℝ} {E' : ℝ} (hw : HasEnergyOn w l r E) (h : E ≤ E') :
    HasEnergyOn w l r E' :=
  ⟨hw.nonneg.trans h, fun hd => (hw.bound hd).trans h⟩

theorem before_time (h : Dens f g) (X : Fin n → ℝ) (hn : 0 < n) {x : ℝ} (hx : 0 < f x) :
    before (times f X) (prim f x) = n*leftCDF X x := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∑ i, if prim f (X i) < prim f x then (1:ℝ) else 0) = _
  simp only [h.lt_iff hx, leftCDF]
  field_simp

theorem seq_knot (s : GridSeq B G m k) (h : PartitionOn (OnGrid G) B) (hG : 0 < G) {i : ℕ}
    (hi : i ≤ m) : OracleCount.IsKnot B ((k i:ℝ)/G) := by
  intro e he hlt
  rcases hi.eq_or_lt with rfl | hi
  · rw [s.last, div_self (by exact_mod_cast hG.ne')]; exact (h.proper e he).2.2
  · have hm := s.mem i hi
    have hp := h.proper e he
    have hp' := h.proper _ hm
    rcases h.sep e he _ hm with h' | h' | h'
    · rw [h'] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h'
    · simp only at h' hp'
      linarith

theorem Shell.spot (s : Shell f g lo hi u v a ρ) : Spot f (lo*a) (hi*a) u v :=
  ⟨s.left, s.lt, s.right, mul_pos s.lo_pos s.a_pos, s.low, s.high⟩

/-- **The local curve.** -/
theorem local_curve (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hn : 0 < n) (hG : 0 < G)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : GridFit f X G B) (hs : GridSeq B G m k) {i j : ℕ}
    (hij : i < j) (hj : j ≤ m) (hu : u ≤ (k i:ℝ)/G) (hv : (k j:ℝ)/G ≤ v) {C : Bins}
    (hC : Patch (OnGrid G) ((k i:ℝ)/G) ((k j:ℝ)/G) C) (hE : n*lossOf f X C ≤ E) :
    ∃ w : ℝ → ℝ, HasEnergyOn w 0 1 (E/(lo*a)) ∧ ∀ q, i ≤ q → q ≤ j → q < m →
      √(n:ℝ)*w (gridTime f G (k q)) =
        before (times f X) (gridTime f G (k q)) - n*gridTime f G (k q) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hla : 0 < lo*a := mul_pos s.lo_pos s.a_pos
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by positivity
  have hTn : (n:ℝ) = T^3 := by
    simp only [T]; rw [← rpow_natCast, ← rpow_mul hn'.le]; norm_num
  have hkm {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ m) : k p ≤ k q := hs.le_of_le hpq hq
  have hlt : (k i:ℝ)/G < (k j:ℝ)/G := by
    refine div_lt_div_of_pos_right (Nat.cast_lt.mpr ?_) hG'
    exact (hs.lt i (by omega)).trans_le (hkm hij hj)
  set x := (k i:ℝ)/G
  set y := (k j:ℝ)/G
  have hx0 : 0 ≤ x := s.left.trans hu
  have hy1 : y ≤ 1 := hv.trans s.right
  have h1 := s.spot.curve_energy (X := X) hf hT hTn hB.1 hu hlt.le hv
  have h2 := hB.1.inside_lossOf hf.cont X hx0 hlt hy1 (seq_knot hs hB.1 hG (by omega))
    (seq_knot hs hB.1 hG hj)
  have h3 := fit_replace hB hf.cont hx0 hlt hy1 (seq_knot hs hB.1 hG (by omega))
    (seq_knot hs hB.1 hG hj) hC
  rw [← h2] at h1
  have hF : T*prim f x ≤ T*prim f y := mul_le_mul_of_nonneg_left (hf.mono hlt.le) hT.le
  have h4 := energy_clamp h1 hF 0 (0+T)
  have h5 := energy_mono (h4.rescale hT 0) (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h3 hn'.le).trans hE) hla.le)
  refine ⟨fun t => (clampTo (curve f X B T u v) (T*prim f x) (T*prim f y) (0+T*t) - 0)/√T,
    h5, fun q hq1 hq2 hqm => ?_⟩
  · set z := (k q:ℝ)/G
    have hxz : x ≤ z := grid_le G (hkm hq1 (by omega))
    have hzy : z ≤ y := grid_le G (hkm hq2 hj)
    have hz : z ∈ Icc u v := ⟨hu.trans hxz, hzy.trans hv⟩
    have hzT : max (T*prim f x) (min (0+T*prim f z) (T*prim f y)) = T*prim f z := by
      rw [zero_add, min_eq_left (mul_le_mul_of_nonneg_left (hf.mono hzy) hT.le),
        max_eq_right (mul_le_mul_of_nonneg_left (hf.mono hxz) hT.le)]
    have hsf : √(n:ℝ) = T*√T := by
      rw [hTn, show T^3 = T^2*T by ring, sqrt_mul (sq_nonneg _), sqrt_sq hT.le]
    have he := hs.mem q hqm
    change √(n:ℝ)*((clampTo _ _ _ (0+T*prim f z) - 0)/√T) =
      before (times f X) (prim f z) - n*prim f z
    unfold clampTo
    rw [hzT, before_time hf X hn (s.spot.fpos hz), s.spot.curve_eq hf hT hz,
      hB.1.integral_eq_fittedCDF (fun i => (hX i).1.le) he ⟨le_rfl, (hB.1.proper _ he).2.1.le⟩,
      fittedCDF, sub_self, zero_mul, add_zero, hsf]
    have : √T ≠ 0 := (sqrt_pos.mpr hT).ne'
    field_simp
    rw [hTn]; ring

end OracleCount.GridH1

module

public import H1Counts.Force
public import Count.PhysicalCross

/-! A cheap competitor between two knots, and the energy of the fitted curve in
probability time. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l r x y T c lo hi A B u v ρ W γ : ℝ} {P : Bins}

private theorem cell_cost (hT : 0 < T) (hn : (n:ℝ) = T^3) (hlr : l < r) {δ : ℝ} (hδ : 0 < δ)
    (hw : δ ≤ T*(r-l)) (h1 : |discr f X T l - c| ≤ γ) (h2 : |discr f X T r - c| ≤ γ) :
    (n:ℝ)*(massErr f X l r^2/(r-l)) ≤ 4*γ^2/δ := by
  have hw0 := sub_pos.mpr hlr
  have h3 : |T^2*massErr f X l r| ≤ 2*γ := by
    rw [discr_mass hlr.le]
    have := abs_sub (discr f X T r - c) (discr f X T l - c)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have h4 : (T^2*massErr f X l r)^2 ≤ (2*γ)^2 := by rw [← sq_abs]; gcongr
  have h5 : (n:ℝ)*(massErr f X l r^2/(r-l)) = (T^2*massErr f X l r)^2/(T*(r-l)) := by
    rw [hn]; field_simp
  rw [h5]
  calc _ ≤ (2*γ)^2/(T*(r-l)) := by gcongr
    _ ≤ (2*γ)^2/δ := by gcongr
    _ = _ := by ring

/-- Bins of scaled width about ρ on a flat stretch. -/
theorem Dens.flat_patch (h : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hρ : 0 < ρ)
    (hlo : ρ ≤ T*(v-u)) (hhi : T*(v-u) ≤ W) (hz : ∀ x ∈ Icc u v, |discr f X T x - c| ≤ γ) :
    ∃ C, Patch (fun _ => True) u v C ∧
      (n:ℝ)*lossOf f X C ≤ ρ^2*(T*∫ x in u..v, g x ^ 2) + 16*W*γ^2/ρ^2 := by
  have huv : 0 < v-u := pos_of_mul_pos_right (hρ.trans_le hlo) hT.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌈T*(v-u)/ρ⌉₊ = N+1 := Nat.exists_eq_succ_of_ne_zero
    (Nat.ceil_pos.mpr (by positivity)).ne'
  have hq1 : 1 ≤ T*(v-u)/ρ := (one_le_div hρ).mpr hlo
  have c1 : T*(v-u)/ρ ≤ (N+1:ℕ) := hN ▸ Nat.le_ceil _
  have c2 : ((N+1:ℕ):ℝ) ≤ 2*(T*(v-u)/ρ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ T*(v-u)/ρ by positivity)
    rw [hN] at this; linarith
  let w := (v-u)/(N+1:ℕ)
  have hN0 : (0:ℝ) < (N+1:ℕ) := by positivity
  have hw : 0 < w := by positivity
  have e : u+(N+1:ℕ)*w = v := by unfold w; field_simp; ring
  have w1 : T*w ≤ ρ := by
    rw [div_le_iff₀ hρ] at c1
    unfold w; rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
  have w2 : ρ/2 ≤ T*w := by
    rw [← mul_div_assoc, le_div_iff₀ hρ] at c2
    unfold w; rw [← mul_div_assoc, le_div_iff₀ hN0]; linarith
  obtain ⟨C, hC, -, hl⟩ := h.equal_patch X u hw N
  rw [e] at hC hl
  refine ⟨C, hC, ?_⟩
  have hI : 0 ≤ ∫ x in u..v, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  have hterm : ∀ i ∈ Finset.range (N+1),
      (n:ℝ)*(massErr f X (u+i*w) (u+(i+1:ℕ)*w)^2/w) ≤ 8*γ^2/ρ := by
    intro i hi
    have hi1 : ((i+1:ℕ):ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Finset.mem_range.mp hi
    have g1 : u+(i+1:ℕ)*w ≤ v := by
      rw [← e]; have := mul_le_mul_of_nonneg_right hi1 hw.le; linarith
    have g2 : (u+(i+1:ℕ)*w)-(u+i*w) = w := by push_cast; ring
    have g3 : 0 ≤ (i:ℝ)*w := by positivity
    have := cell_cost (X := X) (f := f) (c := c) (γ := γ) hT hn
      (show u+i*w < u+(i+1:ℕ)*w by linarith) (half_pos hρ) (by rw [g2]; exact w2)
      (hz _ ⟨by linarith, by linarith⟩) (hz _ ⟨by linarith, g1⟩)
    rw [g2] at this
    exact this.trans_eq (by field_simp; ring)
  have h1 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_add, Finset.mul_sum] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · have : (n:ℝ)*(w^2*∫ x in u..v, g x ^ 2) = (T*w)^2*(T*∫ x in u..v, g x ^ 2) := by rw [hn]; ring
    rw [this]; gcongr
  · refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ ≤ 2*(W/ρ)*(8*γ^2/ρ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact c2.trans (by gcongr)
      _ = _ := by ring

theorem Dens.competitor (h : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hρ : 0 < ρ)
    {k₁ x₁ x₂ k₂ m₀ m₁ : ℝ} (hm : 0 < m₀)
    (h1 : ρ ≤ T*(x₁-k₁)) (h1' : T*(x₁-k₁) ≤ W) (h2 : ρ ≤ T*(k₂-x₂)) (h2' : T*(k₂-x₂) ≤ W)
    (h3 : m₀ ≤ T*(x₂-x₁)) (h3' : T*(x₂-x₁) ≤ m₁)
    (hz : ∀ x ∈ Icc k₁ x₁ ∪ Icc x₂ k₂, |discr f X T x - c| ≤ γ) :
    ∃ C, Patch (fun _ => True) k₁ k₂ C ∧ (n:ℝ)*lossOf f X C ≤
      (ρ^2+m₁^2)*(T*∫ x in k₁..k₂, g x ^ 2) + 32*W*γ^2/ρ^2 + 4*γ^2/m₀ := by
  have o1 : 0 < x₁-k₁ := pos_of_mul_pos_right (hρ.trans_le h1) hT.le
  have o2 : 0 < k₂-x₂ := pos_of_mul_pos_right (hρ.trans_le h2) hT.le
  have o3 : 0 < x₂-x₁ := pos_of_mul_pos_right (hm.trans_le h3) hT.le
  obtain ⟨C₁, hC₁, b₁⟩ := h.flat_patch hT hn hρ h1 h1' (fun x hx => hz x (.inl hx))
  obtain ⟨C₂, hC₂, b₂⟩ := h.flat_patch hT hn hρ h2 h2' (fun x hx => hz x (.inr hx))
  have hs := Patch.singleton (allowed := fun _ => True) (show x₁ < x₂ by linarith) trivial trivial
  have ha := hC₁.append hs (by linarith) (by linarith)
  refine ⟨_, ha.append hC₂ (by linarith) (by linarith), ?_⟩
  rw [ha.lossOf_append hC₂, hC₁.lossOf_append hs,
    show lossOf f X {(x₁,x₂)} = binLossOf f X x₁ x₂ by simp [lossOf]]
  have hb := mul_le_mul_of_nonneg_left (h.loss_le (X := X) (show x₁ < x₂ by linarith))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_add] at hb
  have hc := cell_cost (X := X) (f := f) (c := c) (γ := γ) hT hn (show x₁ < x₂ by linarith) hm h3
    (hz _ (.inl ⟨by linarith, le_rfl⟩)) (hz _ (.inr ⟨le_rfl, by linarith⟩))
  have i1 : 0 ≤ T*∫ x in k₁..x₁, g x ^ 2 := mul_nonneg hT.le
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _)
  have i2 : 0 ≤ T*∫ x in x₁..x₂, g x ^ 2 := mul_nonneg hT.le
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _)
  have i3 : 0 ≤ T*∫ x in x₂..k₂, g x ^ 2 := mul_nonneg hT.le
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _)
  have hd : (n:ℝ)*((x₂-x₁)^2*∫ x in x₁..x₂, g x ^ 2) ≤ m₁^2*(T*∫ x in x₁..x₂, g x ^ 2) := by
    have : (n:ℝ)*((x₂-x₁)^2*∫ x in x₁..x₂, g x ^ 2) =
      (T*(x₂-x₁))^2*(T*∫ x in x₁..x₂, g x ^ 2) := by rw [hn]; ring
    rw [this]
    have := pow_le_pow_left₀ (by positivity) h3' 2
    gcongr
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.sq k₁ x₂) (h.sq x₂ k₂),
    ← intervalIntegral.integral_add_adjacent_intervals (h.sq k₁ x₁) (h.sq x₁ x₂)]
  have e : 32*W*γ^2/ρ^2 = 16*W*γ^2/ρ^2+16*W*γ^2/ρ^2 := by ring
  have j1 := mul_nonneg (sq_nonneg m₁) i1
  have j2 := mul_nonneg (sq_nonneg m₁) i3
  have j3 := mul_nonneg (sq_nonneg ρ) i2
  rw [e]; linarith

/-! ### The fitted curve -/

def curve (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (T A B t : ℝ) : ℝ :=
  let x := Function.invFunOn (fun z => T * prim f z) (Icc A B) t
  T^2*((∫ z in (0:ℝ)..x, histogram X P z) - prim f x)

theorem Spot.time_strict (s : Spot f lo hi A B) (h : Dens f g) (hT : 0 < T) :
    StrictMonoOn (fun z => T * prim f z) (Icc A B) := fun _ hx _ _ hxy =>
  mul_lt_mul_of_pos_left (h.prim_lt hxy (.inl (s.fpos hx))) hT

theorem Spot.curve_eq (s : Spot f lo hi A B) (h : Dens f g) (hT : 0 < T) (hx : x ∈ Icc A B) :
    curve f X P T A B (T*prim f x) = T^2*((∫ z in (0:ℝ)..x, histogram X P z) - prim f x) := by
  have := (s.time_strict h hT).injOn.leftInvOn_invFunOn hx
  unfold curve; simp only [this]

theorem Spot.curve_energy {allowed : ℝ → Prop} (s : Spot f lo hi A B) (h : Dens f g) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hP : PartitionOn allowed P) (hl : A ≤ l) (hlr : l ≤ r) (hr : r ≤ B) :
    HasEnergyOn (curve f X P T A B) (T*prim f l) (T*prim f r)
      ((n:ℝ)*(∫ z in l..r, (histogram X P z - f z)^2)/lo) := by
  have hlo := s.pos
  have hJ : 0 ≤ ∫ z in l..r, (histogram X P z - f z)^2 :=
    intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _
  refine ⟨by positivity, ?_⟩
  intro ι _ p q hd
  have hm := s.time_strict h hT
  have ho (i : ι) : ∃ x ∈ Icc l r, T*prim f x = p i :=
    time_onto h.cont hlr ⟨hd.left i, (hd.lt i).le.trans (hd.right i)⟩
  have ho' (i : ι) : ∃ x ∈ Icc l r, T*prim f x = q i :=
    time_onto h.cont hlr ⟨(hd.left i).trans (hd.lt i).le, hd.right i⟩
  choose a ha hap using ho
  choose b hb hbq using ho'
  have hsub : Icc l r ⊆ Icc A B := Icc_subset_Icc hl hr
  have hd' : DisjointIntervals l r a b := by
    refine ⟨fun i => (ha i).1, fun i => ?_, fun i => (hb i).2, fun i j hij => ?_⟩
    · refine (hm.lt_iff_lt (hsub (ha i)) (hsub (hb i))).mp ?_
      simp only [hap, hbq]; exact hd.lt i
    · refine (hd.sep hij).imp (fun h => ?_) fun h => ?_
      · refine (hm.le_iff_le (hsub (hb i)) (hsub (ha j))).mp ?_
        simp only [hap, hbq]; exact h
      · refine (hm.le_iff_le (hsub (hb j)) (hsub (ha i))).mp ?_
        simp only [hap, hbq]; exact h
  have hli : IntervalIntegrable (fun z => (histogram X P z - f z)^2) volume l r :=
    restrict_interval (hP.integrate X (fun c z => (c - f z) ^ 2)
      (by intro c; have := h.cont; fun_prop)).1 (s.left.trans hl) hlr (hr.trans s.right)
  have hhi : IntervalIntegrable (fun z => histogram X P z - f z) volume 0 1 :=
    (hP.histogram_integrable X).sub (h.cont.intervalIntegrable _ _)
  have hsum := hd'.sum_integral_le hlr hli (fun _ => sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (n:ℝ)/lo by positivity)
  rw [Finset.mul_sum] at h1
  refine (Finset.sum_le_sum fun i _ => ?_).trans (h1.trans_eq (by ring))
  have ha0 : 0 ≤ a i := s.left.trans (hl.trans (ha i).1)
  have hb1 : b i ≤ 1 := (hb i).2.trans (hr.trans s.right)
  have hab := hd'.lt i
  rw [← hap, ← hbq, s.curve_eq h hT (hsub (ha i)), s.curve_eq h hT (hsub (hb i))]
  have ei : (∫ z in (0:ℝ)..b i, histogram X P z) - (∫ z in (0:ℝ)..a i, histogram X P z) =
      ∫ z in a i..b i, histogram X P z :=
    intervalIntegral.integral_interval_sub_left
      (restrict_interval (hP.histogram_integrable X) le_rfl (ha0.trans hab.le) hb1)
      (restrict_interval (hP.histogram_integrable X) le_rfl ha0 (hab.le.trans hb1))
  have e2 : T^2*((∫ z in (0:ℝ)..b i, histogram X P z) - prim f (b i)) -
      T^2*((∫ z in (0:ℝ)..a i, histogram X P z) - prim f (a i)) =
      T^2*∫ z in a i..b i, (histogram X P z - f z) := by
    rw [intervalIntegral.integral_sub (restrict_interval (hP.histogram_integrable X) ha0 hab.le hb1)
      (h.cont.intervalIntegrable _ _), ← ei, ← prim_sub h.cont]; ring
  rw [e2]
  have ht := (s.time h.cont hT.le (hl.trans (ha i).1) hab.le ((hb i).2.trans hr)).1
  have hw := sub_pos.mpr hab
  have hc := integral_cauchy hab (restrict_interval hhi ha0 hab.le hb1)
    (restrict_interval hli (ha i).1 hab.le (hb i).2)
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ht).trans ?_
  rw [div_le_iff₀ (by positivity), hn]
  calc _ = T^4*(∫ z in a i..b i, (histogram X P z - f z))^2 := by ring
    _ ≤ T^4*((b i-a i)*∫ z in a i..b i, (histogram X P z - f z)^2) := by gcongr
    _ = _ := by field_simp

end OracleCount

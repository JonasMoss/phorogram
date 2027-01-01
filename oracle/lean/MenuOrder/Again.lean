import MenuOrder.Swap

/-! # The chance of a late level for the new points -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {a b c d i j k R₀ : ℕ} {X : Fin n → ℝ}

/-- The number of indices with a point in a set. -/
def idx (X : Fin n → ℝ) (U : Set ℝ) : Finset (Fin n) := Finset.univ.filter fun p => X p ∈ U

theorem idx_card (X : Fin n → ℝ) (N a b : ℕ) : ((idx X (Ico (gp N a) (gp N b))).card : ℝ) = cnt X N a b := by
  unfold cnt idx; simp [indicator, Finset.sum_boole]

theorem cnt_new {Z : Fin n → ℝ} {Θ : Type*} {Y : Fin n → Θ} {U : Set ℝ} {D : Set Θ}
    (h : ∀ p, Z p ∈ Ico (gp N a) (gp N b) ↔ X p ∈ U ∧ Y p ∈ D) :
    cnt Z N a b = ∑ p ∈ idx X U, D.indicator (fun _ => (1:ℝ)) (Y p) := by
  unfold cnt idx
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hx : X p ∈ U
  · rw [ite_eq_left hx]
    by_cases hy : Y p ∈ D
    · rw [indicator_of_mem hy, indicator_of_mem ((h p).2 ⟨hx, hy⟩)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun e => hy ((h p).1 e).2]
  · rw [ite_eq_right hx, indicator_of_notMem fun e => hx ((h p).1 e).1]

namespace Spot
set_option linter.unusedSectionVars false
variable (s : Spot f f' n N R₀ k i j) (hl : Even f N (k - rad R₀ i) k i) (hr : Even f N k (k + rad R₀ j) j)
include s

theorem llen : ((k:ℝ) - ((k - rad R₀ i : ℕ):ℝ)) = rad R₀ i := by rw [Nat.cast_sub s.left]; ring
theorem rlen : (((k + rad R₀ j : ℕ):ℝ) - k) = rad R₀ j := by push_cast; ring
theorem rpos (i : ℕ) : (0:ℝ) < rad R₀ i := by exact_mod_cast rad_pos s.odd i

include hl in
theorem lne : densLaw f (lcell N R₀ k i) ≠ 0 := fun h => by
  have := rad_pos s.odd i; have := s.left; have := s.right
  have h1 := (share s.dens s.N0 hl (a := k) (b := k) (by omega) (by omega) (by omega) le_rfl le_rfl).1
  rw [measureReal_def] at h1; unfold lcell at h; rw [h] at h1; simp at h1

include hr in
theorem rne : densLaw f (rcell N R₀ k j) ≠ 0 := fun h => by
  have := rad_pos s.odd j; have := s.right
  have h1 := (share s.dens s.N0 hr (a := k) (b := k) (by omega) (by omega) le_rfl le_rfl (by omega)).1
  rw [measureReal_def] at h1; unfold rcell at h; rw [h] at h1; simp at h1

/-- The mean number of new points on some cells of a block. -/
theorem new_mean {l r m : ℕ} (h : Even f N l r m) (hlr : l < r) (hrN : r ≤ N) (hla : l ≤ a) (hab : a ≤ b)
    (hbr : b ≤ r) (hc : Calm f' X N l r m) :
    (idx X (Ico (gp N l) (gp N r))).card * ((densLaw f)[|Ico (gp N l) (gp N r)]).real (Ico (gp N a) (gp N b)) ≤
      (1 + eta m) * lim f' m * (((b:ℝ) - a) / ((N:ℝ)/n)) := by
  have hL := len_pos hlr
  have h1 := cond_share s.dens s.N0 h hlr hrN hla hab hbr
  have h2 := calm_cnt s.n0 s.N0 hc
  rw [← idx_card] at h2
  have hP := s.P0
  rw [← le_div_iff₀ hL] at h1
  refine (mul_le_mul h2 h1 measureReal_nonneg ((Nat.cast_nonneg _).trans h2)).trans (le_of_eq ?_)
  field_simp

theorem cell_mean {l r m : ℕ} (h : Even f N l r m) (hlr : l < r) (hrN : r ≤ N) (hla : l ≤ a)
    (hbr : a + 1 ≤ r) (hc : Calm f' X N l r m) :
    (idx X (Ico (gp N l) (gp N r))).card * ((densLaw f)[|Ico (gp N l) (gp N r)]).real (Ico (gp N a) (gp N (a+1))) ≤
      203 * top f' / ((N:ℝ)/n) := by
  refine (s.new_mean h hlr hrN hla a.le_succ hbr hc).trans ?_
  have h1 := lim_le f' m
  have h2 := eta_le m
  have h3 := top_ge f'
  have h4 := eta_pos m
  have h5 := lim_ge f' m
  have hP := s.P0
  have e : ((a+1:ℕ):ℝ) - a = 1 := by push_cast; ring
  rw [e, mul_div_assoc', mul_one]
  refine div_le_div_of_nonneg_right ?_ hP.le
  nlinarith

include hl hr

/-- **New points: late levels are rare.** -/
theorem late_new (hcl : Calm f' X N (k - rad R₀ i) k i) (hcr : Calm f' X N k (k + rad R₀ j) j) :
    (newPi (densLaw f) (lcell N R₀ k i) (rcell N R₀ k j) n).real
      {Y | Late f' R₀ k i j N (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y)} ≤
    (203 * top f' / ((N:ℝ)/n)) * (203 * top f' / ((N:ℝ)/n)) * dec (max i j) := by
  have hprob := s.dens.prob
  have p1 := cond_isProbabilityMeasure (s.lne hl)
  have p2 := cond_isProbabilityMeasure (s.rne hr)
  set U := lcell N R₀ k i with hU
  set V := rcell N R₀ k j with hV
  have : IsProbabilityMeasure (newLaw (densLaw f) U V) := by unfold newLaw; infer_instance
  have : IsProbabilityMeasure (newPi (densLaw f) U V n) := by unfold newPi; infer_instance
  have hd : Disjoint U V := cells_disjoint N R₀ k i j
  have hi0 := rad_pos s.odd i
  have hj0 := rad_pos s.odd j
  have hi1 := s.left
  have hj1 := s.right
  have mU : ∀ J, MeasurableSet J → (newLaw (densLaw f) U V).real (J ×ˢ univ) = ((densLaw f)[|U]).real J :=
    fun J _ => by rw [newLaw, measureReal_prod_prod, probReal_univ, mul_one]
  have mV : ∀ J, MeasurableSet J → (newLaw (densLaw f) U V).real (univ ×ˢ J) = ((densLaw f)[|V]).real J :=
    fun J _ => by rw [newLaw, measureReal_prod_prod, probReal_univ, one_mul]
  have c1 := s.cell_mean (a := k-1) hl (by omega) (by omega) (by omega) (by omega) hcl
  have c2 := s.cell_mean (a := k) hr (by omega) (by omega) le_rfl (by omega) hcr
  have main (m : ℕ) (J : Finset (Fin n)) (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) (y : ℝ)
      (hy : 0 < m → 9^(m-1) ≤ 27 * top f' * y)
      (hJ : 0 < m → J.card * (newLaw (densLaw f) U V).real D ≤ (1 + eta m) * lim f' m * y)
      (hc : ∀ Y : Fin n → ℝ × ℝ, (∀ p, Y p ∈ U ×ˢ V) → Late f' R₀ k i j N (redraw U V X Y) → 0 < m →
        lim f' (m-1) * y ≤ ∑ p ∈ J, D.indicator (fun _ => (1:ℝ)) (Y p)) :
      (newPi (densLaw f) U V n).real {Y | Late f' R₀ k i j N (redraw U V X Y)} ≤
        (203 * top f' / ((N:ℝ)/n)) * (203 * top f' / ((N:ℝ)/n)) * dec m := by
    have h := pair_dec (f' := f') (ρ := newLaw (densLaw f) U V) (idx X U) (idx X V) J
      (E₁ := Ico (gp N (k-1)) (gp N (k-1+1)) ×ˢ univ) (E₂ := univ ×ˢ Ico (gp N k) (gp N (k+1)))
      (D := D) (p₁ := 203 * top f' / ((N:ℝ)/n)) (p₂ := 203 * top f' / ((N:ℝ)/n))
      (measurableSet_Ico.prod MeasurableSet.univ) (MeasurableSet.univ.prod measurableSet_Ico) hD
      (fun p h1 h2 => absurd (Finset.mem_filter.1 h2).2
        (disjoint_left.1 hd (Finset.mem_filter.1 h1).2))
      (by rw [mU _ measurableSet_Ico]; exact c1) (by rw [mV _ measurableSet_Ico]; exact c2) m hy hJ
    refine le_trans (real_mono_ae ?_) h
    filter_upwards [new_inside measurableSet_Ico measurableSet_Ico (s.lne hl) (s.rne hr) n] with Y hY hZ
    obtain ⟨p, hp⟩ := hZ.1.2.1
    obtain ⟨q, hq⟩ := hZ.1.2.2
    have hs1 : Ico (gp N (k-1)) (gp N (k-1+1)) ⊆ U :=
      Ico_subset_Ico (gp_mono N (by omega)) (gp_mono N (by omega))
    have hs2 : Ico (gp N k) (gp N (k+1)) ⊆ V := Ico_subset_Ico le_rfl (gp_mono N (by omega))
    rw [redraw_left hd hY hs1] at hp
    rw [redraw_right hd hY hs2] at hq
    exact ⟨⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1⟩, hp.2, mem_univ _⟩,
      ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.1⟩, mem_univ _, hq.2⟩, hc Y hY hZ⟩
  rcases le_total i j with h | h
  · rw [max_eq_right h]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact main j ∅ ∅ MeasurableSet.empty 0 (fun h => by omega) (fun h => by omega)
        fun _ _ _ h => by omega
    · have h2 := rad_mono R₀ (Nat.sub_le j 1)
      have e : ((k + rad R₀ (j-1) : ℕ):ℝ) - k = rad R₀ (j-1) := by push_cast; ring
      refine main j (idx X V) (univ ×ˢ Ico (gp N k) (gp N (k + rad R₀ (j-1))))
        (MeasurableSet.univ.prod measurableSet_Ico) _ (fun _ => s.size j) (fun _ => ?_)
        fun Y hY hZ hj => ?_
      · rw [mV _ measurableSet_Ico, ← e]
        exact s.new_mean hr (by omega) hj1 le_rfl (by omega) (by omega) hcr
      · rw [← cnt_new (N := N) (a := k) (b := k + rad R₀ (j-1)) (X := X) (Z := redraw U V X Y) fun p => (redraw_right hd hY
          (Ico_subset_Ico le_rfl (gp_mono N (by omega))) p).trans (by simp), ← e]
        exact not_calm s.n0 s.N0 (hZ.2.2.2.2 _ (by omega))
  · rw [max_eq_left h]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact main i ∅ ∅ MeasurableSet.empty 0 (fun h => by omega) (fun h => by omega)
        fun _ _ _ h => by omega
    · have h2 := rad_mono R₀ (Nat.sub_le i 1)
      have e : (k:ℝ) - ((k - rad R₀ (i-1) : ℕ):ℝ) = rad R₀ (i-1) := by
        rw [Nat.cast_sub (by omega)]; ring
      refine main i (idx X U) (Ico (gp N (k - rad R₀ (i-1))) (gp N k) ×ˢ univ)
        (measurableSet_Ico.prod MeasurableSet.univ) _ (fun _ => s.size i) (fun _ => ?_)
        fun Y hY hZ hj => ?_
      · rw [mU _ measurableSet_Ico, ← e]
        exact s.new_mean hl (by omega) (by omega) (by omega) (by omega) le_rfl hcl
      · rw [← cnt_new (N := N) (a := k - rad R₀ (i-1)) (b := k) (X := X) (Z := redraw U V X Y) fun p => (redraw_left hd hY
          (Ico_subset_Ico (gp_mono N (by omega)) le_rfl) p).trans (by simp), ← e]
        exact not_calm s.n0 s.N0 (hZ.2.1.2.2 _ (by omega))

/-- **New points: often neither k nor an end of the block is flagged.** -/
theorem flag_new (hP : 1218 * top f' ≤ (N:ℝ)/n) (hcl : Calm f' X N (k - rad R₀ i) k i)
    (hcr : Calm f' X N k (k + rad R₀ j) j) :
    1/2 ≤ (newPi (densLaw f) (lcell N R₀ k i) (rcell N R₀ k j) n).real
      {Y | ¬ Flag (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y) N k ∧
        ¬ Flag (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y) N (k - rad R₀ i) ∧
        ¬ Flag (redraw (lcell N R₀ k i) (rcell N R₀ k j) X Y) N (k + rad R₀ j)} := by
  have hprob := s.dens.prob
  have p1 := cond_isProbabilityMeasure (s.lne hl)
  have p2 := cond_isProbabilityMeasure (s.rne hr)
  set U := lcell N R₀ k i with hU
  set V := rcell N R₀ k j with hV
  have : IsProbabilityMeasure (newLaw (densLaw f) U V) := by unfold newLaw; infer_instance
  have : IsProbabilityMeasure (newPi (densLaw f) U V n) := by unfold newPi; infer_instance
  have hd : Disjoint U V := cells_disjoint N R₀ k i j
  have hi0 := rad_pos s.odd i
  have hj0 := rad_pos s.odd j
  have hi1 := s.left
  have hj1 := s.right
  have c1 := s.cell_mean (a := k-1) hl (by omega) (by omega) (by omega) (by omega) hcl
  have c2 := s.cell_mean (a := k - rad R₀ i) hl (by omega) (by omega) le_rfl (by omega) hcl
  have c3 := s.cell_mean (a := k + rad R₀ j - 1) hr (by omega) (by omega) (by omega) (by omega) hcr
  have h2 : 203 * top f' / ((N:ℝ)/n) ≤ 1/6 := by rw [div_le_iff₀ s.P0]; linarith
  let B (W : Set ℝ) (E : Set (ℝ × ℝ)) : Set (Fin n → ℝ × ℝ) := {Y | ∃ p ∈ idx X W, Y p ∈ E}
  have hBm (W : Set ℝ) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) : MeasurableSet (B W E) := by
    have : B W E = ⋃ p ∈ idx X W, (fun Y => Y p) ⁻¹' E := by ext Y; simp [B]
    rw [this]; exact Finset.measurableSet_biUnion _ fun i _ => measurable_pi_apply i hE
  let E₁ : Set (ℝ × ℝ) := Ico (gp N (k-1)) (gp N (k-1+1)) ×ˢ univ
  let E₂ : Set (ℝ × ℝ) := Ico (gp N (k - rad R₀ i)) (gp N (k - rad R₀ i+1)) ×ˢ univ
  let E₃ : Set (ℝ × ℝ) := univ ×ˢ Ico (gp N (k + rad R₀ j - 1)) (gp N (k + rad R₀ j - 1 + 1))
  have m1 : MeasurableSet E₁ := measurableSet_Ico.prod MeasurableSet.univ
  have m2 : MeasurableSet E₂ := measurableSet_Ico.prod MeasurableSet.univ
  have m3 : MeasurableSet E₃ := MeasurableSet.univ.prod measurableSet_Ico
  have e1 : (newLaw (densLaw f) U V).real E₁ = ((densLaw f)[|U]).real (Ico (gp N (k-1)) (gp N (k-1+1))) := by
    simp only [E₁]; rw [newLaw, measureReal_prod_prod, probReal_univ, mul_one]
  have e2 : (newLaw (densLaw f) U V).real E₂ =
      ((densLaw f)[|U]).real (Ico (gp N (k - rad R₀ i)) (gp N (k - rad R₀ i+1))) := by
    simp only [E₂]; rw [newLaw, measureReal_prod_prod, probReal_univ, mul_one]
  have e3 : (newLaw (densLaw f) U V).real E₃ =
      ((densLaw f)[|V]).real (Ico (gp N (k + rad R₀ j - 1)) (gp N (k + rad R₀ j - 1 + 1))) := by
    simp only [E₃]; rw [newLaw, measureReal_prod_prod, probReal_univ, one_mul]
  have q1 := one_prob (ρ := newLaw (densLaw f) U V) (idx X U) m1
  have q2 := one_prob (ρ := newLaw (densLaw f) U V) (idx X U) m2
  have q3 := one_prob (ρ := newLaw (densLaw f) U V) (idx X V) m3
  rw [e1] at q1; rw [e2] at q2; rw [e3] at q3
  have hBm' := (hBm U m1).union ((hBm U m2).union (hBm V m3))
  have h3 := probReal_compl_eq_one_sub (μ := newPi (densLaw f) U V n) hBm'
  have h4 : (newPi (densLaw f) U V n).real (B U E₁ ∪ (B U E₂ ∪ B V E₃)) ≤ 1/2 := by
    have a1 := measureReal_union_le (μ := newPi (densLaw f) U V n) (B U E₁) (B U E₂ ∪ B V E₃)
    have a2 := measureReal_union_le (μ := newPi (densLaw f) U V n) (B U E₂) (B V E₃)
    have b1 : (newPi (densLaw f) U V n).real (B U E₁) ≤ 1/6 := q1.trans (c1.trans h2)
    have b2 : (newPi (densLaw f) U V n).real (B U E₂) ≤ 1/6 := q2.trans (c2.trans h2)
    have b3 : (newPi (densLaw f) U V n).real (B V E₃) ≤ 1/6 := q3.trans (c3.trans h2)
    linarith
  have h5 : (newPi (densLaw f) U V n).real (B U E₁ ∪ (B U E₂ ∪ B V E₃))ᶜ ≤ (newPi (densLaw f) U V n).real
      {Y | ¬ Flag (redraw U V X Y) N k ∧ ¬ Flag (redraw U V X Y) N (k - rad R₀ i) ∧
        ¬ Flag (redraw U V X Y) N (k + rad R₀ j)} := by
    refine real_mono_ae ?_
    filter_upwards [new_inside measurableSet_Ico measurableSet_Ico (s.lne hl) (s.rne hr) n] with Y hY hZ
    refine ⟨fun hF => ?_, fun hF => ?_, fun hF => ?_⟩
    · obtain ⟨p, hp⟩ := hF.2.1
      have hs1 : Ico (gp N (k-1)) (gp N (k-1+1)) ⊆ U :=
        Ico_subset_Ico (gp_mono N (by omega)) (gp_mono N (by omega))
      rw [redraw_left hd hY hs1] at hp
      exact hZ (Or.inl ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1⟩, hp.2, mem_univ _⟩)
    · obtain ⟨p, hp⟩ := hF.2.2
      have hs1 : Ico (gp N (k - rad R₀ i)) (gp N (k - rad R₀ i+1)) ⊆ U :=
        Ico_subset_Ico (gp_mono N (by omega)) (gp_mono N (by omega))
      rw [redraw_left hd hY hs1] at hp
      exact hZ (Or.inr (Or.inl ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1⟩, hp.2, mem_univ _⟩))
    · obtain ⟨p, hp⟩ := hF.2.1
      have hs1 : Ico (gp N (k + rad R₀ j - 1)) (gp N (k + rad R₀ j - 1 + 1)) ⊆ V :=
        Ico_subset_Ico (gp_mono N (by omega)) (gp_mono N (by omega))
      rw [redraw_right hd hY hs1] at hp
      exact hZ (Or.inr (Or.inr ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1⟩, mem_univ _, hp.2⟩))
  linarith

end Spot

end OracleCount.MenuOrder

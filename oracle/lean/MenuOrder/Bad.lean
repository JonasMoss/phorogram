import MenuOrder.Levels

/-! # The bad points: irregular density, or very large noise -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {k m L p : ℕ} {A Λ : ℝ}

theorem cell2_pow (g : ℕ → ℝ) (k p : ℕ) :
    cell2 g k ^ p ≤ 2^(p-1) * (g (k-1) ^ (2*p) + g k ^ (2*p)) := by
  unfold cell2
  rw [pow_mul, pow_mul]
  exact add_pow_le (sq_nonneg _) (sq_nonneg _) p

theorem cell2_int (hD : Dens f f') (hn : 0 < n) (hk : k ∈ Finset.Ico 1 N) (p : ℕ) :
    Integrable (fun X => cell2 (noi f X N) k ^ p) (iidLaw (densLaw f) n) := by
  rw [Finset.mem_Ico] at hk
  have hz := noi_meas f n N
  have hc : Measurable fun g : ℕ → ℝ => cell2 g k ^ p := by unfold cell2; fun_prop
  refine (((cell_int hD hn (by omega) (show k-1 < N by omega) (2*p)).add
    (cell_int hD hn (by omega) hk.2 (2*p))).const_mul (2^(p-1))).mono' (hc.comp hz).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  have := cell2_nonneg (noi f X N) k
  rw [Real.norm_of_nonneg (by positivity)]
  exact cell2_pow _ _ _

theorem cell2_mean (hD : Dens f f') (hNn : (N:ℝ) ≤ wid σ * n) (hk : k ∈ Finset.Ico 1 N) (hp : p ≠ 0) :
    ∫ X, cell2 (noi f X N) k ^ p ∂iidLaw (densLaw f) n ≤ 2^(p-1) * (cmo f' σ p *
      (lev f n N (k-1) / nu n N) + cmo f' σ p * (lev f n N k / nu n N)) := by
  have hk' := Finset.mem_Ico.1 hk
  have hN : 0 < N := by omega
  have hn : 0 < n := pos_of_wid (by omega) hNn
  have i1 := cell_int hD hn hN (show k-1 < N by omega) (2*p)
  have i2 := cell_int hD hn hN hk'.2 (2*p)
  refine (integral_mono (cell2_int hD hn hk p) ((i1.add i2).const_mul (2^(p-1)))
    fun X => cell2_pow _ _ _).trans ?_
  rw [integral_const_mul, integral_add' i1 i2]
  exact mul_le_mul_of_nonneg_left (add_le_add (cell_pow_fine hD hN hNn (by omega) hp)
    (cell_pow_fine hD hN hNn hk'.2 hp)) (by positivity)

theorem lev_le (hD : Dens f f') (hn : 0 < n) {l : ℕ} (hl : l < N) :
    0 ≤ lev f n N l / nu n N ∧ lev f n N l / nu n N ≤ top f' := by
  rw [← cell_mean (nu_pos hn (by omega))]
  exact ⟨cmean_nonneg hD l.lt_succ_self, cmean_le hD (by omega) l.lt_succ_self hl⟩

theorem cell2_mean' (hD : Dens f f') (hNn : (N:ℝ) ≤ wid σ * n) (hk : k ∈ Finset.Ico 1 N) (hp : p ≠ 0) :
    ∫ X, cell2 (noi f X N) k ^ p ∂iidLaw (densLaw f) n ≤ 2^p * (cmo f' σ p * top f') := by
  have hk' := Finset.mem_Ico.1 hk
  have hn : 0 < n := pos_of_wid (by omega) hNn
  have hc := cmo_pos f' σ p
  refine (cell2_mean hD hNn hk hp).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (lev_le hD hn (show k-1 < N by omega)).2 hc.le
  have h2 := mul_le_mul_of_nonneg_left (lev_le hD hn hk'.2).2 hc.le
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [Nat.succ_sub_one, pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Both blocks are calm with large probability. -/
theorem calm_tail (hD : Dens f f') (hNn : (N:ℝ) ≤ wid σ * n) (hA : 1 ≤ A) (h1 : 16^L < k) (h2 : k + 16^L < N) :
    (iidLaw (densLaw f) n).real {X | noi f X N ∉ calmL A k L} ≤
      2*(cmo f' σ 16 * top f') * (1/2^(16*L))^2 := by
  have hprob := hD.prob
  have hN : 0 < N := (Nat.zero_le _).trans_lt h2
  have hn : 0 < n := pos_of_wid hN hNn
  have p1 : 0 < 16^L := by positivity
  have hc := cmo_pos f' σ 16
  have ht := top_ge f'
  have key {i j : ℕ} (hij : j = i + 16^L) (hj : j ≤ N) : (iidLaw (densLaw f) n).real
      {X | A*8^L ≤ |psum (noi f X N) j - psum (noi f X N) i|} ≤
      cmo f' σ 16 * top f' * (1/2^(16*L))^2 := by
    have h3 := noi_pow hD hN hNn (show i < j by omega) hj (p := 16) (by norm_num)
    have h4 := even_tail (x := A*8^L) (noi_int hD hn hN (show i ≤ j by omega) hj (2*16))
      (by positivity) h3
    refine h4.trans ?_
    have e1 : (j:ℝ) - i = 16^L := by rw [hij]; push_cast; ring
    have e2 : ((16:ℝ)^L)^16 = (2^L)^64 := by
      rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    have e3 : ((8:ℝ)^L)^(2*16) = (2^L)^96 := by
      rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    have e4 : (1/2^(16*L) : ℝ)^2 = 1/(2^L)^32 := by
      rw [div_pow, one_pow, ← pow_mul, ← pow_mul]; ring_nf
    rw [e1, e2, mul_pow A, e3, e4, div_le_iff₀ (by positivity)]
    have h5 : (1:ℝ) ≤ A^(2*16) := one_le_pow₀ hA
    have h6 : 0 ≤ cmo f' σ 16 * top f' * (2^L)^64 := by positivity
    calc _ ≤ cmo f' σ 16 * top f' * (2^L)^64 * A^(2*16) := le_mul_of_one_le_right h6 h5
      _ = _ := by field_simp
  have t1 := key (i := k-16^L) (j := k) (Nat.sub_add_cancel h1.le).symm (by omega)
  have t2 := key (i := k) (j := k+16^L) rfl h2.le
  refine (measureReal_mono (fun X hX => ?_)).trans ((measureReal_union_le _ _).trans
    ((add_le_add t1 t2).trans (by linarith)))
  have hX : noi f X N ∉ calmL A k L := hX
  simp only [calmL, calm, mem_ofPred_eq, not_and_or, not_le] at hX
  refine hX.imp (fun h => ?_) fun h => ?_
  · rw [lsum, ← psum_noi_sub _ _ (Nat.sub_le _ _)] at h; exact h.le
  · rw [rsum, ← psum_noi_sub _ _ (Nat.le_add_right _ _)] at h; exact h.le

/-- Constant for the bad points. -/
def cbd (f' : ℝ → ℝ) (σ : ℝ) : ℝ := (2^10 * cmo f' σ 10 + 2^4 * cmo f' σ 4 + 2 * cmo f' σ 16) * top f'

theorem cbd_pos (f' : ℝ → ℝ) (σ : ℝ) : 0 < cbd f' σ := by
  have := cmo_pos f' σ 10; have := cmo_pos f' σ 4; have := cmo_pos f' σ 16; have := top_ge f'
  unfold cbd; positivity

theorem bad_meas (A : ℝ) (Re : ℕ → Prop) (M k L : ℕ) : MeasurableSet (badL A Re M k L) := by
  have hc : Measurable fun g : ℕ → ℝ => cell2 g k := by unfold cell2; fun_prop
  have e : badL A Re M k L = {_g | ¬ Re k} ∪ ({g | 4^L ≤ cell2 g k} ∪
      ({_g | 16^L < k} ∩ ({_g | k + 16^L < M} ∩ (calmL A k L)ᶜ))) := rfl
  rw [e]
  exact (MeasurableSet.const _).union ((measurableSet_le measurable_const hc).union
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (calmL_measurable _ _ _).compl)))

/-- **One bad point.** -/
theorem bad_mean (hD : Dens f f') (hNn : (N:ℝ) ≤ wid σ * n) (hA : 1 ≤ A) (Re : ℕ → Prop)
    (hk : k ∈ Finset.Ico 1 N) :
    Integrable (fun X => (badL A Re N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N))
      (iidLaw (densLaw f) n) ∧
    ∫ X, (badL A Re N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N) ∂iidLaw (densLaw f) n ≤
      (if Re k then 0 else 2 * cmo f' σ 2 * ((lev f n N (k-1) + lev f n N k) / nu n N)) +
        cbd f' σ * (1/2^(16*L)) := by
  have hprob := hD.prob
  have hk' := Finset.mem_Ico.1 hk
  have hN : 0 < N := by omega
  have hn : 0 < n := pos_of_wid (by omega) hNn
  have hz := noi_meas f n N
  have hc : Measurable fun g : ℕ → ℝ => cell2 g k ^ 2 := by unfold cell2; fun_prop
  set P := iidLaw (densLaw f) n
  have i2 := cell2_int hD hn hk 2
  have i10 := cell2_int hD hn hk 10
  have i4 := cell2_int hD hn hk 4
  set s : ℝ := 1/2^(16*L) with hs
  have hs0 : 0 < s := by positivity
  let E : Set (Fin n → ℝ) := if 16^L < k ∧ k + 16^L < N then {X | noi f X N ∉ calmL A k L} else ∅
  have hE : MeasurableSet E := by
    simp only [E]; split_ifs
    · exact hz (calmL_measurable A k L).compl
    · exact MeasurableSet.empty
  have hEp : P.real E ≤ 2*(cmo f' σ 16 * top f') * s^2 := by
    simp only [E]; split_ifs with h
    · exact calm_tail hD hNn hA h.1 h.2
    · have := cmo_pos f' σ 16; have := top_ge f'
      rw [measureReal_empty]; positivity
  have iE : Integrable (E.indicator fun _ => (1:ℝ)) P := (integrable_const _).indicator hE
  let B (X : Fin n → ℝ) : ℝ := (if Re k then 0 else 1) * cell2 (noi f X N) k ^ 2 +
    (s * cell2 (noi f X N) k ^ 10 + (s * cell2 (noi f X N) k ^ 4 + s⁻¹ * E.indicator (fun _ => (1:ℝ)) X))
  have j3 : Integrable (fun X => s * cell2 (noi f X N) k ^ 4 + s⁻¹ * E.indicator (fun _ => (1:ℝ)) X) P :=
    (i4.const_mul s).add (iE.const_mul s⁻¹)
  have j2 : Integrable (fun X => s * cell2 (noi f X N) k ^ 10 +
      (s * cell2 (noi f X N) k ^ 4 + s⁻¹ * E.indicator (fun _ => (1:ℝ)) X)) P := (i10.const_mul s).add j3
  have hB : Integrable B P := (i2.const_mul (if Re k then (0:ℝ) else 1)).add j2
  have e4 : (4:ℝ)^L = 2^(2*L) := by rw [pow_mul]; norm_num
  have hle : ∀ X, (badL A Re N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N) ≤ B X := by
    intro X
    have h0 := cell2_nonneg (noi f X N) k
    set y := cell2 (noi f X N) k with hy
    have a1 : 0 ≤ (if Re k then (0:ℝ) else 1) * y^2 := by split_ifs <;> positivity
    have a2 : 0 ≤ s * y^10 := by positivity
    have a3 : 0 ≤ s * y^4 := by positivity
    have a4 : 0 ≤ s⁻¹ * E.indicator (fun _ => (1:ℝ)) X :=
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
    by_cases hb : noi f X N ∈ badL A Re N k L
    · rw [indicator_of_mem hb]
      change y^2 ≤ (if Re k then (0:ℝ) else 1) * y^2 + (s * y^10 + (s * y^4 + _))
      rcases hb with h | h | h
      · rw [ite_eq_right h] at a1 ⊢; linarith
      · have h : (4:ℝ)^L ≤ y := h
        have b1 := pow_le_pow_left₀ (by positivity) h 8
        have b2 : 1 ≤ s * y^8 := by
          rw [hs, one_div_mul_eq_div, one_le_div (by positivity)]
          refine le_trans (le_of_eq ?_) b1
          rw [e4, ← pow_mul]; ring_nf
        have b3 := mul_le_mul_of_nonneg_left b2 (sq_nonneg y)
        have : y^2 * (s*y^8) = s*y^10 := by ring
        linarith
      · have hX : X ∈ E := by simp only [E]; rw [ite_eq_left ⟨h.1, h.2.1⟩]; exact h.2.2
        rw [indicator_of_mem hX]
        have b1 : 0 ≤ s⁻¹ * (s*y^2 - 1)^2 := by positivity
        have b2 : s⁻¹ * (s*y^2 - 1)^2 = s*y^4 - 2*y^2 + s⁻¹ := by field_simp; ring
        have := sq_nonneg y
        linarith
    · rw [indicator_of_notMem hb]
      change 0 ≤ (if Re k then (0:ℝ) else 1) * y^2 + (s * y^10 + (s * y^4 + _))
      linarith
  have hi : Integrable (fun X => (badL A Re N k L).indicator (fun g => cell2 g k ^ 2) (noi f X N)) P := by
    refine hB.mono' ((hc.indicator (bad_meas A Re N k L)).comp hz).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => by positivity) _)]
    exact hle X
  refine ⟨hi, (integral_mono hi hB hle).trans ?_⟩
  have e : ∫ X, B X ∂P = (if Re k then 0 else 1) * ∫ X, cell2 (noi f X N) k ^ 2 ∂P +
      (s * ∫ X, cell2 (noi f X N) k ^ 10 ∂P + (s * ∫ X, cell2 (noi f X N) k ^ 4 ∂P +
        s⁻¹ * P.real E)) := by
    simp only [B]
    rw [integral_add (i2.const_mul _) j2, integral_add (i10.const_mul _) j3,
      integral_add (i4.const_mul _) (iE.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_indicator_const _ hE, smul_eq_mul, mul_one]
  rw [e]
  have m2 := cell2_mean hD hNn hk (p := 2) (by norm_num)
  have m10 := mul_le_mul_of_nonneg_left (cell2_mean' hD hNn hk (p := 10) (by norm_num)) hs0.le
  have m4 := mul_le_mul_of_nonneg_left (cell2_mean' hD hNn hk (p := 4) (by norm_num)) hs0.le
  have mE := mul_le_mul_of_nonneg_left hEp (inv_pos.2 hs0).le
  have e5 : s⁻¹ * (2*(cmo f' σ 16 * top f') * s^2) = 2*(cmo f' σ 16 * top f') * s := by field_simp
  rw [e5] at mE
  have m1 : (if Re k then 0 else 1) * ∫ X, cell2 (noi f X N) k ^ 2 ∂P ≤
      if Re k then 0 else 2 * cmo f' σ 2 * ((lev f n N (k-1) + lev f n N k) / nu n N) := by
    split_ifs
    · simp
    · rw [one_mul]; refine m2.trans (le_of_eq ?_); norm_num; ring
  unfold cbd
  linarith

end OracleCount.MenuOrder

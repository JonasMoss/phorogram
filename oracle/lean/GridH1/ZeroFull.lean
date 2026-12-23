module

public import GridH1.ZeroDepths
public import GridH1.ZeroNoise
public import GridCounts.Seq

/-! # Pairs of bins that hold an observation, and short shells

If every pair of adjacent bins holds an observation, the pairs in a short interval are counted by
the observations. If a shell has fewer grid points than τ, the pairs that are not fine are counted
directly, by the total length and the total of ∫ f'². -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lo hi u v a ρ κ₁ κ₂ τ R : ℝ} {n G m : ℕ} {X : Fin n → ℝ} {k : ℕ → ℕ}
  {J : Finset ℕ}

/-- Every pair of adjacent bins holds an observation. -/
def Full (X : Fin n → ℝ) (G m : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ i, i+2 ≤ m → ∃ p, (k i:ℝ)/G ≤ X p ∧ X p < (k (i+2):ℝ)/G

theorem obs_count (hf : Dens f g) (hn : 0 < n) (hX : Calm f G X) {p q : ℕ} (hpq : p ≤ q)
    (hq : q ≤ G) {h : ℝ} (hh : 1 ≤ h)
    (hF : n*(gridTime f G q - gridTime f G p) ≤ h*(1+log n)) :
    ((Finset.univ.filter fun i => X i ∈ Ico ((p:ℝ)/G) ((q:ℝ)/G)).card:ℝ) ≤ 13*h*(1+log n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  set L := 1+log n
  have hL : 0 < L := by positivity
  have h1 := hX p q hpq hq
  have hF0 : 0 ≤ (n:ℝ)*(gridTime f G q - gridTime f G p) :=
    mul_nonneg hn'.le (sub_nonneg.mpr (gridTime_mono hf G hpq))
  have h2 : (n*massErr f X ((p:ℝ)/G) ((q:ℝ)/G))^2 ≤ (12*h*L)^2 := by
    refine h1.trans ?_
    calc _ ≤ 36*L*(h*L+L) := by gcongr
      _ ≤ 36*L*(4*h^2*L) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hh), mul_nonneg hL.le (sq_nonneg (h-1))]
      _ = _ := by ring
  have h3 := (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have h4 : (n:ℝ)*massErr f X ((p:ℝ)/G) ((q:ℝ)/G) =
      ((Finset.univ.filter fun i => X i ∈ Ico ((p:ℝ)/G) ((q:ℝ)/G)).card:ℝ) -
        n*(gridTime f G q - gridTime f G p) := by
    rw [massErr, sampleMass_card, mul_sub, mul_div_cancel₀ _ hn'.ne']; rfl
  linarith

/-- Pairs in one interval of the grid with few observations. -/
theorem pairs_few (hf : Dens f g) (hn : 0 < n) (hX : Calm f G X) (hfull : Full X G m k)
    (hk : ∀ i j, i ≤ j → j ≤ m → k i ≤ k j) (hkG : k m = G) (hne : J.Nonempty)
    (hJ : ∀ j ∈ J, j+2 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    (hF : n*(gridTime f G (k (J.max' hne+2)) - gridTime f G (k (J.min' hne))) ≤ h*(1+log n)) :
    (J.card:ℝ) ≤ 26*h*(1+log n) := by
  have hq := hJ _ (J.max'_mem hne)
  have hpq : J.min' hne ≤ J.max' hne := J.min'_le_max' hne
  have h1 := obs_count hf hn hX (hk (J.min' hne) (J.max' hne+2) (by omega) hq)
    ((hk _ _ hq le_rfl).trans hkG.le) hh hF
  have h2 : J.card ≤ 2*(Finset.univ.filter fun i => X i ∈ Ico ((k (J.min' hne):ℝ)/G)
      ((k (J.max' hne+2):ℝ)/G)).card := by
    refine triples_points (y := fun j => (k j:ℝ)/G) (z := X)
      (fun i hi j hj hij => grid_le G (hk _ _ hij (by have := hJ j hj; omega))) fun j hj => ?_
    obtain ⟨p, h3, h4⟩ := hfull j (hJ j hj)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, h3, h4⟩
    · exact (grid_le G (hk _ _ (J.min'_le j hj) (by have := hJ j hj; omega))).trans h3
    · exact h4.trans_le (grid_le G (hk _ _ (by have := J.le_max' j hj; omega) hq))
  have h3 : (J.card:ℝ) ≤ 2*((Finset.univ.filter fun i => X i ∈ Ico ((k (J.min' hne):ℝ)/G)
      ((k (J.max' hne+2):ℝ)/G)).card:ℝ) := by exact_mod_cast h2
  linarith

/-- Pairs inside one cell of the last depth. -/
theorem pairs_same (hf : Dens f g) (hn : 0 < n) (hX : Calm f G X) (hfull : Full X G m k)
    (hk : ∀ i j, i ≤ j → j ≤ m → k i ≤ k j) (hkG : k m = G) (hJ : ∀ j ∈ J, j+2 ≤ m)
    (hpos : ∀ j ∈ J, 0 < gridTime f G (k j)) {M : ℕ} (hM : (n:ℝ)*width M ≤ 2) :
    (((J.filter (Same (fun j => gridTime f G (k j)) M)).card):ℝ) ≤
      52*(1+log n)*(tripleCells (fun j => gridTime f G (k j)) J M).card := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  set S := J.filter (Same (fun j => gridTime f G (k j)) M)
  have h1 : (S.card:ℝ) ≤ ∑ c ∈ tripleCells (fun j => gridTime f G (k j)) J M, 52*(1+log n) := by
    rw [Finset.card_eq_sum_card_image (fun j => cellOf M (gridTime f G (k j))) S]
    push_cast
    refine Finset.sum_le_sum fun c _ => ?_
    set E := S.filter fun j => cellOf M (gridTime f G (k j)) = c
    rcases E.eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp; positivity
    have hE {j} (hj : j ∈ E) : j ∈ J ∧ cellOf M (gridTime f G (k j)) = c ∧
        cellOf M (gridTime f G (k (j+2))) = c := by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hj
      obtain ⟨h4, h5⟩ := Finset.mem_filter.mp h2
      exact ⟨h4, h3, h5.symm.trans h3⟩
    refine (pairs_few hf hn hX hfull hk hkG h0 (fun j hj => hJ j (hE hj).1) (h := 2)
      (by norm_num) ?_).trans (by linarith)
    obtain ⟨h2, h3, -⟩ := hE (E.min'_mem h0)
    obtain ⟨h4, -, h5⟩ := hE (E.max'_mem h0)
    have c1 := cellOf_mem (N := M) (hpos _ h2)
    have hle : gridTime f G (k (E.min' h0)) ≤ gridTime f G (k (E.max' h0+2)) :=
      gridTime_mono hf G (hk _ _ (by have := E.min'_le_max' h0; omega) (hJ _ h4))
    have c2 := cellOf_mem (N := M) ((hpos _ h2).trans_le hle)
    rw [h3] at c1
    rw [h5] at c2
    have h6 := right_sub_left M c
    have h7 : gridTime f G (k (E.max' h0+2)) - gridTime f G (k (E.min' h0)) ≤ width M := by
      linarith [c1.1, c2.2]
    have := mul_le_mul_of_nonneg_left h7 hn'.le
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem telescope_pairs {Φ : ℕ → ℝ} {K : ℝ} (hJ : ∀ j ∈ J, ∀ i ∈ J, i ≤ j →
    Φ (j+1) - Φ i ≤ K ∧ Φ (j+2) - Φ (i+1) ≤ K) (hK : 0 ≤ K)
    (hΦ : ∀ j ∈ J, ∀ i ∈ J, i ≤ j → ∀ p, i ≤ p → p < j+2 → Φ p ≤ Φ (p+1)) :
    ∑ j ∈ J, (Φ (j+2) - Φ j) ≤ 2*K := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp; exact hK
  have hp := J.min'_mem hne
  have hq := J.max'_mem hne
  have hpq := J.min'_le_max' hne
  set p := J.min' hne
  set q := J.max' hne
  have hsub : J ⊆ Finset.Ico p (q+1) := fun i hi => Finset.mem_Ico.mpr
    ⟨J.min'_le i hi, Nat.lt_succ_of_le (J.le_max' i hi)⟩
  have h1 : ∑ j ∈ J, (Φ (j+1) - Φ j) ≤ K := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => ?_).trans
      ((Finset.sum_Ico_sub Φ (by omega)).trans_le (hJ q hq p hp hpq).1)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    exact sub_nonneg.mpr (hΦ q hq p hp hpq i h1 (by omega))
  have h2 : ∑ j ∈ J, (Φ (j+2) - Φ (j+1)) ≤ K := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => ?_).trans
      ((Finset.sum_Ico_sub (fun j => Φ (j+1)) (by omega)).trans_le (hJ q hq p hp hpq).2)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    exact sub_nonneg.mpr (hΦ q hq p hp hpq (i+1) (by omega) (by omega))
  have h3 : ∑ j ∈ J, (Φ (j+2) - Φ j) =
      ∑ j ∈ J, (Φ (j+1) - Φ j) + ∑ j ∈ J, (Φ (j+2) - Φ (j+1)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- The price of an interval that is not fine. -/
theorem rough_price (s : Shell f g lo hi u v a ρ) (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hR : 0 < R)
    (hRR : (ρ/(lo*κ₂))^5 + hi*ρ^3*a^2/(lo^4*κ₁) ≤ R^5) {p q : ℝ} (hpq : p ≤ q)
    (hr : Rough g κ₁ κ₂ p q) : 1 ≤ R*((q-p)/ρ + (∫ x in p..q, g x ^ 2)*ρ/a^2) := by
  have ha := s.a_pos
  have hρ := s.rho_pos
  have hlo := s.lo_pos
  have hhi := s.hi_one
  have hE : 0 ≤ ∫ x in p..q, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hpq fun _ => sq_nonneg _
  have hl : 0 ≤ q-p := sub_nonneg.mpr hpq
  have i1 : 0 ≤ (ρ/(lo*κ₂))^5 := by positivity
  have i2 : 0 ≤ hi*ρ^3*a^2/(lo^4*κ₁) := by positivity
  set E := ∫ x in p..q, g x ^ 2
  have hlo4 : lo^4 ≤ 1 := pow_le_one₀ hlo.le s.lo_one
  by_cases hq : q-p ≤ κ₂
  · have h3 : κ₁ < (q-p)^4*E := not_le.mp fun h => hr ⟨h, hq⟩
    have h4 : ρ^3*a^2/κ₁ ≤ R^5 := by
      refine le_trans ?_ (le_trans (le_add_of_nonneg_left i1) hRR)
      rw [div_le_div_iff₀ h1 (by positivity)]
      have : lo^4*(ρ^3*a^2*κ₁) ≤ hi*(ρ^3*a^2*κ₁) := by
        gcongr; linarith
      linarith
    set x := (q-p)/ρ
    set y := E*ρ/a^2
    have hx : 0 ≤ x := by positivity
    have hy : 0 ≤ y := by positivity
    have h5 : 1 ≤ R^5*(x^4*y) := by
      have e : x^4*y = (q-p)^4*E/(ρ^3*a^2) := by simp only [x, y]; field_simp
      rw [e]
      calc 1 = ρ^3*a^2/κ₁*(κ₁/(ρ^3*a^2)) := by field_simp
        _ ≤ R^5*((q-p)^4*E/(ρ^3*a^2)) := by gcongr
    have h6 : x^4*y ≤ (x+y)^5 := by
      calc x^4*y ≤ (x+y)^4*(x+y) := by gcongr <;> linarith
        _ = _ := by ring
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [one_pow, mul_pow]
    exact h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  · have h3 : ρ/κ₂ ≤ R := by
      have h4 : ρ/(lo*κ₂) ≤ R :=
        le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hR.le (by linarith)
      refine le_trans ?_ h4
      refine div_le_div_of_nonneg_left hρ.le (by positivity) ?_
      exact mul_le_of_le_one_left h2.le s.lo_one
    have h5 : 1 ≤ R*((q-p)/ρ) := by
      calc 1 = ρ/κ₂*(κ₂/ρ) := by field_simp
        _ ≤ R*((q-p)/ρ) := by have := (not_le.mp hq).le; gcongr
    have h6 : 0 ≤ R*(E*ρ/a^2) := by positivity
    linarith

/-- The number of pairs that are not fine, without any probability. -/
theorem pairs_direct (s : Shell f g lo hi u v a ρ) (hf : Dens f g) (hG : 0 < G)
    (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hR : 0 < R)
    (hRR : (ρ/(lo*κ₂))^5 + hi*ρ^3*a^2/(lo^4*κ₁) ≤ R^5)
    (hk : ∀ i j, i ≤ j → j ≤ m → k i ≤ k j) (hlt : ∀ i < m, k i < k (i+1))
    (hJ : ∀ j ∈ J, j+2 ≤ m ∧ u ≤ (k j:ℝ)/G ∧ (k (j+2):ℝ)/G ≤ v ∧
      Rough g κ₁ κ₂ ((k j:ℝ)/G) ((k (j+2):ℝ)/G)) (hτ : 1 ≤ τ) (hGτ : G*ρ ≤ τ) :
    (J.card:ℝ) ≤ 4*(1+hi)*√(τ*R) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have ha := s.a_pos
  have hρ := s.rho_pos
  have hhi := s.hi_one
  have i1 : (J.card:ℝ) ≤ 2*τ := by
    rcases J.eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp; linarith
    have hp := hJ _ (J.min'_mem hne)
    have hq := hJ _ (J.max'_mem hne)
    have hpq := J.min'_le_max' hne
    have h3 : J.card ≤ k (J.max' hne) + 1 - k (J.min' hne) := by
      rw [← Nat.card_Icc, ← Finset.card_image_of_injOn (s := J) (f := k)]
      · refine Finset.card_le_card fun c hc => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_Icc.mpr ⟨hk _ _ (J.min'_le j hj) (by have := (hJ j hj).1; omega),
          hk _ _ (J.le_max' j hj) (by have := hq.1; omega)⟩
      · have key {i j : ℕ} (hj : j ∈ J) (hij : i < j) : k i < k j :=
          (hlt i (by have := (hJ j hj).1; omega)).trans_le
            (hk _ _ hij (by have := (hJ j hj).1; omega))
        intro i hi j hj he
        rcases lt_trichotomy i j with h | h | h
        · exact absurd he (key hj h).ne
        · exact h
        · exact absurd he (key hi h).ne'
    have h4 : k (J.min' hne) ≤ k (J.max' hne) := hk _ _ hpq (by have := hq.1; omega)
    have h5 : (J.card:ℝ) ≤ (k (J.max' hne):ℝ) + 1 - k (J.min' hne) := by
      have : (J.card:ℝ) ≤ ((k (J.max' hne) + 1 - k (J.min' hne) : ℕ):ℝ) := by exact_mod_cast h3
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this; exact this
    have h6 : (k (J.max' hne):ℝ)/G ≤ v :=
      (grid_le G (hk _ _ (by omega) hq.1)).trans hq.2.2.1
    have h7 : (k (J.max' hne):ℝ)/G - (k (J.min' hne):ℝ)/G ≤ ρ := by linarith [s.len, hp.2.1]
    rw [← sub_div, div_le_iff₀ hG'] at h7
    linarith
  let Φ (j : ℕ) : ℝ := (k j:ℝ)/G/ρ + (∫ x in u..(k j:ℝ)/G, g x ^ 2)*ρ/a^2
  have hdiff (i j : ℕ) : Φ j - Φ i = ((k j:ℝ)/G - (k i:ℝ)/G)/ρ +
      (∫ x in (k i:ℝ)/G..(k j:ℝ)/G, g x ^ 2)*ρ/a^2 := by
    rw [← intervalIntegral.integral_interval_sub_left (hf.sq u _) (hf.sq u _)]
    simp only [Φ]; ring
  have hmon {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : Φ i ≤ Φ j := by
    have h3 := grid_le G (hk i j hij hj)
    have h4 : 0 ≤ ∫ x in (k i:ℝ)/G..(k j:ℝ)/G, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall h3 fun _ => sq_nonneg _
    have h5 := sub_nonneg.mpr h3
    rw [← sub_nonneg, hdiff]
    positivity
  have hbig {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (hi' : u ≤ (k i:ℝ)/G) (hj' : (k j:ℝ)/G ≤ v) :
      Φ j - Φ i ≤ 1+hi := by
    rw [hdiff]
    have h3 := grid_le G (hk i j hij hj)
    refine add_le_add ((div_le_one hρ).mpr (by linarith [s.len])) ?_
    have h4 := (intervalIntegral.integral_mono_interval hi' h3 hj'
      (ae_of_all _ fun x => sq_nonneg (g x)) (hf.sq u v)).trans s.energy
    calc _ ≤ hi*a^2/ρ*ρ/a^2 := by gcongr
      _ = hi := by field_simp
  have i2 : (J.card:ℝ) ≤ 2*(1+hi)*R := by
    have h3 := telescope_pairs (J := J) (Φ := Φ) (K := 1+hi) (fun j hj i hi hij => by
      have h4 := hJ j hj
      have h5 := hJ i hi
      exact ⟨hbig (by omega) (by omega) h5.2.1
          ((grid_le G (hk _ _ (by omega) h4.1)).trans h4.2.2.1),
        hbig (by omega) h4.1 (h5.2.1.trans (grid_le G (hk _ _ (by omega) (by omega)))) h4.2.2.1⟩)
      (by linarith) (fun j hj i _ _ p _ hp' => hmon (by omega) (by have := (hJ j hj).1; omega))
    calc (J.card:ℝ) = ∑ j ∈ J, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ J, R*(Φ (j+2) - Φ j) := Finset.sum_le_sum fun j hj => by
          obtain ⟨h4, -, -, h5⟩ := hJ j hj
          rw [hdiff]
          exact rough_price s h1 h2 hR hRR (grid_le G (hk _ _ (by omega) h4)) h5
      _ = R*∑ j ∈ J, (Φ (j+2) - Φ j) := by rw [Finset.mul_sum]
      _ ≤ R*(2*(1+hi)) := by gcongr
      _ = _ := by ring
  have h0 : (0:ℝ) ≤ J.card := Nat.cast_nonneg _
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  have hτR : 0 ≤ τ*R := by positivity
  calc (J.card:ℝ)^2 = J.card*J.card := sq _
    _ ≤ (2*τ)*(2*(1+hi)*R) := by gcongr
    _ = 4*(1+hi)*(τ*R) := by ring
    _ ≤ (4*(1+hi))^2*(τ*R) := by
      refine mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) hτR

end OracleCount.GridH1

module

public import SharpCount.GoodWindow
public import SharpCount.ShiftCost
public import SharpCount.Pins

/-! # One block

A block consists of a left side with N candidates for a pin, a core of Nw windows, and a right side
with N candidates. The pins `pick` depend on the increments in the sides only (`pick_shift`).
`core_gap` bounds the second difference in η between the two pins: every good window contributes
little, and every bad window contributes at most η times its length over a. The proof has two cases.
If a tilted optimum has excess above x, then the second difference is negative. Otherwise both
tilted optima are nearly optimal, and `window_tube` applies. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-! ### Pins -/

/-- Index of a flat candidate, if there is one. -/
def pickIx (δ γ : ℝ) (Λ N b : ℕ) (g : ℕ → ℝ) : ℕ :=
  Nat.findGreatest (fun k => g ∈ FlatAt δ γ Λ (cand b Λ k)) (N-1)

/-- The pin in the row of candidates that starts at b. -/
def pick (δ γ : ℝ) (Λ N b : ℕ) (g : ℕ → ℝ) : ℕ := cand b Λ (pickIx δ γ Λ N b g)

section
variable {δ γ : ℝ} {Λ N b : ℕ} {g : ℕ → ℝ}

theorem pick_measurable (δ γ : ℝ) (Λ N b : ℕ) : Measurable (pick δ γ Λ N b) := by
  have h : Measurable (pickIx δ γ Λ N b) :=
    measurable_findGreatest fun k _ => sig_le _ _ (flatAt_sig δ γ Λ (cand b Λ k))
  exact (Measurable.of_discrete (f := cand b Λ)).comp h

theorem pick_ge (g : ℕ → ℝ) : b + Λ ≤ pick δ γ Λ N b g := by
  unfold pick cand; nlinarith [Nat.zero_le (pickIx δ γ Λ N b g * Λ)]

theorem pick_le (hN : 0 < N) (g : ℕ → ℝ) : pick δ γ Λ N b g + Λ ≤ b + 2*N*Λ := by
  have h : pickIx δ γ Λ N b g ≤ N-1 := Nat.findGreatest_le _
  have h1 : pickIx δ γ Λ N b g + 1 ≤ N := by omega
  calc _ = b + 2*(pickIx δ γ Λ N b g + 1)*Λ := by unfold pick cand; ring
    _ ≤ _ := by gcongr

theorem pick_flat (h : ∃ k < N, g ∈ FlatAt δ γ Λ (cand b Λ k)) :
    g ∈ FlatAt δ γ Λ (pick δ γ Λ N b g) := by
  obtain ⟨k, hk, h⟩ := h
  exact Nat.findGreatest_spec (P := fun k => g ∈ FlatAt δ γ Λ (cand b Λ k)) (by omega) h

/-- Shifts of increments outside the neighbourhood of c do not change flatness at c. -/
theorem flat_shift (θ : ℝ) {e : Finset ℕ} {c : ℕ} (h : ∀ l ∈ e, l + Λ < c ∨ c + Λ ≤ l) :
    shift θ e g ∈ FlatAt δ γ Λ c ↔ g ∈ FlatAt δ γ Λ c := by
  refine forall₂_congr fun x hx => ?_
  have h1 : path δ (shift θ e g) x - path δ (shift θ e g) c = path δ g x - path δ g c := by
    have key {i j : ℕ} (hij : i ≤ j) (h2 : ∀ l, i ≤ l → l < j → l ∉ e) :
        path δ (shift θ e g) j - path δ (shift θ e g) i = path δ g j - path δ g i := by
      rw [path_sub δ _ hij, path_sub δ g hij]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      rw [shift, ite_eq_right (h2 l hl.1 hl.2), add_zero]
    rcases le_total c x with h2 | h2
    · exact key h2 fun l h3 h4 h5 => by have := h l h5; omega
    · have := key h2 fun l h3 h4 h5 => by have := h l h5; omega
      linarith
  rw [Flat, Flat, h1]

theorem pick_shift (hN : 0 < N) (θ : ℝ) {y H : ℕ} (h : b + 2*N*Λ ≤ y ∨ y + H ≤ b) (g : ℕ → ℝ) :
    pick δ γ Λ N b (shift θ (Finset.Ico y (y+H)) g) = pick δ γ Λ N b g := by
  have h1 : pickIx δ γ Λ N b (shift θ (Finset.Ico y (y+H)) g) = pickIx δ γ Λ N b g := by
    unfold pickIx
    have key : ∀ k ≤ N-1, (shift θ (Finset.Ico y (y+H)) g ∈ FlatAt δ γ Λ (cand b Λ k) ↔
        g ∈ FlatAt δ γ Λ (cand b Λ k)) := fun k hk => by
      refine flat_shift θ fun l hl => ?_
      rw [Finset.mem_Ico] at hl
      have a1 : cand b Λ k + Λ ≤ b + 2*N*Λ := by
        have : k+1 ≤ N := by omega
        calc _ = b + 2*(k+1)*Λ := by unfold cand; ring
          _ ≤ _ := by gcongr
      have a2 : b + Λ ≤ cand b Λ k := by unfold cand; nlinarith [Nat.zero_le (k*Λ)]
      omega
    generalize N-1 = M at key
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih fun k hk => key k (by omega)]
      simp only [key (M+1) le_rfl]
  rw [pick, pick, h1]

end

/-! ### The core between two pins -/

/-- Start of window i, when the core starts at u. -/
def wst (u n H i : ℕ) : ℕ := u + i*(2*n*H)

section
variable {a δ t ρ x κ : ℝ} {W : ℕ → ℝ} {m p q u n H Nw : ℕ} {Y σ K s : ℝ}

/-- The core is the union of the windows. -/
theorem core_sum (F : ℕ → ℝ) (u n H Nw : ℕ) : ∑ x ∈ Finset.Ico u (wst u n H Nw), F x =
    ∑ i ∈ Finset.range Nw, ∑ x ∈ Finset.Ico (wst u n H i) (wst u n H i+2*n*H), F x := by
  induction Nw with
  | zero => simp [wst]
  | succ N ih =>
    have e : wst u n H (N+1) = wst u n H N + 2*n*H := by unfold wst; ring
    rw [Finset.sum_range_succ, ← ih, e, Finset.sum_Ico_consecutive _
      (show u ≤ wst u n H N from Nat.le_add_right _ _) (Nat.le_add_right _ _)]

/-- **Second difference between two pins.** -/
theorem core_gap (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : 0 ≤ Y) (hH : 0 < H) {η : ℝ}
    (hη : 0 ≤ η) (hpu : p ≤ u) (huq : wst u n H Nw < q) (hqm : q ≤ m)
    (hK1 : 1 ≤ 2*n*(H*δ)) (hK : 2*n*(H*δ) ≤ K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hηx : η*(wid δ p q/a) ≤ x) (hρ0 : 0 ≤ ρ) (hρ : 2*n^2*ρ ≤ 1) (ht : 0 < t) (hxt : 2*x ≤ t*ρ)
    (hs0 : 0 ≤ s)
    (hs : σ + 4*n*ρ + 6*√(H*δ*energyBound Y K) ≤ s)
    (hκ : K * ((s + √(4*x*K + 4*s^2))/a^2) + 288*(1+Y)/a ≤ κ)
    (bad : ℕ → Prop) (hgood : ∀ i < Nw, ¬ bad i → Window δ W m (wst u n H i) H n Y σ ∧
      ∀ k < 2*n, second δ W t (wst u n H i+k*H) H p q ≤ t*ρ) :
    gapOf (cst δ W) (tub a δ W) η p q ≤ η*((wid δ p u + wid δ (wst u n H Nw) q)/a +
      ∑ i ∈ Finset.range Nw, (κ + if bad i then 2*n*(H*δ)/a else 0)) := by
  have hu : u ≤ wst u n H Nw := Nat.le_add_right _ _
  have hpq : p ≤ q := by omega
  have hK0 : 0 ≤ K := by linarith
  have hκ0 : 0 ≤ κ := by
    refine le_trans ?_ hκ
    positivity
  have hR : 0 ≤ (wid δ p u + wid δ (wst u n H Nw) q)/a +
      ∑ i ∈ Finset.range Nw, (κ + if bad i then 2*n*(H*δ)/a else 0) := by
    have h1 := wid_nonneg hδ hpu
    have h2 := wid_nonneg hδ huq.le
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => add_nonneg hκ0 ?_)
    positivity
  obtain ⟨π, π', h1, h2, h3, h4, he⟩ := gapOf_eq (cst δ W) (tub a δ W) η hpq
  rw [he]
  have e1 := best_le_tot (G := cst δ W) h1 h2 hpq
  have e2 := best_le_tot (G := cst δ W) h3 h4 hpq
  set z := tot (cst δ W) π p q - best (cst δ W) p q with hz
  set z' := tot (cst δ W) π' p q - best (cst δ W) p q with hz'
  have hz0 : 0 ≤ z := by linarith
  have hz0' : 0 ≤ z' := by linarith
  rcases lt_or_ge x (z + z') with hbig | hsmall
  · have a1 := tot_tub_le (W := W) ha hδ π hpq
    have a2 := tot_tub_nonneg (W := W) ha hδ π' p q
    have a3 : η*(tot (tub a δ W) π p q - tot (tub a δ W) π' p q) ≤ η*(wid δ p q/a) := by
      gcongr; linarith
    have := mul_nonneg hη hR
    linarith
  · have hzx : tot (cst δ W) π p q ≤ best (cst δ W) p q + x := by linarith
    have hzx' : tot (cst δ W) π' p q ≤ best (cst δ W) p q + x := by linarith
    have main : tot (tub a δ W) π p q - tot (tub a δ W) π' p q ≤
        (wid δ p u + wid δ (wst u n H Nw) q)/a +
          ∑ i ∈ Finset.range Nw, (κ + if bad i then 2*n*(H*δ)/a else 0) := by
      have c1 := tot_add (tub a δ W) π hpu (show u ≤ q by omega)
      have c2 := tot_add (tub a δ W) π hu huq.le
      have c1' := tot_add (tub a δ W) π' hpu (show u ≤ q by omega)
      have c2' := tot_add (tub a δ W) π' hu huq.le
      have d1 := tot_tub_le (W := W) ha hδ π hpu
      have d2 := tot_tub_le (W := W) ha hδ π huq.le
      have d1' := tot_tub_nonneg (W := W) ha hδ π' p u
      have d2' := tot_tub_nonneg (W := W) ha hδ π' (wst u n H Nw) q
      have c3 : tot (tub a δ W) π u (wst u n H Nw) = ∑ i ∈ Finset.range Nw,
        tot (tub a δ W) π (wst u n H i) (wst u n H i+2*n*H) := core_sum _ u n H Nw
      have c3' : tot (tub a δ W) π' u (wst u n H Nw) = ∑ i ∈ Finset.range Nw,
        tot (tub a δ W) π' (wst u n H i) (wst u n H i+2*n*H) := core_sum _ u n H Nw
      have d3 : ∑ i ∈ Finset.range Nw, (tot (tub a δ W) π (wst u n H i) (wst u n H i+2*n*H) -
          tot (tub a δ W) π' (wst u n H i) (wst u n H i+2*n*H)) ≤
          ∑ i ∈ Finset.range Nw, (κ + if bad i then 2*n*(H*δ)/a else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hw : wid δ (wst u n H i) (wst u n H i+2*n*H) = 2*n*(H*δ) := by
          unfold wid; push_cast; ring
        by_cases hb : bad i
        · rw [ite_eq_left hb, ← hw]
          have f1 := tot_tub_le (W := W) ha hδ π (Nat.le_add_right (wst u n H i) (2*n*H))
          have f2 := tot_tub_nonneg (W := W) ha hδ π' (wst u n H i) (wst u n H i+2*n*H)
          linarith
        · rw [ite_eq_right hb, add_zero]
          obtain ⟨g1, g2⟩ := hgood i hi hb
          have i1 : u ≤ wst u n H i := Nat.le_add_right _ _
          have i2 : wst u n H i+2*n*H ≤ wst u n H Nw := by
            have : wst u n H i+2*n*H = u + (i+1)*(2*n*H) := by unfold wst; ring
            rw [this]; unfold wst; gcongr; omega
          refine (le_abs_self _).trans ((window_tube ha hδ hδ1 hY hH g1 h1 h2 h3 h4 hqm (by omega)
            (by omega) (by rwa [hw]) (by rwa [hw]) hx0 hx1 hzx hzx' hρ0 hρ (fun k hk => ?_)
            hs).trans hκ)
          have j1 : wst u n H i+k*H+H ≤ wst u n H i+2*n*H := by
            have : k*H+H = (k+1)*H := by ring
            rw [add_assoc, this]; gcongr; omega
          have e3 (π : Finset ℕ) : Mean δ W π (wst u n H i) H k =
              cellSlope δ W π (wst u n H i+k*H) H := by
            unfold Mean cellSlope
            rw [show wst u n H i+(k+1)*H = wst u n H i+k*H+H by ring]
          have k1 := slope_compare hδ h1 h2 h3 h4 (y := wst u n H i+k*H) (H := H) (by omega)
            (by omega) (z := z) (z' := z') (by linarith) (by linarith) t
          have k2 := slope_compare hδ h3 h4 h1 h2 (y := wst u n H i+k*H) (H := H) (by omega)
            (by omega) (z := z') (z' := z) (by linarith) (by linarith) t
          have k3 := g2 k hk
          rw [e3, e3, abs_le]
          constructor
          · refine le_of_mul_le_mul_left (a := 2*t) ?_ (by positivity)
            linarith
          · refine le_of_mul_le_mul_left (a := 2*t) ?_ (by positivity)
            linarith
      rw [Finset.sum_sub_distrib] at d3
      have : (wid δ p u + wid δ (wst u n H Nw) q)/a = wid δ p u/a + wid δ (wst u n H Nw) q/a :=
        add_div _ _ _
      linarith
    have := mul_le_mul_of_nonneg_left main hη
    linarith

end

end OracleCount.SharpCount.Mesh

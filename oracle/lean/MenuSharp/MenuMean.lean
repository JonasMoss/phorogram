module

public import MenuSharp.Ready
public import MenuSharp.ErrReal
public import MenuSharp.RefSlopes
import MenuSharp.Reference
import PhiFinite.ClusterConst
import Mathlib.Tactic

/-! # A periodic menu, in the mean over its shifts

`menu_mean`: if the partitions of all shifts are nearly optimal, their mean cost is at least the
least cost plus √δ·c·(√ḡ - 1) per unit length, up to a small term. Here ḡ is the mean gap in coarse
cells. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst)

/-- The mean gap is at most the largest gap. -/
theorem Pattern.mean_gap {k P G N : ℕ} {B : ℤ → Prop} (h : Pattern k P G N B) :
    (P:ℝ)/N ≤ G+1 := by
  classical
  have hN : (0:ℝ) < N := by exact_mod_cast h.N_pos
  let F : ℕ → ℕ := fun x => if B x then 1 else 0
  have hF (x : ℕ) : F (x+k*P) = F x := by
    have := h.per x
    simp only [F]
    push_cast at this ⊢
    simp only [this]
  have h1 : ∑ x ∈ Finset.range (k*P), F x = N := by
    rw [← h.card, Finset.card_filter]
  have h2 (y : ℕ) : ∑ x ∈ Finset.range (k*P), F (y+x) = N := by
    have h3 := per_sum (f := fun x => (F x:ℝ)) (Q := k*P) (fun x => by simp only [hF]) y
    rw [← h1]; exact_mod_cast h3
  have h4 : ∑ x ∈ Finset.range (k*P), 1 ≤ ∑ x ∈ Finset.range (k*P),
      ∑ y ∈ Finset.range (k*G+1), F (y+x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨y, hy, hB⟩ := h.gap x
    have h5 : F (y+x) = 1 := by
      simp only [F]; rw [ite_eq_left]
      push_cast; rw [add_comm]; exact hB
    rw [← h5]
    exact Finset.single_le_sum (f := fun y => F (y+x)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => h2 y] at h4
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h4
  have h5 : k*P ≤ k*((G+1)*N) := h4.trans (by have := h.k_pos; nlinarith)
  have h6 := Nat.le_of_mul_le_mul_left h5 h.k_pos
  rw [div_le_iff₀ hN]; exact_mod_cast h6

/-- The numbers at the end. -/
theorem mean_num {avg b₀ x sq q e₂ e₃ e₁ v l b PL g Q τ ε₁ : ℝ} (hsq : 0 ≤ sq) (hl : 0 ≤ l)
    (hb : 0 < b) (hx : 0 ≤ x) (hx1 : x ≤ 1/2) (hq : q = PL*(g-1) - ε₁) (hQ : PL*g ≤ Q) (hPL : 0 ≤ PL)
    (hε₁ : 0 ≤ ε₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
    (h1 : b₀ ≤ avg) (h2 : b₀ + 2*(1-x)*sq*(2*((q-2*e₂)*v - e₃*l)) - sq*e₁*l ≤ avg)
    (hv : (b-2*x)*l ≤ 2*v) (n1 : 2*b*(ε₁+2*e₂) ≤ τ/4) (n2 : 2*(Q*(x*(b+2))) ≤ τ/4) (n3 : 4*e₃ ≤ τ/4)
    (n4 : e₁ ≤ τ/4) : b₀ + sq*(2*PL*b*(g-1) - τ)*l ≤ avg := by
  have hsl : 0 ≤ sq*l := mul_nonneg hsq hl
  have hτ : 0 ≤ τ := by
    have : 0 ≤ 2*b*(ε₁+2*e₂) := by positivity
    linarith
  rcases lt_or_ge (q-2*e₂) 0 with h | h
  · have a1 : 2*b*(PL*(g-1)) ≤ 2*b*(ε₁+2*e₂) := by gcongr; linarith
    have a2 : (2*PL*b*(g-1) - τ)*(sq*l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsl
    linarith
  · have a1 : (q-2*e₂)*((b-2*x)*l) ≤ (q-2*e₂)*(2*v) := by gcongr
    have a2 : 2*(1-x)*sq*((q-2*e₂)*((b-2*x)*l)) ≤ 2*(1-x)*sq*((q-2*e₂)*(2*v)) :=
      mul_le_mul_of_nonneg_left a1 (by nlinarith)
    have a3 : 2*(1-x)*sq*(2*(e₃*l)) ≤ 4*e₃*(sq*l) := by
      have : 0 ≤ x*(e₃*(sq*l)) := by positivity
      linarith
    have a4 : b - x*(b+2) ≤ (1-x)*(b-2*x) := by nlinarith
    have a5 : q-2*e₂ ≤ Q := by linarith
    have a6 : 2*((q-2*e₂)*(x*(b+2))) ≤ 2*(Q*(x*(b+2))) := by gcongr
    have a7 : 2*((q-2*e₂)*(b - x*(b+2))) ≤ 2*((q-2*e₂)*((1-x)*(b-2*x))) := by gcongr
    have a8 : 2*PL*b*(g-1) - 3*(τ/4) ≤ 2*((q-2*e₂)*((1-x)*(b-2*x))) - 4*e₃ := by
      have : 2*((q-2*e₂)*b) = 2*PL*b*(g-1) - 2*b*(ε₁+2*e₂) := by rw [hq]; ring
      linarith
    have a9 := mul_le_mul_of_nonneg_right a8 hsl
    have a10 := mul_le_mul_of_nonneg_right n4 hsl
    linarith

/-- The partitions of all shifts of a menu on M coarse cells. -/
structure ShiftParts (k M P : ℕ) (d x₁ : ℝ) (B : ℤ → Prop) (K : ℕ → (ℕ → ℝ) → Finset ℕ) : Prop where
  part : ∀ σ f, Part (K σ f) (k*M)
  allowed : ∀ σ f, ∀ q ∈ K σ f, q = 0 ∨ k*M ≤ q ∨ B ((σ:ℤ)+q)
  meas : ∀ σ Q, MeasurableSet {f | K σ f = Q}
  int : ∀ σ, Integrable (fun f => tot (cst d (SharpCount.Mesh.path d f)) (K σ f) 0 (k*M)) gaussLaw
  near : ∀ σ < k*P, ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K σ f) 0 (k*M) ∂gaussLaw ≤
    ∫ f, best (cst d (SharpCount.Mesh.path d f)) 0 (k*M) ∂gaussLaw + x₁*(k*d*M)

/-- **A periodic menu, in the mean over its shifts.** -/
theorem menu_mean (G : ℕ) {τ : ℝ} (hτ : 0 < τ) : ∃ (x₁ δ₀ : ℝ) (N : ℕ), 0 < x₁ ∧ 0 < δ₀ ∧ 0 < N ∧
    ∀ (k : ℕ) (d : ℝ), 0 < k → 0 < d → k*d ≤ δ₀ → ∃ L : ℝ, ∀ (m P Nb : ℕ) (B : ℤ → Prop)
      (K : ℕ → (ℕ → ℝ) → Finset ℕ), Pattern k P G Nb B → L ≤ k*d*(N*m : ℕ) →
      ShiftParts k (N*m) P d x₁ B K →
      ∫ f, best (cst d (SharpCount.Mesh.path d f)) 0 (k*(N*m)) ∂gaussLaw +
          √(k*d)*(lawC*(√((P:ℝ)/Nb) - 1) - τ)*(k*d*(N*m : ℕ)) ≤
        (∑ σ ∈ Finset.range (k*P), ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K σ f) 0 (k*(N*m))
          ∂gaussLaw)/(k*P : ℕ) := by
  have hb := kinkLim_pos
  have hPL := peakLoss_pos
  set Q := peakLoss*√((G:ℝ)+1) with hQ
  have hQ0 : 0 < Q := by positivity
  set ε₁ := τ/(24*kinkLim) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨T, hT, H1⟩ := pattern_loss G hε₁0
  replace H1 := H1 T le_rfl
  set x := min (1/2) (τ/(8*Q*(kinkLim+2))) with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x ≤ 1/2 := min_le_left _ _
  have hx3 : x ≤ τ/(8*Q*(kinkLim+2)) := min_le_right _ _
  set y₁ := τ/(128*T) with hy₁
  have hy₁0 : 0 < y₁ := by positivity
  obtain ⟨e, U, ρ, s, Y, h, Kw, w, he, he1, hρ, hρ1, hs, hsU, hY, hh, hKw, hw, R⟩ :=
    ready_exists x y₁ hx0 (by linarith) hy₁0
  have hU : 0 < U := hs.trans hsU
  set s' := (1-x)*s with hs'
  have hs'0 : 0 < s' := mul_pos (by linarith) hs
  set x' := min (min (s'/2) 2) (ρ*τ/(64*T)) with hx'
  have hx'0 : 0 < x' := by positivity
  have hx'1 : x' ≤ s'/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hx'2 : x' ≤ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hx'3 : x' ≤ ρ*τ/(64*T) := min_le_right _ _
  set ε₂ := min (τ/(160*T*U)) (ρ*τ/32) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₂1 : ε₂ ≤ τ/(160*T*U) := min_le_left _ _
  have hε₂2 : ε₂ ≤ ρ*τ/32 := min_le_right _ _
  obtain ⟨C, hC, hbad⟩ := bad_mean
  have hA : 0 < sharpC + 2 := by linarith [sharpC_nonneg]
  obtain ⟨J₁, Λ, η, η₁, ϑ, r₁, hΛ, hη, hη₁, hϑ, hr₁, hr1, S⟩ := sizes_exist C (sharpC+2) hC
    e ρ Y s' x' Kw w T ε₂ he he1 hρ hρ1 hY hx'0 (by linarith) hx'2 hKw hw hT.le hε₂0
  obtain ⟨K₀, H1⟩ := H1 (2*J₁+6)
  set K₁ := max K₀ (2*J₁+7) with hK₁
  replace H1 := H1 K₁ (le_max_left _ _)
  obtain ⟨m₀, -, hLow⟩ := two_lower K₁ (T := ENNReal.ofReal T) ENNReal.ofReal_ne_top
    (ε := ENNReal.ofReal ε₁) (ENNReal.ofReal_pos.2 hε₁0).ne'
  set y₅ := τ/(16*T*U) with hy₅
  have hy₅0 : 0 < y₅ := by positivity
  obtain ⟨N, hN, hN2, δ₁, hδ₁, R⟩ := R y₁ y₅ (K₁+m₀) hy₁0 hy₅0
  obtain ⟨δ₂, hδ₂, S⟩ := S N hN
  obtain ⟨x₁, δ₃, hx₁, hδ₃, F⟩ := ref_slopes e ϑ r₁ he he1 hϑ hr₁ hr1
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, 1, ε₂, r₁/2] (by
    simp [hδ₁, hδ₂, hδ₃, hε₂0, hr₁])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hδl
  refine ⟨x₁, δ₀, N, hx₁, hδ₀, hN, fun k d hk hd hkd => ?_⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < k*d := mul_pos hk0 hd
  have hdδ : d ≤ k*d := le_mul_of_one_le_left hd.le (by exact_mod_cast hk)
  obtain ⟨L₁, R⟩ := R (k*d) hδ (hkd.trans m1)
  obtain ⟨L₂, F⟩ := F k d hk hd (hkd.trans m3)
  -- the cells
  obtain ⟨H, hH1, hH2⟩ : ∃ H : ℕ, r₁/2 ≤ H*d ∧ H*d ≤ r₁ := by
    refine ⟨⌊r₁/d⌋₊, ?_, ?_⟩
    · have := Nat.lt_floor_add_one (r₁/d)
      rw [div_lt_iff₀ hd] at this; linarith
    · have := Nat.floor_le (show 0 ≤ r₁/d by positivity)
      rwa [le_div_iff₀ hd] at this
  obtain ⟨Rc, z, Lc, n, A, Λ', S⟩ := S k H d hk hd (hkd.trans m2) hH1 hH2
  refine ⟨max 1 (max L₁ L₂), fun m P Nb B K hB hL hK => ?_⟩
  have l0 := (le_max_left _ _).trans hL
  have l1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  obtain ⟨l, hl⟩ : ∃ l, l = k*d*(N*m : ℕ) := ⟨_, rfl⟩
  have R := R m l1
  have hM0 : 0 < N*m := by
    rcases Nat.eq_zero_or_pos (N*m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at l0; linarith
    · exact h0
  have hl0 : 0 < l := by rw [hl]; linarith
  have hsq := Real.sqrt_pos.2 hδ
  have sum_E := fun σ (hσ : σ < k*P) => (F (N*m) H (hN2.mul_right m) hH1 hH2 l2 (K σ) (hK.part σ)
    (hK.meas σ) (hK.int σ) (hK.near σ hσ))
  -- one shift
  have one (σ : ℕ) (hσ : σ ∈ Finset.range (k*P)) := by
    have hσ' := Finset.mem_range.1 hσ
    obtain ⟨c1, c2, c3⟩ := sum_E σ hσ'
    rw [← hl] at c1 c3
    have E := err_real (C := C) (y₁ := y₁) (y₂ := y₁) hbad S hη hη₁ hΛ (hH2.trans hr1) rfl hN hU.le hε₂0.le
      hy₁0.le hy₁0.le hl (by rw [hl]; exact l0) (hK.part σ) (hK.int σ) c1 c2 c3
      R.near (by rw [hl]; exact R.miss) R.quiet (by
        have h2 : (k*d)^3 ≤ k*d := pow_le_of_le_one hδ.le (hkd.trans m4) (by norm_num)
        linarith)
    have := shift_mean_one (x := x) (s := s) (B := B) (σ := (σ:ℤ)) S.sizes hKw.le rfl hM0 hx0.le (by linarith)
      hs.le (by linarith) le_rfl hN (hK.part σ) (hK.allowed σ) (hK.int σ) (R.shape) E
    rw [add_assoc] at this
    exact this
  have two := shift_mean_all (J := 2*J₁+6) hB hd he hs.le hN hN2 rfl (by omega) hLow R.ends one
  have hV : ∑ c ∈ Finset.range m, ∫⁻ g, passVol (k*d) e ρ s U Y ∅ N (N*m) c g ∂gaussLaw =
      ENNReal.ofReal (∑ c ∈ Finset.range m, levelKink (k*d) e ρ Y s U N m c ∅) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => levelKink_nonneg hsU.le _ _ _ _ _ _ _ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [levelKink_lintegral hδ he ρ Y hsU.le N m c ∅, odds_empty]
    rfl
  have hS : ∑ t ∈ Finset.range (k*P), peakMean k (2*J₁+6) K₁ T B (t:ℤ) =
      ENNReal.ofReal (∑ t ∈ Finset.range (k*P), pm k (2*J₁+6) K₁ T B (t:ℤ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => pm_nonneg _ _ _ _ _ _]
    exact Finset.sum_congr rfl fun t _ => (pm_of _ _ _ _ _ _).symm
  have hκ : 0 < k*P := Nat.mul_pos hk hB.P_pos
  have best_le (σ : ℕ) := integral_mono (best_integrable hd (k*(N*m))) (hK.int σ) fun f =>
    best_le_part _ (hK.part σ f)
  have hb0 : 0 ≤ ∫ f, best (cst d (SharpCount.Mesh.path d f)) 0 (k*(N*m)) ∂gaussLaw :=
    integral_nonneg fun f => SharpCount.Mesh.best_nonneg hd _ _ _
  have elN : (m:ℝ)*(N*(k*d)) = l := by rw [hl]; push_cast; ring
  have three := shift_real (κ := k*P) hκ (e₁ := √(k*d)*(2*(2*T*(y₁+y₁) + 5*T*U*ε₂) + (2*x'*T+ε₂)*(2/ρ)))
    (e₂ := ε₁) (e₃ := T*U*y₅) (l := l) (q := peakLoss*(√((P:ℝ)/Nb) - 1) - ε₁)
    (τ := fun σ => ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K σ f) 0 (k*(N*m)) ∂gaussLaw) hb0
    (fun σ _ => best_le σ) (by have : 0 ≤ 1-x := by linarith
                               positivity) (by positivity) hε₁0.le (by positivity) hl0.le
    (Finset.sum_nonneg fun c _ => levelKink_nonneg hsU.le _ _ _ _ _ _ _ _)
    (Finset.sum_nonneg fun t _ => pm_nonneg _ _ _ _ _ _) (H1 k P Nb B hB) rfl rfl hV ?_ hS ?_
    (fun _ _ => rfl) two
  · refine mean_num (b := kinkLim) (PL := peakLoss) (g := √((P:ℝ)/Nb)) (Q := Q) (τ := τ) hsq.le hl0.le
      hb hx0.le hx2 rfl ?_ hPL.le hε₁0.le hε₁0.le (e₃ := T*U*y₅) (by positivity) ?_ three
      (by rw [hl]; exact R.kinks) ?_ ?_ ?_ ?_ |>.trans_eq' ?_
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB.mean_gap) hPL.le
    · rw [le_div_iff₀ (by exact_mod_cast hκ)]
      have := Finset.card_nsmul_le_sum (Finset.range (k*P)) _ _ fun σ _ => best_le σ
      rw [Finset.card_range, nsmul_eq_mul] at this
      linarith
    · rw [hε₁]; field_simp; norm_num
    · rw [le_div_iff₀ (by positivity)] at hx3; linarith
    · rw [hy₅]; field_simp; norm_num
    · have n1 : 2*(2*T*(y₁+y₁)) = τ/16 := by rw [hy₁]; field_simp; norm_num
      have n2 : 10*T*U*ε₂ ≤ τ/16 := by
        rw [le_div_iff₀ (by positivity)] at hε₂1; linarith
      have n3 : x'*T*(4/ρ) ≤ τ/16 := by
        rw [le_div_iff₀ (by positivity)] at hx'3
        rw [← mul_div_assoc, div_le_iff₀ hρ]; linarith
      have n4 : ε₂*(2/ρ) ≤ τ/16 := by
        rw [← mul_div_assoc, div_le_iff₀ hρ]; linarith
      have n5 : (2*x'*T+ε₂)*(2/ρ) = x'*T*(4/ρ) + ε₂*(2/ρ) := by ring
      linarith
    · rw [lawC_eq, ← hl, peakLoss]; ring
  · rw [← hl, ← ENNReal.ofReal_mul (by positivity)]
    refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl S.cut) (by positivity)))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · have em : (m:ℝ≥0∞) = ENNReal.ofReal m := (ENNReal.ofReal_natCast m).symm
    rw [em, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hT.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← elN]; ring

end OracleCount.MenuSharp

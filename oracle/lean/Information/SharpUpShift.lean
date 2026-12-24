module

public import Information.SharpUpNoise
public import Information.SharpUpRoute
import Mathlib.Tactic

@[expose] public section

/-! # The gain from N candidate grids with shifts coded by digits -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk
variable {ν p q c M : ℕ}

theorem win_congr {a a' m : ℕ} {g g' : ℕ → ℝ} (h : ∀ j < m, g (a+j) = g' (a'+j)) :
    win a m g = win a' m g' := by
  unfold win
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  rw [sum_congr rfl fun j hj => h j (mem_range.mp hj)]

theorem chunk_congr {b b' s : ℕ} {g g' : ℕ → ℝ} (hs : s < p)
    (h : ∀ j < 2*p*(c+1), g (b+j) = g' (b'+j)) : chunk p c b s g = chunk p c b' s g' := by
  refine sum_congr rfl fun ρ hρ => ?_
  congr 1
  refine win_congr fun j hj => ?_
  have h1 := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (mem_range.mp hρ))
  rw [Nat.mul_succ] at h1
  have h3 : 2*p*(c+1) = 2*(p*c) + 2*p := by ring
  have := h (2*(s+p*ρ)+1+j) (by omega)
  simpa only [← add_assoc] using this

/-- The centered noise of the full bins inside chunks, with the opposite sign. -/
def core (ν p c M : ℕ) (g : ℕ → ℝ) (i : Fin (ν+1)) : ℝ :=
  -∑ u : Fin (p^(ν+1)), ∑ m ∈ range M,
    cen (fun s : Fin p => chunk p c ((u*M+m)*(2*p*(c+1))) s g) (dig ν p u i)

/-- Variance of the core per chunk. -/
def coreVar (ν p c : ℕ) : ℝ :=
  (p:ℝ)^ν * (∑ s : Fin p, chunkCov p c s s - (p:ℝ)⁻¹ * ∑ s : Fin p, ∑ t : Fin p, chunkCov p c s t)

theorem far_chunks {u v C : ℕ} (h : u ≠ v) : u*C + C ≤ v*C ∨ v*C + C ≤ u*C := by
  rcases lt_or_gt_of_ne h with h | h
  · left; have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt h); rwa [Nat.succ_mul] at this
  · right; have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt h); rwa [Nat.succ_mul] at this

theorem core_limit (ν : ℕ) (hp : 0 < p) (c : ℕ) :
    Tendsto (fun M : ℕ => ∫ g, (√M)⁻¹ * top (core ν p c M g) ∂gaussLaw) atTop
      (𝓝 (√(coreVar ν p c) * emax ν)) := by
  classical
  let q := p^(ν+1)
  let C := 2*p*(c+1)
  have hq : 0 < q := by positivity
  have hC : 0 < C := by positivity
  let ext (x : Fin (q*C) → ℝ) (l : ℕ) : ℝ := if h : l < q*C then x ⟨l,h⟩ else 0
  let V (x : Fin (q*C) → ℝ) (i : Fin (ν+1)) : ℝ :=
    -∑ u : Fin q, cen (fun s : Fin p => chunk p c (u*C) s (ext x)) (dig ν p u i)
  have hin (u : Fin q) {j : ℕ} (hj : j < C) : u*C + j < q*C := by
    have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt u.2)
    rw [Nat.succ_mul] at this; omega
  have hext : Measurable ext := measurable_pi_iff.2 fun l => by
    by_cases h : l < q*C
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  have hcm (b s) : Measurable (chunk p c b s) := by
    unfold chunk
    exact Finset.measurable_sum _ fun ρ _ => (win_measurable _ _).sub_const _
  have hcen (b) (s : Fin p) : Measurable fun g => cen (fun s : Fin p => chunk p c b s g) s := by
    unfold cen
    exact (hcm _ _).sub ((Finset.measurable_sum _ fun t _ => hcm _ _).const_mul _)
  have hV (i) : Measurable fun x => V x i :=
    (Finset.measurable_sum _ fun (u : Fin q) _ => (hcen (u*C) (dig ν p u i)).comp hext).neg
  have eV (g : ℕ → ℝ) (i) : V (fun l => g l) i =
      -∑ u : Fin q, cen (fun s : Fin p => chunk p c (u*C) s g) (dig ν p u i) := by
    simp only [V]
    refine congrArg Neg.neg (sum_congr rfl fun u _ => ?_)
    refine congrArg (fun Y => cen Y (dig ν p u i)) (funext fun s => chunk_congr s.2 fun j hj => ?_)
    simp only [ext, hin u hj, dite_true]
  have nc (b) (s : Fin p) : Nice fun g => cen (fun s : Fin p => chunk p c b s g) s := by
    unfold cen
    exact (nice_chunk _ _ _ _).sub ((Nice.sum univ fun t : Fin p => nice_chunk p c b t).cmul _)
  have mc (b) (s : Fin p) : ∫ g, cen (fun s : Fin p => chunk p c b s g) s ∂gaussLaw = 0 := by
    unfold cen
    rw [integral_sub (nice_chunk _ _ _ _).int
      ((Nice.sum univ fun t : Fin p => nice_chunk p c b t).cmul _).int, integral_const_mul,
      integral_finsetSum _ fun t _ => (nice_chunk _ _ _ _).int, chunk_mean hp]
    simp [chunk_mean hp]
  let σ (M m : ℕ) (l : Fin (q*C)) : ℕ :=
    if m < M then (l/C*M+m)*C + l%C else (q*m+l/C)*C + l%C
  have hσ (M) : Function.Injective fun x : ℕ × Fin (q*C) => σ M x.1 x.2 := by
    rintro ⟨m,l⟩ ⟨m',l'⟩ h
    have hl : l/C < q := (Nat.div_lt_iff_lt_mul hC).mpr l.2
    have hl' : l'/C < q := (Nat.div_lt_iff_lt_mul hC).mpr l'.2
    have hr := Nat.mod_lt l hC
    have hr' := Nat.mod_lt l' hC
    let y := if m < M then l/C*M+m else q*m+l/C
    let y' := if m' < M then l'/C*M+m' else q*m'+l'/C
    have h1 : y*C + l%C = y'*C + l'%C := by
      have e1 : σ M m l = y*C + l%C := by simp only [σ, y]; split_ifs <;> rfl
      have e2 : σ M m' l' = y'*C + l'%C := by simp only [σ, y']; split_ifs <;> rfl
      rw [← e1, ← e2]; exact h
    have h2 : y = y' := by
      have := congrArg (· / C) h1
      simpa [Nat.mul_comm _ C, Nat.mul_add_div hC, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    have h3 : (l:ℕ)%C = l'%C := by rw [h2] at h1; omega
    have b1 {u m : ℕ} (hu : u < q) (hm : m < M) : u*M+m < q*M := by
      have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hu); rw [Nat.succ_mul] at this; omega
    have b2 {u m : ℕ} (hm : ¬ m < M) : q*M ≤ q*m+u :=
      (Nat.mul_le_mul_left q (not_lt.mp hm)).trans (Nat.le_add_right _ _)
    have h4 : m = m' ∧ (l:ℕ)/C = l'/C := by
      simp only [y, y'] at h2
      split_ifs at h2 with a b b
      · have hM : 0 < M := by omega
        have u1 := congrArg (· % M) h2
        have u2 := congrArg (· / M) h2
        simp only [Nat.mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b,
          Nat.mul_add_div hM, Nat.div_eq_of_lt a, Nat.div_eq_of_lt b, add_zero] at u1 u2
        exact ⟨u1,u2⟩
      · have := b1 hl a; have := b2 (u := l'/C) b; omega
      · have := b1 hl' b; have := b2 (u := l/C) a; omega
      · have u1 := congrArg (· % q) h2
        have u2 := congrArg (· / q) h2
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl',
          Nat.mul_add_div hq, Nat.div_eq_of_lt hl, Nat.div_eq_of_lt hl', add_zero] at u1 u2
        exact ⟨u2,u1⟩
    refine Prod.ext h4.1 (Fin.ext ?_)
    rw [← Nat.div_add_mod (l:ℕ) C, ← Nat.div_add_mod (l':ℕ) C, h3, h4.2]
  have hs : 0 ≤ coreVar ν p c := by
    refine le_trans ?_ (chunk_var hp ν)
    have h1 : (1:ℝ) ≤ (p:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp)
    have := inv_le_one_of_one_le₀ h1
    have : 0 ≤ 1-((p:ℝ)^2)⁻¹ := by linarith
    positivity
  have key := clt_top (V := V) hV
    (fun i => by
      simp only [eV]
      simpa only [neg_one_mul] using (Nice.sum univ fun u : Fin q => nc (u*C) (dig ν p u i)).cmul (-1))
    (fun i => by
      simp only [eV]
      rw [integral_neg, integral_finsetSum _ fun u _ => (nc _ _).int]
      simp only [mc, sum_const_zero, neg_zero])
    hs
    (fun i j => by
      simp only [eV]
      exact dig_cov hp (Y := fun u s => chunk p c (u*C) s) (fun u s => nice_chunk _ _ _ _)
        (R := fun s t => chunkCov p c s t) (fun u v s t => by
          split_ifs with h
          · subst h; exact chunk_cov hp _ _ _
          · exact chunk_far hp s.2 t.2 (far_chunks fun e => h (Fin.ext e))) i j)
    (τ := σ) hσ
  refine key.congr fun M => integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  congr 2
  ext i
  simp only [core, V, sum_neg_distrib]
  rw [sum_comm]
  refine congrArg Neg.neg (sum_congr rfl fun u _ => sum_congr rfl fun m hm => ?_)
  refine congrArg (fun Y => cen Y (dig ν p u i)) (funext fun s => chunk_congr s.2 fun j hj => ?_)
  have e1 : (u*C+j)/C = u := by
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hj, add_zero]
  have e2 : (u*C+j)%C = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [ext, hin u hj, dite_true, σ, mem_range.mp hm, ite_true, e1, e2]
  rfl

/-- Mean absolute value of a sum of centered noises of disjoint windows. -/
theorem win_sum_dev {ι : Type*} (s : Finset ι) (a : ι → ℕ) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i + m ≤ a j ∨ a j + m ≤ a i) :
    ∫ g, |∑ i ∈ s, (win (a i) m g - 1)| ∂gaussLaw ≤ √(2*s.card) := by
  classical
  have n1 : Nice fun g => ∑ i ∈ s, (win (a i) m g - 1) :=
    Nice.sum s fun i => (nice_win _ _).sub (Nice.const 1)
  have n (a b : ℕ) : Integrable (fun g => (win a m g - 1) * (win b m g - 1)) gaussLaw :=
    (((nice_win _ _).sub (Nice.const 1)).mul ((nice_win _ _).sub (Nice.const 1))).int
  have h2 : ∫ g, (∑ i ∈ s, (win (a i) m g - 1))^2 ∂gaussLaw = 2*s.card := by
    simp only [pow_two, sum_mul_sum]
    rw [integral_finsetSum _ fun ρ _ => integrable_finsetSum _ fun σ _ => n _ _]
    have : ∀ i ∈ s, ∫ g, ∑ j ∈ s, (win (a i) m g - 1) * (win (a j) m g - 1) ∂gaussLaw = 2 := by
      intro i hi
      rw [integral_finsetSum _ fun σ _ => n _ _, sum_eq_single_of_mem i hi]
      · rw [win_cov _ _ hm hm, ovl_self]
        have : (m:ℝ) ≠ 0 := by positivity
        field_simp
      · intro j hj hne
        rw [win_cov _ _ hm hm, ovl_disjoint (h i hi j hj hne.symm)]; simp
    rw [sum_congr rfl this]; simp [mul_comm]
  have hnn : 0 ≤ ∫ g, |∑ i ∈ s, (win (a i) m g - 1)| ∂gaussLaw := integral_nonneg fun _ => abs_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  rw [← h2]
  let A := ∫ g, |∑ i ∈ s, (win (a i) m g - 1)| ∂gaussLaw
  have i1 := n1.int.abs
  have i2 : Integrable (fun g => (∑ i ∈ s, (win (a i) m g - 1))^2) gaussLaw := (n1.pow 2).int
  have h3 := integral_mono (μ := gaussLaw)
    ((i1.const_mul (2*A)).sub (integrable_const (A^2))) i2 (fun g => by
      have := sq_nonneg (|∑ i ∈ s, (win (a i) m g - 1)| - A)
      have := sq_abs (∑ i ∈ s, (win (a i) m g - 1))
      simp only [Pi.sub_apply]
      nlinarith)
  rw [integral_sub' (i1.const_mul _) (integrable_const _), integral_const_mul] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  change 2*A*A - A^2 ≤ _ at h3
  change A^2 ≤ _
  linarith

end OracleCount.Information

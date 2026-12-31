module

public import MenuSharp.Counting
import Mathlib.Tactic

/-! # The number of windows with a bad knot

`bad_count`: on one path the number of windows for which `BadCalm` holds is at most the sum of three
terms: the difference of the slopes of K and of the reference, the cost of K, and the oscillation of
the path on blocks of 2H cells. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst lo hi wid cellSlope tot_cst Slp)

variable {k N M : ℕ} {f : ℕ → ℝ} {d e ρ Y η η₁ Λ : ℝ} {K : Finset ℕ}

theorem path_sgn (b : Bool) (d : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    SharpCount.Mesh.path d (sgn b f) x = (if b then 1 else -1)*SharpCount.Mesh.path d f x := by
  cases b
  · simp [sgn, path_neg']
  · simp [sgn]

theorem abs_sgn (b : Bool) (x : ℝ) : |(if b then 1 else -1)*x| = |x| := by cases b <;> simp

theorem cellSlope_sgn (b : Bool) (d : ℝ) (f : ℕ → ℝ) (K : Finset ℕ) (y H : ℕ) :
    cellSlope d (SharpCount.Mesh.path d (sgn b f)) K y H =
      (if b then 1 else -1)*cellSlope d (SharpCount.Mesh.path d f) K y H := by
  simp only [cellSlope, Slp, SharpCount.Mesh.slp, path_sgn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem calm_sgn {P : Finset ℕ} {p H R : ℕ} (b : Bool) (h : Calm d f k M P K p H R η η₁ Λ) :
    Calm d (sgn b f) k M P K p H R η η₁ Λ where
  osc := fun x y h1 h2 h3 h4 => by
    rw [path_sgn, path_sgn, ← mul_sub, abs_sgn]; exact h.osc x y h1 h2 h3 h4
  inc := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_)) h.inc
    rw [cellSlope_sgn, cellSlope_sgn, ← mul_sub, abs_sgn]
  bins := h.bins

/-- The mild knots of all windows and both signs are far apart. -/
theorem mild_family {R : ℕ} {P : Finset ℕ} {g : ℕ → ℝ} (hd : 0 < d)
    (hR : 4*(R*d) ≤ ρ) {I : Finset (ℕ × Bool)} {i p j : ℕ × Bool → ℕ}
    (h : ∀ y ∈ I, Mild (k*d) ρ Y P (y.1*N) N (sgn y.2 g) (i y) (p y) (j y)) :
    Apart I (fun y => k*p y) (4*R) := by
  have far {y y' : ℕ × Bool} (hy : y ∈ I) (hy' : y' ∈ I) (hpp : p y < p y') :
      k*p y + 4*R ≤ k*p y' := by
    have m1 := h y hy; have m2 := h y' hy'
    have h1 : j y ≤ p y' := (m1.2.1.2.2.2 _ m2.1.2.1).resolve_left (by omega)
    have h2 : (j y:ℝ) ≤ p y' := by exact_mod_cast h1
    have h3 : (k:ℝ)*d*((j y:ℝ)-p y) ≤ k*d*((p y':ℝ)-p y) := by gcongr
    have h4 := m1.2.2.2.2.2.1
    have h5 : (4*R:ℝ)*d ≤ (k*p y' - k*p y:ℝ)*d := by linarith
    have h6 := le_of_mul_le_mul_right h5 hd
    have : ((k*p y+4*R:ℕ):ℝ) ≤ (k*p y':ℕ) := by push_cast; linarith
    exact_mod_cast this
  intro y hy y' hy' hne
  rcases lt_trichotomy (p y) (p y') with h1 | h1 | h1
  · exact Or.inl (far hy hy' h1)
  · exfalso
    have m1 := h y hy; have m2 := h y' hy'
    have q1 := m1.2.2.1; have q2 := m1.2.2.2.1
    have q3 := m2.2.2.1; have q4 := m2.2.2.2.1
    rw [← h1] at q3 q4
    have hc : y.1 = y'.1 := by
      by_contra hc
      rcases Nat.lt_or_gt_of_ne hc with h2 | h2
      · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h2); rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h2); rw [Nat.succ_mul] at this; omega
    have hb : y.2 ≠ y'.2 := fun hb => hne (Prod.ext hc hb)
    have n1 := m1.1; have n2 := m1.2.1; have n3 := m2.1; have n4 := m2.2.1
    rw [← h1] at n3 n4
    have e1 : i y = i y' := by rw [← n1.left_lo.1, n3.left_lo.1]
    have e2 : j y = j y' := by rw [← n2.right_lo.2, n4.right_lo.2]
    have k1 := m1.2.2.2.2.2.2.2.2.2
    have k2 := m2.2.2.2.2.2.2.2.2.2
    rw [← e1, ← e2, ← h1] at k2
    cases hb1 : y.2 <;> cases hb2 : y'.2
    · exact hb (hb1.trans hb2.symm)
    · rw [hb1] at k1; rw [hb2] at k2
      simp only [sgn, Bool.false_eq_true, ite_false, ite_true, kink_neg] at k1 k2; linarith
    · rw [hb1] at k1; rw [hb2] at k2
      simp only [sgn, Bool.false_eq_true, ite_false, ite_true, kink_neg] at k1 k2; linarith
    · exact hb (hb1.trans hb2.symm)
  · exact Or.inr (far hy' hy h1)

theorem chain_sgn (b : Bool) (δ e : ℝ) (M : ℕ) (g : ℕ → ℝ) :
    chain δ e ∅ M (sgn b g) = chain δ e ∅ M g := by
  cases b
  · exact chain_neg _ _ _ _ _
  · rfl

open scoped Classical in
/-- **The number of windows with a bad knot.** -/
theorem bad_count {H R m : ℕ} (hM : 0 < M) (hd : 0 < d) (hR : 4*(R*d) ≤ ρ) (hH : 0 < H)
    (hHR : 2*H ≤ R) (hΛ : 2*(R*d) ≤ Λ) (hη : 0 < η) (hη₁ : 0 < η₁) (hK : Part K (k*M)) {Z : ℕ → ℝ}
    (hZ : ∀ c, 0 ≤ Z c) (hb : ∀ c x y, 2*H*c ≤ x → x ≤ y → y ≤ 2*H*c + 4*H →
      |SharpCount.Mesh.path d f x - SharpCount.Mesh.path d f y| ≤ Z c) :
    (((Finset.range m ×ˢ (Finset.univ : Finset Bool)).filter fun y =>
        BadCalm d e ρ Y η η₁ Λ k N M H R K y.1 (sgn y.2 f)).card : ℝ) ≤
      H*d/η₁*cellDiff d (SharpCount.Mesh.path d f) K (spread k (chain (k*d) e ∅ M (groupSum k f))) H
        (k*M/H) + 12/(R*d*Λ^2)*tot (cst d (SharpCount.Mesh.path d f)) K 0 (k*M) +
      1/η^4*∑ c ∈ Finset.range (k*M/(2*H)+1), Z c^4 := by
  have hR0 : 0 < R := by omega
  have hRr : (0:ℝ) < R := by exact_mod_cast hR0
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hΛ0 : 0 < Λ := by have : 0 < R*d := by positivity
                         linarith
  set P := chain (k*d) e ∅ M (groupSum k f) with hP
  set I := (Finset.range m ×ˢ (Finset.univ : Finset Bool)).filter fun y =>
        BadCalm d e ρ Y η η₁ Λ k N M H R K y.1 (sgn y.2 f) with hI
  have data : ∀ y : ℕ × Bool, ∃ i p j, y ∈ I →
      Mild (k*d) ρ Y P (y.1*N) N (sgn y.2 (groupSum k f)) i p j ∧ ¬ Calm d f k M P K p H R η η₁ Λ := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨i, p, j, h1, h2⟩ := (Finset.mem_filter.1 hy).2
      rw [group_sgn, chain_sgn] at h1 h2
      exact ⟨i, p, j, fun _ => ⟨h1, fun h => h2 (calm_sgn y.2 h)⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hy⟩
  choose i p j hdat using data
  have ap := mild_family (I := I) hd hR fun y hy => (hdat y hy).1
  have hPm (y) (hy : y ∈ I) : k*p y + R ≤ k*M := by
    have m1 := (hdat y hy).1
    have h1 : j y ≤ M := (chain_part (k*d) e ∅ hM (groupSum k f)).2.2 _ m1.2.1.2.1
    have h2 : (j y:ℝ) ≤ M := by exact_mod_cast h1
    have h3 : (k:ℝ)*d*((j y:ℝ)-p y) ≤ k*d*((M:ℝ)-p y) := by gcongr
    have h4 := m1.2.2.2.2.2.1
    have h5 : (R:ℝ)*d ≤ (k*M - k*p y:ℝ)*d := by nlinarith
    have h6 := le_of_mul_le_mul_right h5 hd
    have : ((k*p y+R:ℕ):ℝ) ≤ (k*M:ℕ) := by push_cast; linarith
    exact_mod_cast this
  set W := SharpCount.Mesh.path d f
  let w (c : ℕ) : ℝ := |cellSlope d W K (c*H) H - cellSlope d W (spread k P) (c*H) H|
  let I₁ := I.filter fun y => η₁ ≤ ∑ c ∈ nearCells H R (k*M/H) (k*p y), w c
  let I₂ := I.filter fun y => ∃ x, k*p y ≤ x + R ∧ x < k*p y + R ∧ Λ < wid d (lo K x) (hi K x)
  let I₃ := I.filter fun y => ∃ x x', k*p y ≤ x + R ∧ x ≤ x' ∧ x' ≤ k*p y + R ∧ x' ≤ x + 2*H ∧
    η < |W x - W x'|
  have sub (Q : ℕ × Bool → Prop) (D : ℕ) (hD : D ≤ 4*R) : Apart (I.filter Q) (fun y => k*p y) D := by
    intro y hy y' hy' hne
    rcases ap y (Finset.mem_filter.1 hy).1 y' (Finset.mem_filter.1 hy').1 hne with h | h
    · left; dsimp only at h ⊢; omega
    · right; dsimp only at h ⊢; omega
  have cover : I ⊆ I₁ ∪ I₂ ∪ I₃ := by
    intro y hy
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine (hdat y hy).2 ⟨fun x x' a1 a2 a3 a4 => ?_, ?_, fun x a1 a2 => ?_⟩
    · by_contra h; exact h3 (Finset.mem_filter.2 ⟨hy, x, x', a1, a2, a3, a4, not_le.1 h⟩)
    · by_contra h; exact h1 (Finset.mem_filter.2 ⟨hy, (not_le.1 h).le⟩)
    · by_contra h; exact h2 (Finset.mem_filter.2 ⟨hy, x, a1, a2, not_le.1 h⟩)
  have c1 : (I₁.card:ℝ)*η₁ ≤ ∑ c ∈ Finset.range (k*M/H), w c :=
    count_near (P := fun y => k*p y) hH (sub _ _ (by omega)) (fun c => abs_nonneg _)
      fun y hy => (Finset.mem_filter.1 hy).2
  have c2 : (I₂.card:ℝ)*(R*d*Λ^2) ≤ 12*tot (cst d W) K 0 (k*M) :=
    count_long (P := fun y => k*p y) hd hR0 hΛ hK (sub _ _ le_rfl)
      (fun y hy => hPm y (Finset.mem_filter.1 hy).1) fun y hy => (Finset.mem_filter.1 hy).2
  have c3 : (I₃.card:ℝ)*η^4 ≤ ∑ c ∈ Finset.range (k*M/(2*H)+1), Z c^4 :=
    count_osc (P := fun y => k*p y) hH hHR (sub _ _ le_rfl)
      (fun y hy => hPm y (Finset.mem_filter.1 hy).1) hZ hb hη.le fun y hy => (Finset.mem_filter.1 hy).2
  have c4 : (I.card:ℝ) ≤ I₁.card + I₂.card + I₃.card := by
    have h1 := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le I₁ I₂
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  have e1 : ∑ c ∈ Finset.range (k*M/H), w c = H*d*cellDiff d W K (spread k P) H (k*M/H) := by
    rw [cellDiff, ← Finset.sum_div]; field_simp; rfl
  rw [e1, ← le_div_iff₀ hη₁] at c1
  rw [← le_div_iff₀ (by positivity)] at c2 c3
  refine c4.trans (add_le_add (add_le_add (c1.trans (le_of_eq ?_)) (c2.trans (le_of_eq ?_)))
    (c3.trans (le_of_eq ?_))) <;> ring

end OracleCount.MenuSharp

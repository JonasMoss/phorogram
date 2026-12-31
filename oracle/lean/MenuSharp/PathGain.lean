module

public import MenuSharp.WindowGain
public import MenuSharp.SwapAll
public import PhiFinite.SumsNeg
import Mathlib.Tactic

/-! # The gains of all windows on one path

A window can have a knot with a positive kink of f or of -f. `GoodAt` lists what `window_gain`
needs. Two knots of the reference with long bins are far apart, so the replacements are disjoint and
the gains add up (`path_gain`). -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite SharpCount.Mesh

variable {k N M : ℕ} {f : ℕ → ℝ} {d e ρ Y : ℝ} {K : Finset ℕ}

/-- f or -f. -/
def sgn (b : Bool) (f : ℕ → ℝ) : ℕ → ℝ := if b then f else -f

theorem group_neg (k : ℕ) (f : ℕ → ℝ) : groupSum k (-f) = -groupSum k f := by
  funext p; simp [groupSum, Finset.sum_neg_distrib]

theorem group_sgn (k : ℕ) (b : Bool) (f : ℕ → ℝ) : groupSum k (sgn b f) = sgn b (groupSum k f) := by
  cases b
  · exact group_neg k f
  · rfl

theorem path_neg' (d : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    SharpCount.Mesh.path d (-f) x = -SharpCount.Mesh.path d f x := by
  simp [SharpCount.Mesh.path, Finset.sum_neg_distrib]

theorem Itp_neg (d : ℝ) (f : ℕ → ℝ) (K : Finset ℕ) (x : ℕ) :
    Itp d (SharpCount.Mesh.path d (-f)) K x = -Itp d (SharpCount.Mesh.path d f) K x := by
  simp only [Itp, itp, slp, path_neg']; ring

theorem bins_sgn (b : Bool) (d : ℝ) (f : ℕ → ℝ) (K : Finset ℕ) (l r q : ℕ) :
    twoBins d (SharpCount.Mesh.path d (sgn b f)) l r (Itp d (SharpCount.Mesh.path d (sgn b f)) K l)
      (Itp d (SharpCount.Mesh.path d (sgn b f)) K r) q =
    twoBins d (SharpCount.Mesh.path d f) l r (Itp d (SharpCount.Mesh.path d f) K l)
      (Itp d (SharpCount.Mesh.path d f) K r) q := by
  cases b
  · simp only [sgn, Bool.false_eq_true, ite_false, Itp_neg, path_neg', twoBins]; ring
  · rfl

/-- What a window needs for its gain. The place τ is highest in the window c. -/
structure GoodAt (d e ρ Y η η₁ Λ w T A s Kw : ℝ) (k N M H R J₁ L n : ℕ) (f : ℕ → ℝ) (K : Finset ℕ)
    (c i p j τ : ℕ) : Prop where
  mild : Mild (k*d) ρ Y (chain (k*d) e ∅ M (groupSum k f)) (c*N) N (groupSum k f) i p j
  calm : Calm d f k M (chain (k*d) e ∅ M (groupSum k f)) K p H R η η₁ Λ
  kink : s ≤ kink (k*d) (groupSum k f) i p j
  under : Under (k*d) Kw w (c*N) N (groupSum k f)
  low : c*N ≤ τ
  high : τ < c*N + N
  top : MeshExcess.psum (groupSum k f) τ - MeshExcess.psum (groupSum k f) (c*N) =
    PhiFinite.high (c*N) N (groupSum k f)
  far : ¬ FarEv (3*Kw) (T+4*A) (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d)) (2*k) L J₁ n (τ/2) (k*τ)
    (groupSum (2*k) f) (noise (2*k) f)

/-- Two knots of the reference with long bins are far apart. -/
theorem mild_apart {R : ℕ} {P : Finset ℕ} {a a' : ℕ} {i p j i' p' j' : ℕ} {g g' : ℕ → ℝ}
    (hd : 0 < d) (hρ : 0 < ρ) (hR : 4*(R*d) ≤ ρ) (h : Mild (k*d) ρ Y P a N g i p j)
    (h' : Mild (k*d) ρ Y P a' N g' i' p' j') (hpp : p < p') : k*p + 2*R < k*p' := by
  obtain ⟨-, n2, -, -, -, l2, -⟩ := h
  have h1 : j ≤ p' := (n2.2.2.2 p' h'.1.2.1).resolve_left (by omega)
  have h2 : ((j:ℝ) - p) ≤ (p':ℝ) - p := by
    have : (j:ℝ) ≤ p' := by exact_mod_cast h1
    linarith
  have h3 : (k:ℝ)*d*((j:ℝ)-p) ≤ k*d*((p':ℝ)-p) := by gcongr
  have h4 : 2*(R*d) < k*d*((p':ℝ)-p) := by
    rcases (Nat.cast_nonneg R : (0:ℝ) ≤ R).eq_or_lt with h5 | h5
    · rw [← h5]; linarith
    · have : 0 < R*d := by positivity
      linarith
  have h5 : (2*R:ℝ)*d < (k*p' - k*p:ℝ)*d := by linarith
  have h6 := lt_of_mul_lt_mul_right h5 hd.le
  have : ((k*p+2*R:ℕ):ℝ) < (k*p':ℕ) := by push_cast; linarith
  exact_mod_cast this

/-- **The gains of all windows.** The index is the window and the sign. -/
theorem path_gain {x η η₁ Λ w T A B s Kw : ℝ} {H R z J₁ L n : ℕ}
    (S : Sizes d e ρ Y x η η₁ Λ w T A B s k N H R z J₁ L n) (hKw : 0 ≤ Kw) (hM : 0 < M)
    (hK : Part K (k*M)) (I : Finset (ℕ × Bool)) (i p j τ : ℕ × Bool → ℕ) (μ : ℕ × Bool → ℝ)
    (hG : ∀ y ∈ I, GoodAt d e ρ Y η η₁ Λ w T A s Kw k N M H R J₁ L n (sgn y.2 f) K y.1
      (i y) (p y) (j y) (τ y))
    (hpos : ∀ y ∈ I, ∀ q ∈ K, q ≤ k*τ y + k*(2*J₁+6) → k*τ y ≤ q + k*(2*J₁+6) →
      fineX k (sgn y.2 f) q ≤ fineX k (sgn y.2 f) (k*τ y))
    (hμT : ∀ y ∈ I, μ y ≤ T)
    (hμ : ∀ y ∈ I, ∀ q ∈ K, q ≤ k*τ y + k*(2*J₁+6) → k*τ y ≤ q + k*(2*J₁+6) →
      μ y ≤ fineX k (sgn y.2 f) (k*τ y) - fineX k (sgn y.2 f) q) :
    best (cst d (SharpCount.Mesh.path d f)) 0 (k*M) + ∑ y ∈ I,
      (2*(PhiFinite.kink (k*d) (groupSum k (sgn y.2 f)) (i y) (p y) (j y) - x)*√(k*d)*μ y -
        B*((2*J₁+6:ℕ)*(k*d))) ≤ tot (cst d (SharpCount.Mesh.path d f)) K 0 (k*M) := by
  classical
  have key : ∀ y : ℕ × Bool, ∃ l r q D : ℕ, y ∈ I → k*p y ≤ l + R ∧ r ≤ k*p y + R ∧
      Place d (Λ + 2*(R*d)) K (midp d K) (k*M) l (k*τ y) r q D ∧
        2*(PhiFinite.kink (k*d) (groupSum k (sgn y.2 f)) (i y) (p y) (j y) - x)*√(k*d)*μ y -
          B*((2*J₁+6:ℕ)*(k*d)) ≤
          twoBins d (SharpCount.Mesh.path d f) l r (Itp d (SharpCount.Mesh.path d f) K l)
              (Itp d (SharpCount.Mesh.path d f) K r) q -
            twoBins d (SharpCount.Mesh.path d f) l r (Itp d (SharpCount.Mesh.path d f) K l)
              (Itp d (SharpCount.Mesh.path d f) K r) (k*τ y) - 2*D*d*(Λ + 2*(R*d))^2 := by
    intro y
    by_cases hy : y ∈ I
    swap
    · exact ⟨0, 0, 0, 0, fun h => absurd h hy⟩
    have g := hG y hy
    have hL : 2*L ≤ τ y := by
      have h1 := g.under.1
      have hk0 : (0:ℝ) < k := by exact_mod_cast S.hk
      have h2 : k*d*(2*L+2) ≤ k*d*((y.1*N:ℕ):ℝ) := S.hL.trans h1
      have h3 := le_of_mul_le_mul_left h2 (mul_pos hk0 S.hd)
      have : ((2*L+2:ℕ):ℝ) ≤ (y.1*N:ℕ) := by push_cast; push_cast at h3; linarith
      have h4 : 2*L+2 ≤ y.1*N := by exact_mod_cast this
      have := g.low
      omega
    obtain ⟨l, r, q, D, h1, h2, h3, h4⟩ := window_gain S hKw hM rfl hK g.mild g.calm g.kink g.under
      g.low g.high g.top hL g.far (hpos y hy)
    refine ⟨l, r, q, D, fun _ => ⟨h1, h2, h3, ?_⟩⟩
    have h5 := h4 (μ y) (hμT y hy) (hμ y hy)
    rw [bins_sgn, bins_sgn] at h5
    exact h5
  choose l r q D h using key
  have apart : ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → r y < l y' ∨ r y' < l y := by
    intro y hy y' hy' hne
    obtain ⟨a1, a2, -, -⟩ := h y hy
    obtain ⟨b1, b2, -, -⟩ := h y' hy'
    have m1 := (hG y hy).mild
    have m2 := (hG y' hy').mild
    have eP (b : Bool) : chain (k*d) e ∅ M (groupSum k (sgn b f)) = chain (k*d) e ∅ M (groupSum k f) := by
      rw [group_sgn]
      cases b
      · exact chain_neg _ _ _ _ _
      · rfl
    rw [eP] at m1 m2
    rcases lt_trichotomy (p y) (p y') with h1 | h1 | h1
    · left; have := mild_apart S.hd S.hρ S.hR m1 m2 h1; omega
    · exfalso
      have hc : y.1 = y'.1 := by
        have q1 := m1.2.2.1; have q2 := m1.2.2.2.1
        have q3 := m2.2.2.1; have q4 := m2.2.2.2.1
        rw [← h1] at q3 q4
        by_contra hc
        rcases Nat.lt_or_gt_of_ne hc with h2 | h2
        · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h2); rw [Nat.succ_mul] at this; omega
        · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h2); rw [Nat.succ_mul] at this; omega
      have hb : y.2 ≠ y'.2 := fun hb => hne (Prod.ext hc hb)
      -- the same knot has the same neighbours, and the kinks have different signs
      have n1 := m1.1; have n2 := m1.2.1; have n3 := m2.1; have n4 := m2.2.1
      rw [← h1] at n3 n4
      have e1 : i y = i y' := by rw [← n1.left_lo.1, n3.left_lo.1]
      have e2 : j y = j y' := by rw [← n2.right_lo.2, n4.right_lo.2]
      have k1 := m1.2.2.2.2.2.2.2.2.2
      have k2 := m2.2.2.2.2.2.2.2.2.2
      rw [← e1, ← e2, ← h1] at k2
      rw [group_sgn] at k1 k2
      cases hb1 : y.2 <;> cases hb2 : y'.2
      · exact hb (hb1.trans hb2.symm)
      · rw [hb1] at k1; rw [hb2] at k2
        simp only [sgn, Bool.false_eq_true, ite_false, ite_true, kink_neg] at k1 k2; linarith
      · rw [hb1] at k1; rw [hb2] at k2
        simp only [sgn, Bool.false_eq_true, ite_false, ite_true, kink_neg] at k1 k2; linarith
      · exact hb (hb1.trans hb2.symm)
    · right; have := mild_apart S.hd S.hρ S.hR m2 m1 h1; omega
  have h1 := swap_gain (W := SharpCount.Mesh.path d f) S.hd hK I apart fun y hy => (h y hy).2.2.1
  refine le_trans ?_ h1
  have h2 := Finset.sum_le_sum fun y hy => (h y hy).2.2.2
  linarith

end OracleCount.MenuSharp

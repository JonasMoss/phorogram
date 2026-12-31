module
public import GridCounts.StableCellChain
public import GridCounts.TieMinimum
import Mathlib.Tactic

/-! # Short bins force a chain of similar heights

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A route with gaps at most D cannot skip a closed interval of length D.
Use the Lipschitz bound on its knots to compare the two visited heights
in each of the pair tests.
-/

open Real Set
@[expose] public section
namespace OracleCount.GridCone

private theorem cell_knot {x : ℕ → ℝ} {b D : ℝ} {i k : ℕ} (hD : 0 < D)
    (hik : i ≤ k) (hl : x i ≤ b) (hr : b ≤ x k)
    (hw : ∀ v, i ≤ v → v < k → x (v+1)-x v ≤ D) :
    ∃ v ≤ k, x v ∈ Icc b (b+D) := by
  induction k, hik using Nat.le_induction with
  | base => exact ⟨i,le_rfl,hr,hl.trans (le_add_of_nonneg_right hD.le)⟩
  | succ k hik ih =>
    by_cases hb : b ≤ x k
    · obtain ⟨v,hv,h⟩ := ih hb (fun v hv h => hw v hv (Nat.lt_succ_of_lt h))
      exact ⟨v,Nat.le_succ_of_le hv,h⟩
    exact ⟨k+1,le_rfl,hr,by linarith only [hb,hw k hik (Nat.lt_succ_self k)]⟩

theorem Route.cell_cross {u l r D a C : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ} {m j i k : ℕ}
    (hx : Route (latticeSites 0 u) l r x j) (hD : 0 < D) (hC : 0 < C)
    (hc : C*(m*(65537*D)) ≤ √D)
    (hs : ∀ i ≤ j, ∀ v ≤ j, |W (x i)-W (x v)| ≤ C*|x i-x v|)
    (hik : i ≤ k) (hk : k ≤ j) (hl : x i ≤ a) (hr : a + m*(65537*D) ≤ x k)
    (hw : ∀ v, i ≤ v → v < k → x (v+1)-x v ≤ D) : cellChain u a D m W := by
  intro n hn
  let b := a+n*(65537*D)
  have hb : a ≤ b := le_add_of_nonneg_right (by positivity)
  have he : b+65537*D ≤ a+m*(65537*D) := by
    unfold b
    rw [add_assoc,← add_one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)) _
  have hit (t : ℝ) (ht : a ≤ t) (ht' : t ≤ b+65537*D) :
      ∃ v ≤ j, x v ∈ latticeSites 0 u ∩ Icc t (t+D) := by
    obtain ⟨v,hv,h⟩ := cell_knot hD hik (hl.trans ht) (ht'.trans (he.trans hr)) hw
    exact ⟨v,hv.trans hk,hx.mem _ (hv.trans hk),h⟩
  obtain ⟨z,hz,hz'⟩ := hit b hb (by linarith only [hD])
  obtain ⟨v,hv,hv'⟩ := hit (b+65536*D) (by linarith only [hb,hD]) (by linarith only [hD])
  rw [show b+65536*D+D = b+65537*D by ring] at hv'
  refine ⟨x z,hz',x v,hv',(hs v hv z hz).trans ((mul_le_mul_of_nonneg_left ?_ hC.le).trans hc)⟩
  apply abs_le.mpr
  constructor <;> linarith only [hb,he,hD,hz'.2.1,hz'.2.2,hv'.2.1,hv'.2.2]

end OracleCount.GridCone

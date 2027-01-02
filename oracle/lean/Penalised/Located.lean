module

public import Penalised.Pin
public import Penalised.Cancel
import Mathlib.Tactic

/-! A localised optimiser supplies a common cut by the deterministic tent inequality.
No measurability of the optimiser or its surrounding lists is needed. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

/-- One optimiser visits the three kink neighbourhoods consecutively. The
location x of its middle cut is not assumed equal to the peak τ. -/
def Located (W : Path) (θ p q : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  q < 1 ∧ ∃ (M A B c r a x b : ℝ) (y : ℝ → ℝ) (left right : List Bin),
    0 < M ∧ (∀ t, observation W (θ/(1-q)) t = M * y t + A*t + B) ∧
    r ≤ 1/32 ∧ |a-(c-3/2)| ≤ r ∧ |x-c| ≤ r ∧ |b-(c+3/2)| ≤ r ∧ |τ-c| ≤ r ∧
    (∀ t : ℝ, |t-c| ≤ 2 → |y t - tent c t| ≤ 1/32) ∧
    (∀ t : ℝ, |t-c| ≤ r → |τ-t|/3 ≤ y τ - y t) ∧
    Tiles 0 a left ∧ Tiles b n right ∧
    value (θ/(1-q)) (p/(1-q)) 0 n W =
      total (cost W (θ/(1-q)) (p/(1-q)) 0) (left ++ [(a,x),(x,b)] ++ right)

theorem Located.attainsCut {W : Path} {θ p q τ : ℝ} {n : ℕ} (h : Located W θ p q n τ) :
    AttainsCut W (θ/(1-q)) (p/(1-q)) 0 n τ := by
  obtain ⟨hq,M,A,B,c,r,a,x,b,y,left,right,hM,hy,hr,ha,hx,hb,ht,hclose,hpeak,hl,hh,he⟩ := h
  have hpin : x = τ := by
    apply surrogate_middle_forced (p := p) hq hM hy hr ha hx hb ht hclose hpeak hl hh
    intro k hk
    rw [total_surrogate_scale W θ p hq.ne, total_surrogate_scale W θ p hq.ne, ← he]
    exact mul_le_mul_of_nonneg_left (value_le _ _ _ W hk) (sub_nonneg.mpr hq.le)
  subst τ
  have hax : a + 1 ≤ x := by linarith [(abs_le.mp ha).2, (abs_le.mp hx).1]
  have hxb : x + 1 ≤ b := by linarith [(abs_le.mp hb).1, (abs_le.mp hx).2]
  exact ⟨_, ⟨left ++ [(a,x)], (x,b)::right, hl.join (.cons hax (.nil _)),
    .cons hxb hh, by simp⟩, he⟩

/-- The same physical peak works in all four comparisons for every tilt. -/
def FourLocated (θ p : ℝ) (n : ℕ) (W : Path) : Prop :=
  ∃ τ : ℝ, ∀ q : ℝ, |q| ≤ 1/4 →
    Located W θ p q (n+2) τ ∧ Located W θ p q (n+1) τ ∧
    Located (shift 1 W) θ p q (n+1) (τ-1) ∧ Located (shift 1 W) θ p q n (τ-1)

theorem FourLocated.good {θ p : ℝ} {n : ℕ} {W : Path} (h : FourLocated θ p n W) :
    Good θ p n W := by
  obtain ⟨τ,hτ⟩ := h
  refine ⟨τ, fun q hq => ?_⟩
  obtain ⟨a,b,c,d⟩ := hτ q hq
  exact ⟨a.attainsCut, b.attainsCut, c.attainsCut, d.attainsCut⟩

end OracleCount.Penalised.Local

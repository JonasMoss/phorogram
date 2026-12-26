module
public import Penalised.Energy
import Mathlib.Tactic

/-! Remove the affine part of the drift before comparing fits. The
resulting score inequality applies on the whole horizon. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def BestEnergy (y : ℝ → ℝ) (P L R : ℝ) (l : List Bin) : Prop :=
  ∀ k, Tiles L R k →
    total (energy y) k - P * k.length ≤ total (energy y) l - P * l.length

theorem Tiles.rescale {a b : ℝ} {l : List Bin} (hl : Tiles a b l)
    (W : Path) (θ p M A B : ℝ) (y : ℝ → ℝ)
    (hy : ∀ x, observation W θ x = M*y x + A*x + B) :
    total (score W θ p) l =
      M^2 * total (energy y) l - p * l.length + 2*M*A*(y b-y a) + A^2*(b-a) := by
  induction hl with
  | nil => simp [total]
  | @cons a b d l hab ht ih =>
    have he : score W θ p (a,b) =
        M^2 * energy y (a,b) - p + 2*M*A*(y b-y a) + A^2*(b-a) := by
      simp only [score,energy,hy]
      have h : 0 < b-a := by linarith
      field_simp
      ring
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [he,ih]
    ring

theorem best_energy {n : ℕ} {l : List Bin} {θ p M A B : ℝ} {W : Path}
    (hl : Tiles 0 n l) (he : value θ p 0 n W = total (cost W θ p 0) l)
    (hm : 0 < M) (y : ℝ → ℝ) (hy : ∀ x, observation W θ x = M*y x + A*x + B) :
    BestEnergy y (p/M^2) 0 n l := by
  intro k hk
  have h := (score_le_best hk θ p W).trans_eq (score_eq_best hl he.symm).symm
  rw [hk.rescale W θ p M A B y hy, hl.rescale W θ p M A B y hy] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hm)).mp
  rw [mul_sub,mul_sub,← mul_assoc _ (_ / _) _,mul_div_cancel₀ _ (sq_pos_of_pos hm).ne',
    ← mul_assoc _ (_ / _) _,mul_div_cancel₀ _ (sq_pos_of_pos hm).ne']
  linarith

def recentered (W : Path) (θ M u K x : ℝ) :=
  (W x-K)/M + θ/(2*M)*(x-u)^2

theorem recentered_eq (W : Path) (θ u K : ℝ) {M : ℝ} (hm : 0 < M) (x : ℝ) :
    observation W θ x = M * recentered W θ M u K x + (θ*u)*x + (K-θ*u^2/2) := by
  unfold observation recentered
  field_simp
  ring

theorem recentered_tube {W : Path} {θ M u K ε q : ℝ}
    (hs : SmallDrift θ M ε) (hq : |q| ≤ 1/4)
    (h : ∀ t, 1 ≤ t → t ≤ 11 → |(W (u+t)-K)/M - tent 6 t| ≤ ε)
    {x : ℝ} (hx : u+1 ≤ x) (hx' : x ≤ u+11) :
    |recentered W (θ/(1-q)) M u K x - tent (u+6) x| ≤ 2*ε := by
  have hc := h (x-u) (by linarith) (by linarith)
  rw [show u+(x-u) = x by ring, show tent 6 (x-u) = tent (u+6) x by
    unfold tent; rw [show x-u-6 = x-(u+6) by ring]] at hc
  have hd : |θ/(1-q)/(2*M)*(x-u)^2| ≤ ε := by
    have hu : (x-u)^2 ≤ 144 := by nlinarith
    rw [abs_mul,abs_of_nonneg (sq_nonneg (x-u))]
    nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg (θ/(1-q)/(2*M))), hs.bound hq]
  unfold recentered
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add hc hd).trans (by linarith))

end OracleCount.Penalised.Local

module

public import RegularSecond.LineGap.Transfer
public import RegularSecond.LineGap.Tail

/-! # The loss of a grid through its mesh point -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f g g' : ℝ → ℝ} {n N M R W : ℕ} {j : ℤ} {m F θ₀ : ℝ} {P Q : ℝ × ℝ}

/-- The part of the loss of a mesh grid that comes from the unit interval. -/
def inner (n M W : ℕ) (j : ℤ) (H : ℕ → ℝ) (Q : ℝ × ℝ) : ℝ :=
  Q.1 / n ^ 2 * ∑ k ∈ Finset.Ico (-W : ℤ) W, jump M (1 / Q.1) (Q.2 / Q.1 - j) H k ^ 2

def TameP (g : ℝ → ℝ) (M W : ℕ) (j : ℤ) (Λ Λ' : ℝ) (H : ℕ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Tame g M (Finset.Ico (-W : ℤ) W) Λ Λ' (1 / Q.1) (Q.2 / Q.1 - j) H

theorem loss_close (hf : WeakDensity f) (hn : 0 < n) {Z : Fin n → ℝ} (hp : 0 < pj f j)
    (hg : UnitH1 (bar f j (pj f j)) g') (hF : ∀ x, bar f j (pj f j) x ≤ F) (hM : 0 < M)
    (hR : 0 < R) (hP : 2 ≤ P.1) (hP' : P.1 ≤ 2 * m) (hP2 : P.2 ∈ Ico (0:ℝ) 1)
    (hmh : m / 2 ≤ P.1) (hm : 1 ≤ m)
    (hO : OnMesh M (1 / (rd R P).1) ((rd R P).2 / (rd R P).1 - j))
    (hW : 2 * m * (|(j:ℝ)| + 2) + 1 ≤ W) (hη1 : ((W:ℝ) + 2) / R ≤ 1)
    {y : Fin (num j Z) → ℝ} (hy : ∀ i, y i ∈ Ioc (0:ℝ) 1) {d u : ℝ}
    (hsep : Apart ((W + 2) / R) y) {H : ℕ → ℝ} (hH : ∀ t, |ecum (bar f j (pj f j)) M y t - H t| ≤ d)
    (hu : EndsGood f j (2 / m) u Z) {Λ Λ' δ ξ : ℝ} (hΛ : 0 ≤ Λ)
    (ht : TameP (bar f j (pj f j)) M W j Λ Λ' H (rd R P))
    (hδ : 2 * (d + (1 + num j Z * (F * ((W + 2) / R)))) ≤ δ)
    (hξ : 2 * m / n ^ 2 * (2 * (4 * u * (Λ + δ)) + 2 * (|excess f j Z| *
      (Λ' + 2 * W * (2 * (F * ((W + 2) / R)) * Λ) + δ)) + 2 * W * (2 * Λ * δ + δ ^ 2)) +
      1 / R / n ^ 2 * (2 * W * Λ ^ 2) ≤ ξ) :
    |lossP f (fill j Z y) P - (frozen f j (1 / P.1) (P.2 / P.1) Z +
      inner n M W j H (rd R P))| ≤ ξ := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF0 : 0 ≤ F := (hg.nonneg 0).trans (hF 0)
  have hP0 : 0 < P.1 := by linarith
  obtain ⟨a1, a2⟩ := floor_near hR P.1
  set Q := rd R P with hQ
  change 0 ≤ P.1 - Q.1 at a1
  change P.1 - Q.1 ≤ _ at a2
  have hR1 : 1 / (R:ℝ) ≤ 1 := by rw [div_le_one hR']; exact_mod_cast hR
  have hQ1 : 1 ≤ Q.1 := by linarith
  have hQ0 : 0 < Q.1 := by linarith
  have hnb := nearby_rd (m := m) (j := j) (W := W) hR (by linarith) hQ1 (by linarith) hP2 hW
  have hcard : ((Finset.Ico (-W : ℤ) W).card : ℝ) = 2 * W := by
    rw [Int.card_Ico]
    have : ((W:ℤ) - (-W)).toNat = 2 * W := by omega
    rw [this]; push_cast; rfl
  have hu' : EndsGood f j (1 / P.1) u Z := fun s hs => hu s ⟨hs.1, hs.2.trans (by
    rw [div_le_div_iff₀ hP0 (by linarith)]; linarith)⟩
  obtain ⟨z0, z1⟩ := alive_close hf (h := 1 / P.1) (h₀ := 1 / Q.1) (a := P.2 / P.1) hg hF hM (by positivity)
    (by positivity) hO hy (by positivity) hη1 hsep hH (by omega) hnb hu' hΛ hcard.le ht hδ
  rw [lossP, loss_fill hf hp (by positivity) hn Z y z0, inner]
  set A := alive f j (1 / P.1) (P.2 / P.1) Z (Finset.Ico (-W : ℤ) W) y
  set S := ∑ k ∈ Finset.Ico (-W : ℤ) W, jump M (1 / Q.1) (Q.2 / Q.1 - j) H k ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : S ≤ 2 * W * Λ ^ 2 := by
    rw [← hcard, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    rw [← sq_abs]; gcongr; exact ht.each k hk
  have e : frozen f j (1 / P.1) (P.2 / P.1) Z + A / (n ^ 2 * (1 / P.1)) -
      (frozen f j (1 / P.1) (P.2 / P.1) Z + Q.1 / n ^ 2 * S) =
      P.1 / n ^ 2 * (A - S) + (P.1 - Q.1) / n ^ 2 * S := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hξ)
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul (by gcongr) z1 (abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (mul_nonneg (div_nonneg a1 (by positivity)) hS0)]
    gcongr

/-! ## The Gaussian side -/

/-- The standard deviation of the loss, up to a constant. -/
def unitT (N n : ℕ) (θ₀ m : ℝ) : ℝ := N * √m / (θ₀ * n ^ 2)

theorem inner_gauss (hg : UnitH1 g g') (hM : 0 < M) (hn : 0 < n) (hN : 0 < N) (hm : 0 < m)
    (hθ : 0 < θ₀) (hQ : 0 < Q.1) (hO : OnMesh M (1 / Q.1) (Q.2 / Q.1 - j))
    (hlow : Q.2 / Q.1 - j + ((-(W:ℤ) : ℤ) : ℝ) * (1 / Q.1) ≤ 0)
    (hhigh : 1 ≤ Q.2 / Q.1 - j + ((W:ℤ) : ℝ) * (1 / Q.1)) (w : Fin M → ℝ) :
    inner n M W j (gcum g N M w) Q = -(unitT N n θ₀ m * (gForm (matB g M j θ₀ m Q) 0 w -
      θ₀ * Q.1 / √m * partT (atomP g M) (atomB M (1 / Q.1) (Q.2 / Q.1 - j)))) := by
  have hp := atomP_nonneg (M := M) hg
  have hp1 := atomP_sum hg hM
  have hh : 0 < 1 / Q.1 := by positivity
  have hK (c : Fin M) : atomB M (1 / Q.1) (Q.2 / Q.1 - j) c ∈ Finset.Ico (-W : ℤ) W := by
    obtain ⟨h1, h2⟩ := (bin_eq_iff hh).1 (rfl : atomB M (1 / Q.1) (Q.2 / Q.1 - j) c = _)
    obtain ⟨h3, h4⟩ := (rep_mem hM c).2
    set k := atomB M (1 / Q.1) (Q.2 / Q.1 - j) c
    rw [Finset.mem_Ico]
    constructor
    · by_contra h
      have : (k:ℝ) + 1 ≤ ((-(W:ℤ) : ℤ) : ℝ) := by exact_mod_cast not_le.1 h
      have : ((k:ℝ) + 1) * (1 / Q.1) ≤ ((-(W:ℤ) : ℤ) : ℝ) * (1 / Q.1) := by gcongr
      linarith
    · by_contra h
      have : ((W:ℤ):ℝ) ≤ k := by exact_mod_cast not_lt.1 h
      have : ((W:ℤ):ℝ) * (1 / Q.1) ≤ k * (1 / Q.1) := by gcongr
      linarith
  have h1 := partA_form hp hp1 hK w
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsm : 0 < √m := by positivity
  rw [matB_smul, h1, inner]
  have e : ∑ k ∈ Finset.Ico (-W : ℤ) W, jump M (1 / Q.1) (Q.2 / Q.1 - j) (gcum g N M w) k ^ 2 =
      N * ∑ k ∈ Finset.Ico (-W : ℤ) W,
        incr (atomP g M) (atomB M (1 / Q.1) (Q.2 / Q.1 - j)) k w ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jump_gcum hM hh hO, mul_pow, sq_sqrt hN'.le]
  rw [e, unitT]
  field_simp
  ring

theorem measurable_jump (M : ℕ) (h a : ℝ) (k : ℤ) : Measurable fun H : ℕ → ℝ => jump M h a H k :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)

theorem measurable_inner (n M W : ℕ) (j : ℤ) (Q : ℝ × ℝ) :
    Measurable fun H : ℕ → ℝ => inner n M W j H Q :=
  (Finset.measurable_fun_sum _ fun k _ => (measurable_jump _ _ _ k).pow_const 2).const_mul _

theorem measurableSet_tame (g : ℝ → ℝ) (M W : ℕ) (j : ℤ) (Λ Λ' : ℝ) (Q : ℝ × ℝ) :
    MeasurableSet {H : ℕ → ℝ | TameP g M W j Λ Λ' H Q} := by
  have e : {H : ℕ → ℝ | TameP g M W j Λ Λ' H Q} =
      (⋂ k ∈ Finset.Ico (-W : ℤ) W, {H | |jump M (1 / Q.1) (Q.2 / Q.1 - j) H k| ≤ Λ}) ∩
        {H | |∑ k ∈ Finset.Ico (-W : ℤ) W, mass g (1 / Q.1) (Q.2 / Q.1 - j) k *
          jump M (1 / Q.1) (Q.2 / Q.1 - j) H k| ≤ Λ'} := by
    ext H
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.each, h.sum⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  refine (Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_le (measurable_jump _ _ _ k).norm measurable_const).inter
      (measurableSet_le (Finset.measurable_fun_sum _ fun k _ =>
        (measurable_jump _ _ _ k).const_mul _).norm measurable_const)

end OracleCount.RegularSecond.LineGap

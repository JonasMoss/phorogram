module

public import Intrinsic.Compact

open MeasureTheory Set Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Layout

variable {α : Type*} [Fintype α] {w : ℝ} (G : Layout α w)
    (P : CellLaw α) {f g : ℝ → ℝ}

def risk (P : CellLaw α) (f : ℝ → ℝ) := G.loss f (P.row G.kernel)

theorem discrete_residual (hf : Continuous f) (hm : G.Masses P f) :
    w * ∑ a, (P.p a / w - P.row G.kernel a)^2 ≤ G.risk P f := by
  unfold risk loss
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hw := G.width_pos
  have h : G.right a - G.left a = w := G.step _ _
  have hi := integral_cauchy (sub_pos.mp (h.trans_gt hw))
    ((hf.intervalIntegrable _ _).sub (intervalIntegrable_const (c := P.row G.kernel a)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, h, hm] at hi
  apply le_of_mul_le_mul_left _ hw
  convert hi using 1
  field_simp

theorem risk_nonneg (f : ℝ → ℝ) : 0 ≤ G.risk P f :=
  sum_nonneg fun a _ => intervalIntegral.integral_nonneg
    (sub_nonneg.mp ((show G.right a - G.left a = w from G.step _ _).trans_ge G.width_pos.le))
    fun _ _ => sq_nonneg _

/-- Uniform over layouts and cell laws arising from the fixed density. -/
theorem comparator (hf : Continuous f) (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ {β : Type} [Fintype β] {ρ : ℝ} (H : Layout β ρ) (p : CellLaw β),
      H.Masses p f → H.q * ρ < δ →
      H.risk p f ≤ (H.q * ρ)^2 * ε + C * ρ^2 := by
  obtain ⟨u,δ,C,hd,hC,h⟩ := fine_comparator hf hg ftc hε
  refine ⟨δ,C,hd,hC,?_⟩
  intro β _ ρ H p hm hh
  let B := fun i => u (H.edge i)
  let A := fun i => f (H.edge i) - B i * H.edge i
  refine (H.best p hf hm (H.sample_affine A B)).trans ?_
  rw [H.sampled_loss]
  have T := h H.edge H.k _ H.first H.last H.increasing hh (fun i _ => (H.coarse i).le)
    H.subedge H.q ρ (fun i _ => by simp [subedge])
    (fun i _ => by unfold subedge; rw [H.width]; linarith only [H.coarse i])
    (fun i _ => strictMono_nat_of_lt_succ fun j => sub_pos.mp ((H.step i j).trans_gt H.width_pos))
    (fun i _ j _ => (H.step i j).le)
  refine le_trans (le_of_eq ?_) T
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  funext x
  unfold mid A B
  ring

variable {ι : Type*} [Fintype ι] {n : ℕ}

def score (x : Fin n → α) := 2*G.k/(n:ℝ) - CellLaw.ordered G.kernel x

/-- No positive-bias assumption. A common ridge cancels from all scores
and we remove it from the comparison by taking it arbitrarily small. -/
theorem selection (hn : 2 ≤ n) (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hp : ∀ a, P.p a ≤ M*w)
    (D : ι → Layout α w) (hm : ∀ i, (D i).Masses P f)
    (s : (Fin n → α) → ι) (j : ι)
    (hmin : ∀ x, (D (s x)).score x ≤ (D j).score x)
    {t : ℝ} (ht : 0 < t) :
    P.expect (fun x => (D (s x)).risk P f + 2*(D (s x)).k/n) ≤
      3 * ((D j).risk P f + 2*(D j).k/n) + 8 * (Fintype.card ι * (M/n)) +
        4 * (t + 1/t * ∑ i, 2 * (M*(4*(D i).k)) / ((n:ℝ)-1)^2) := by
  by_contra! h
  have gap {a b : ℝ} (h : a < b) : ∃ δ : ℝ, 0 < δ ∧ a + δ < b :=
    ⟨(b-a)/2, by linarith, by linarith⟩
  obtain ⟨δ,hδ,hgap⟩ := gap h
  let b := fun i => Real.sqrt ((D i).risk P f + δ/3)
  have pos (i) : 0 < (D i).risk P f + δ/3 :=
    add_pos_of_nonneg_of_pos ((D i).risk_nonneg P f) (by positivity)
  have hb (i) : b i ^ 2 = (D i).risk P f + δ/3 := Real.sq_sqrt (pos i).le
  have H := P.grid_selection hn hM hp (fun i => (D i).kernel) (fun i => (D i).symm)
    (fun a => P.p a / w) ((∫ x in (0:ℝ)..1, f x^2) + δ/3) b (fun i => (D i).k)
    (fun i => Nat.cast_nonneg _) (fun i => Real.sqrt_pos.mpr (pos i))
    (fun i => by rw [hb, risk, (D i).bias_identity P hf (hm i)]; ring)
    s j hmin (fun i => by
      rw [hb]
      exact ((D i).discrete_residual P hf (hm i)).trans (le_add_of_nonneg_right (by positivity)))
    (fun i => (D i).row_bound) ht
  simp only [hb] at H
  rw [CellLaw.expect_add, CellLaw.expect_add, CellLaw.expect_const] at H
  rw [CellLaw.expect_add] at hgap
  linarith

end OracleCount.Intrinsic.Layout

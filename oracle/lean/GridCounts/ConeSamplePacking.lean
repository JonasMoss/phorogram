module
public import GridCounts.ConeBlockGuard
public import GridCounts.ConePacking
import Mathlib.Tactic

/-! # Physical packing with different normalization at each origin

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Reserve space using
the largest possible local unit W. After the origins have been fixed,
shrinking individual units can only separate the trials further.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {A B L U a δ W K d σ : ℝ} {n : ℕ} {f : ℝ → ℝ}

/-- The trial regions are disjoint even if their endpoints coincide.
All trials use the same physical lattice and the same reference interval. -/
theorem pack_sample_blocks (a : ℝ) (ha : 0 ≤ A) (hb : B ≤ 1)
    (hl : A ≤ L) (hr : U ≤ B) (hW : 0 < W) (hd : 513^2 ≤ d)
    (hlen : L+W*d ≤ U) (hδ : 0 < δ) (hK : 1 ≤ K) (hn : K ≤ (n:ℝ)*δ)
    (hscale : ∀ x ∈ Icc A B, ∃ h : ℝ,
      δ * max K (10^11) ≤ h ∧ h ≤ W ∧ (n:ℝ)*h^3*σ^2 = f x) :
    ∃ (r : ℕ) (V : Fin r → SampleBlock A B),
      √d/8 ≤ r ∧ (r:ℝ) ≤ √d ∧
      (∀ i, (V i).Eligible n K √d) ∧
      Pairwise (fun i j => Disjoint ((V i).region √d) ((V j).region √d)) ∧
      ∀ i, (n:ℝ)*(V i).h^3*σ^2 = f (V i).x ∧
        (V i).a = (a-(V i).x)/(V i).h ∧ (V i).u = δ/(V i).h ∧
        L ≤ (V i).loc (-256) ∧ (V i).loc 257 ≤ U := by
  obtain ⟨r,b,hlo,hhi,hb',hsep⟩ := pack_trials 0 hd
  let x (i) := L+W*b i
  let l := -256-√d
  let u := 257+√d
  have hR := sqrt_nonneg d
  have hneg : l ≤ -256 := by unfold l; linarith
  have hpos : 257 ≤ u := by unfold u; linarith
  have hleft (i) : L ≤ x i+W*l := by
    unfold x l
    linarith only [mul_le_mul_of_nonneg_left (hb' i).1 hW.le]
  have hright (i) : x i+W*u ≤ U := by
    unfold x u
    linarith only [mul_le_mul_of_nonneg_left (hb' i).2 hW.le,hlen]
  have hx (i) : x i ∈ Icc A B := by
    constructor <;> linarith [hleft i,hright i,mul_nonpos_of_nonneg_of_nonpos hW.le
      (show l ≤ 0 by linarith),mul_nonneg hW.le (show 0 ≤ u by linarith)]
  choose h hsmall hmax heq using fun i => hscale _ (hx i)
  have hk := zero_lt_one.trans_le hK
  have small (i) : δ*K ≤ h i :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le).trans (hsmall i)
  have hp (i) := (mul_pos hδ hk).trans_le (small i)
  have fine (i) : δ/(h i) ≤ 1/10^11 := by
    rw [div_le_div_iff₀ (hp i) (by norm_num),one_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le).trans (hsmall i)
  have lo (i) : x i+W*l ≤ x i+h i*l :=
    add_le_add_right (mul_le_mul_of_nonpos_right (hmax i) (by linarith)) _
  have up (i) : x i+h i*u ≤ x i+W*u :=
    add_le_add_right (mul_le_mul_of_nonneg_right (hmax i) (by linarith)) _
  have hL (i) : L ≤ x i+h i*(-256) := ((hleft i).trans (lo i)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hneg (hp i).le) _)
  have hU (i) : x i+h i*257 ≤ U := (add_le_add_right
    (mul_le_mul_of_nonneg_left hpos (hp i).le) _).trans ((up i).trans (hright i))
  let V : Fin r → SampleBlock A B := fun i =>
    ⟨x i,h i,(a-x i)/h i,δ/h i,hp i,div_pos hδ (hp i),fine i,
      ⟨ha,hb⟩,hl.trans (hL i),(hU i).trans hr⟩
  refine ⟨r,V,hlo,hhi,?_,?_,fun i => ⟨heq i,rfl,rfl,hL i,hU i⟩⟩
  · intro i
    refine ⟨hl.trans ((hleft i).trans (lo i)),(up i).trans ((hright i).trans hr),?_,?_⟩
    · exact (div_le_div_iff₀ (hp i) hk).mpr (by simpa using small i)
    · change K ≤ (n:ℝ)*h i*(δ/h i)
      rwa [mul_assoc,mul_div_cancel₀ _ (hp i).ne']
  · have order (i j) (hij : b i+u ≤ b j+l) : (V i).loc u ≤ (V j).loc l := by
      refine (up i).trans (le_trans ?_ (lo j))
      unfold x
      linarith only [mul_le_mul_of_nonneg_left hij hW.le]
    intro i j hij
    rcases hsep i j hij with h|h
    · exact Ioc_disjoint_Ioc_of_le (order i j h)
    · exact (Ioc_disjoint_Ioc_of_le (order j i h)).symm

end OracleCount.GridCone

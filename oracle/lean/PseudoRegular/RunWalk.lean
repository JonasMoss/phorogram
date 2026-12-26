module

public import PseudoRegular.RunEnds
public import PseudoRegular.RunGreedy
import Mathlib.Tactic

/-! Greedy traversal of one block. Only endpoints of maximal runs and the final
interior knot can be charged. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk SharpRisk.Setting

variable {f g : ℝ → ℝ} {n T k : ℕ} {X : Fin n → ℝ} {B : Bins}
  {z D U ε d ω R θ η A : ℝ} {V : ℕ → ℝ}

def Jump (f g : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) (T k : ℕ)
    (z D U ε d θ η A : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ {s u t : ℝ} {i j M : ℕ}, SharpRisk.IsKnot B s → SharpRisk.IsKnot B t →
    s ≤ u → u < s+d*U → s+d*U ≤ t → t ≤ z+T*U →
    0 < M → (∀ l < M, tile u (rateWidth (u,t) M) l ∈ B) →
    i < j → j < T*k → s ∈ Ico (pt z D i) (pt z D (i+1)) →
    t ∈ Ico (pt z D j) (pt z D (j+1)) →
    V j ≤ V i + (1+3*ε)*(n*sqErr f X B s t) + A*((t-s)/U) +
      η*n*U*(t-s)*en g z (z+T*U) + θ

variable (S : Setting f g X B T k z D U ε d ω R)
  (step : ∀ {i j : ℕ}, i < j → V j ≤ V i + (cellCost f X z D i j + θ))
  (jump : Jump f g X B T k z D U ε d θ η A V)

include S step jump

private theorem walk (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hd : 2*d ≤ η)
    (L : Finset ℝ)
    (hL : ∀ t, SharpRisk.IsKnot B t → z+U ≤ t → t ≤ z+T*U-U →
      ((∀ y, SharpRisk.IsKnot B y → y ≤ z+T*U-U → y ≤ t) ∨ ∃ e ∈ runStarts B, e.1 = t) → t ∈ L)
    (N : ℕ) : ∀ s i, SharpRisk.IsKnot B s → z+U ≤ s → s ≤ z+T*U-U →
      i < T*k → s ∈ Ico (pt z D i) (pt z D (i+1)) → (L.filter (s < ·)).card = N →
    V (T*k) ≤ V i + (1+3*ε)*(n*sqErr f X B s (z+T*U)) +
      A*((z+T*U-s)/U) + η*n*U*(z+T*U-s)*en g z (z+T*U) +
      η*n*U*(T*U)*en g z (z+T*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R/2 + θ*(N+2) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s i ks hs1 hs2 hi hsi hN
    have hU := S.U_pos
    have hdU := S.ηU_pos
    have hn := S.np
    have hε := S.ε_pos
    have r0 := S.left
    have r1 := S.right
    by_cases hex : ∃ y, SharpRisk.IsKnot B y ∧ s+d*U ≤ y ∧ y ≤ z+T*U-U
    · obtain ⟨u,t,m,_,kt,hsu,hu,hst,ht,hm,hc,hend⟩ :=
        greedy_chain S.part ks hdU (by linarith : z+T*U-U < 1) hex
      obtain ⟨j,hj,htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
      have hij : i < j := S.lt_of_pt (by
        have hh := htj.2
        rw [pt_succ] at hh
        linarith [S.D_le_third,hsi.1])
      have h1 := jump ks kt hsu hu hst (by linarith) hm hc hij hj hsi htj
      have hcard : (L.filter (t < ·)).card < N := by
        rw [← hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
          ⟨t, Finset.mem_filter.mpr ⟨hL t kt (by linarith) ht hend, by linarith⟩, by simp⟩)
        intro x hx
        obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, by linarith⟩
      have h2 := ih _ hcard t j kt (by linarith) ht hj htj rfl
      have h7 : θ*(((L.filter (t < ·)).card:ℝ)+1) ≤ θ*N :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hθ
      have h4 := sqErr_add (X := X) S.dens.cont S.part (show 0 ≤ s by linarith)
        (show s ≤ t by linarith) (show t ≤ z+T*U by linarith) r1
      rw [← h4,show (z+T*U-s)/U = (t-s)/U + (z+T*U-t)/U by ring]
      linarith only [h1,h2,h7]
    · have hno : ∀ x ∈ Ioo (s+d*U) (z+T*U-U), ¬ SharpRisk.IsKnot B x :=
        fun x hx kx => hex ⟨x,kx,hx.1.le,hx.2.le⟩
      have h1 := right_endU S step hθ hs1 hs2 hi hsi hno
      have hp : 0 ≤ η := by linarith [S.η_pos]
      have ht : 0 ≤ z+T*U-s := by linarith
      have hg := en_nonneg (g := g) (show z ≤ z+T*U by linarith)
      have h2 : 2*d*n*U*(T*U)*en g (pt z D i) (z+T*U) ≤ η*n*U*(T*U)*en g z (z+T*U) := by
        have hdp := S.η_pos
        have he := en_mono S.dens (S.le_pt i) (S.pt_le_end hi.le) (le_refl (z+T*U))
        gcongr
        exact en_nonneg (S.pt_le_end hi.le)
      have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
        (show s ≤ z+T*U by linarith)))
      have p2 : 0 ≤ A*((z+T*U-s)/U) := by positivity
      have p3 : 0 ≤ η*n*U*(z+T*U-s)*en g z (z+T*U) := by positivity
      linarith only [h1,h2,p1,p2,p3,show 0 ≤ θ*N by positivity]


theorem compareU (zero : V 0 = 0) (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hd : 2*d ≤ η) :
    V (T*k) ≤ (1+3*ε)*(n*sqErr f X B z (z+T*U)) + A*T + R +
      2*η*n*U*(T*U)*en g z (z+T*U) +
      9*n*U^2*(en g z (z+3*U) + en g (z+T*U-3*U) (z+T*U)) +
      θ*(((runStarts B).filter fun e => z ≤ e.1 ∧ e.1 < z+T*U).card + 6) := by
  classical
  have hU := S.U_pos
  have hn := S.np
  have hε := S.ε_pos
  have hη : 0 ≤ η := by linarith [S.η_pos]
  have r0 := S.left
  have r1 := S.right
  have hTU : 0 ≤ (T:ℝ)*U := by positivity
  have hg := en_nonneg (g := g) (show z ≤ z+T*U by linarith)
  let K := (finite_knots B).toFinset.filter fun x => z+U ≤ x ∧ x ≤ z+T*U-U
  have hK (x : ℝ) : x ∈ K ↔ SharpRisk.IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U := by simp [K]
  let P := (runStarts B).filter fun e => z ≤ e.1 ∧ e.1 < z+T*U
  by_cases hne : K.Nonempty
  · let L := insert (K.max' hne) (P.image Prod.fst)
    have hL : ∀ t, SharpRisk.IsKnot B t → z+U ≤ t → t ≤ z+T*U-U →
        ((∀ y, SharpRisk.IsKnot B y → y ≤ z+T*U-U → y ≤ t) ∨
          ∃ e ∈ runStarts B, e.1 = t) → t ∈ L := by
      intro t kt ht1 ht2 hx
      rcases hx with hx|⟨e,he,rfl⟩
      · apply Finset.mem_insert.mpr
        obtain ⟨kx,_,hk⟩ := (hK _).mp (K.max'_mem hne)
        exact Or.inl (le_antisymm (K.le_max' _ ((hK t).mpr ⟨kt,ht1,ht2⟩)) (hx _ kx hk))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨e,Finset.mem_filter.mpr ⟨he,by constructor <;> linarith⟩,rfl⟩)
    obtain ⟨t,htK,hmin⟩ := Finset.exists_min_image K id hne
    obtain ⟨kt,ht1,ht2⟩ := (hK t).mp htK
    obtain ⟨j,hj,htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
    have h1 := left_endU S step zero hθ ht1 ht2 hj htj fun x hx kx =>
      (hmin x ((hK x).mpr ⟨kx,hx.1.le,by linarith [hx.2]⟩)).not_gt hx.2
    have h2 := walk S step jump hθ hA hd L hL _ t j kt ht1 ht2 hj htj rfl
    have h3 : ((L.filter (t < ·)).card:ℝ) ≤ P.card + 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le (s := P) (f := Prod.fst)) 1))
    have h7 := mul_le_mul_of_nonneg_left h3 hθ
    have h4 := sqErr_add (X := X) S.dens.cont S.part r0 (show z ≤ t by linarith)
      (show t ≤ z+T*U by linarith) r1
    have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ t by linarith)))
    have h5 : η*n*U*(z+T*U-t)*en g z (z+T*U) ≤ η*n*U*(T*U)*en g z (z+T*U) := by
      gcongr; linarith
    have h6 := mul_le_mul_of_nonneg_left
      (show (z+T*U-t)/U ≤ T by rw [div_le_iff₀ hU]; linarith) hA
    rw [← h4]
    unfold P at h7
    linarith only [h1,h2,h5,h6,h7,p1,hθ]
  · have h1 := no_knotsU S step zero fun x hx kx => hne ⟨x,(hK x).mpr ⟨kx,hx.1,hx.2⟩⟩
    have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ z+T*U by linarith)))
    have p2 : 0 ≤ 2*η*n*U*(T*U)*en g z (z+T*U) := by positivity
    have p3 : 0 ≤ A*T := by positivity
    have p4 : 0 ≤ θ*P.card := by positivity
    unfold P at p4
    linarith

end OracleCount.PseudoRegular

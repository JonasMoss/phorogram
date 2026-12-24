module

public import CountGap.Defs
import Mathlib.Tactic

/-! # Savings are at most the excess

Removing knots in a merge order with weights that do not increase, and adding one knot per bin,
both save at most the cost minus the least cost. -/

noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh Mrg

variable {ε δ : ℝ} {W : ℕ → ℝ} {T : Mrg} {p q : ℕ}

theorem Mrg.Ok.lt (h : T.Ok δ p q) : p < q := by
  induction T generalizing p q with
  | leaf => exact h
  | node k β L R ih jh => exact (ih h.2.2.1).trans (jh h.2.2.2)

theorem Mrg.length_labels (T : Mrg) (p q : ℕ) :
    T.labels.length + 1 = (T.bins p q).length := by
  induction T generalizing p q with
  | leaf => rfl
  | node k β L R ih jh =>
    have h1 := ih p k
    have h2 := jh k q
    simp only [labels, bins, List.length_cons, List.length_append]
    omega

theorem add_nonneg (δ : ℝ) (W : ℕ → ℝ) (p q : ℕ) : 0 ≤ add δ W p q :=
  (Finset.le_sup' (fun k => if p < k then -rem δ W p k q else 0)
    (Finset.mem_insert_self p _)).trans' (by simp)

private theorem add_le (h : p < q) : add δ W p q ≤ bin δ W p q - best (cst δ W) p q := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  split_ifs with h1
  · have h2 : k < q := by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact h
      · exact (Finset.mem_Ioo.mp hk).2
    have h3 := best_add (cst δ W) h1.le h2.le
    have h4 := best_le_step (cst δ W) h1
    have h5 := best_le_step (cst δ W) h2
    unfold rem bin
    linarith
  · exact sub_nonneg.mpr (best_le_step _ h)

theorem adds_le (h : T.Ok δ p q) :
    T.adds δ W p q ≤ T.cost δ W p q - best (cst δ W) p q := by
  induction T generalizing p q with
  | leaf => simpa [adds, Mrg.cost, bins] using add_le (δ := δ) (W := W) h
  | node k β L R ih jh =>
    have h1 := ih h.2.2.1
    have h2 := jh h.2.2.2
    have h3 := best_add (cst δ W) h.2.2.1.lt.le h.2.2.2.lt.le
    simp only [adds, Mrg.cost, bins, List.map_append, List.sum_append] at h1 h2 ⊢
    linarith

/-- The weighted sum with any weights. -/
def wsav (δ : ℝ) (W : ℕ → ℝ) (w : ℝ → ℝ) : Mrg → ℕ → ℕ → ℝ
  | .leaf, _, _ => 0
  | .node k β L R, p, q => w β * rem δ W p k q + (wsav δ W w L p k + wsav δ W w R k q)

private theorem wsav_shift (w : ℝ → ℝ) (r : ℝ) (T : Mrg) (p q : ℕ) :
    wsav δ W w T p q =
      wsav δ W (fun β => w β - r) T p q + r * (T.cost δ W p q - bin δ W p q) := by
  induction T generalizing p q with
  | leaf => simp [wsav, Mrg.cost, bins]
  | node k β L R ih jh =>
    simp only [wsav, Mrg.cost, bins, List.map_append, List.sum_append] at ih jh ⊢
    rw [ih, jh, rem]
    ring

private theorem wsav_le {w : ℝ → ℝ} {M : ℝ} (hT : T.Ok δ p q) (hm : T.Mono) (hM : 0 ≤ M)
    (hw : AntitoneOn w (Set.Ioi 0)) (h0 : ∀ β, 0 < β → β ≤ T.top → 0 ≤ w β)
    (h1 : ∀ β, 0 < β → w β ≤ M) :
    wsav δ W w T p q ≤ M * (T.cost δ W p q - best (cst δ W) p q) := by
  have hbin := best_le_step (cst δ W) hT.lt
  induction T generalizing p q w M with
  | leaf =>
    simpa [wsav, Mrg.cost, bins] using mul_nonneg hM (sub_nonneg.mpr hbin)
  | node k β L R ih jh =>
    obtain ⟨hβ, -, hL, hR⟩ := hT
    obtain ⟨hl, hr, hml, hmr⟩ := hm
    have hr0 := h0 β hβ le_rfl
    have hrM := h1 β hβ
    have key (T' : Mrg) (h : T'.top ≤ β) (b : ℝ) (hb : 0 < b) (h' : b ≤ T'.top) :
        0 ≤ w b - w β := sub_nonneg.mpr (hw hb hβ (h'.trans h))
    have ha : AntitoneOn (fun b => w b - w β) (Set.Ioi 0) := fun x hx y hy h =>
      sub_le_sub_right (hw hx hy h) _
    have bl := best_le_step (cst δ W) hL.lt
    have br := best_le_step (cst δ W) hR.lt
    have h2 := ih hL hml (sub_nonneg.mpr hrM) ha (key L hl)
      (fun b hb => sub_le_sub_right (h1 b hb) _) bl
    have h3 := jh hR hmr (sub_nonneg.mpr hrM) ha (key R hr)
      (fun b hb => sub_le_sub_right (h1 b hb) _) br
    have h4 := best_add (cst δ W) hL.lt.le hR.lt.le
    have e : wsav δ W w (.node k β L R) p q = wsav δ W (fun b => w b - w β) L p k +
        wsav δ W (fun b => w b - w β) R k q +
        w β * (L.cost δ W p k + R.cost δ W k q - bin δ W p q) := by
      rw [wsav, wsav_shift w (w β) L, wsav_shift w (w β) R, rem]
      ring
    have c : (Mrg.node k β L R).cost δ W p q = L.cost δ W p k + R.cost δ W k q := by
      simp only [Mrg.cost, bins, List.map_append, List.sum_append]
    rw [e, c]
    have h5 := mul_le_mul_of_nonneg_left hbin hr0
    have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hrM)
    unfold bin
    nlinarith only [h2, h3, h5, h6]

theorem sav_le (hε : 0 < ε) (hT : T.Ok δ p q) (hm : T.Mono) :
    T.sav ε δ W p q ≤ T.cost δ W p q - best (cst δ W) p q := by
  have e (T : Mrg) (p q : ℕ) : T.sav ε δ W p q = wsav δ W (fun β => min 1 (ε/β)) T p q := by
    induction T generalizing p q with
    | leaf => rfl
    | node k β L R ih jh => rw [sav, wsav, ih, jh]
  rw [e, ← one_mul (T.cost δ W p q - _)]
  refine wsav_le hT hm zero_le_one (fun x hx y _ h => ?_) (fun β hβ _ => by positivity)
    fun β _ => min_le_left _ _
  exact min_le_min_left _ (div_le_div_of_nonneg_left hε.le hx h)

end OracleCount.CountGap

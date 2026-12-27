module

public import LinearZero.RampFilterCoverage

/-! # From individual legal cuts to a near-optimal filtered path -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts LossBits Adaptive

variable {n b : ℕ} {X : Fin n → ℝ} {P Q u v : List Knot} {a z c d : Knot}

/-- At count zero distinguish the origin from a positive leading cut.
Occupied bins need no additional separation condition. -/
def Matches (X : Fin n → ℝ) (b : ℕ) (a c : Knot) :=
  Approx.close (4*n/Approx.mesh n b) a c ∧
  (below X c.1 ≤ c.2 ∧ c.2 ≤ upto X c.1) ∧
  (a.2 = 0 → (a.1 = 0 → c.1 = 0) ∧ (0 < a.1 → 0 < c.1))

theorem ordered_cuts (hn : 0 < n) (h : IsOptimal ramp X (u ++ a :: z :: v))
    (ht : Approx.Trimmed (u ++ a :: z :: v))
    (ha : Matches X b a c) (hz : Matches X b z d) :
    c.1 < d.1 ∧ c.2 ≤ d.2 := by
  obtain ⟨_,lt,_,le⟩ := step h.1
  refine ⟨?_,by rw [← ha.1.1,← hz.1.1]; exact le⟩
  rcases le.eq_or_lt with eq|inc
  · have e := ht u a z v rfl eq
    have az : a.2 = 0 := by
      have hf := h.1.first
      cases u with
      | nil => simp only [List.nil_append,List.head?_cons,Option.some.injEq] at hf; simp [hf]
      | cons p l =>
        have hp := h.1.chain
        have hx := (List.isChain_map Prod.fst).mpr (hp.imp (fun _ _ h => h.1))
        have hh := List.isChain_iff_pairwise.mp hx
        simp only [List.cons_append,List.map_cons,List.pairwise_cons] at hh
        have hlt := hh.1 a.1 (by simp)
        simp only [List.cons_append,List.head?_cons,Option.some.injEq] at hf
        simp [hf,e] at hlt
    rw [(ha.2.2 az).1 e]
    exact (hz.2.2 (eq.symm.trans az)).2 (e ▸ lt)
  have lb : 1/(n:ℝ) ≤ (z.2:ℝ)/n - (a.2:ℝ)/n := Scan.share_lb hn inc
  rw [← height_mul hn lt] at lb
  have hw := lb.trans (mul_le_mul_of_nonneg_right (Scan.height_bound hn h) (sub_pos.mpr lt).le)
  have hm : 0 < Approx.mesh n b := by unfold Approx.mesh; positivity
  have hs : 2*(4*n/Approx.mesh n b) < 1/(5*(n:ℝ)) := by
    rw [← mul_div_assoc,div_lt_div_iff₀ hm (by positivity)]
    unfold Approx.mesh
    nlinarith [show 0 < (n:ℝ)^2 by positivity,mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b)) (sq_nonneg (n:ℝ))]
  have hg : 1/(5*(n:ℝ)) ≤ z.1-a.1 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hw
    linarith
  linarith [(abs_le.mp ha.1.2).2,(abs_le.mp hz.1.2).1]

theorem match_chain (hn : 0 < n) (h : IsOptimal ramp X (u ++ P))
    (ht : Approx.Trimmed (u ++ P)) (hc : List.Forall₂ (Matches X b) P Q) :
    Q.IsChain (fun c d => c.1 < d.1 ∧ c.2 ≤ d.2) := by
  induction P generalizing u Q with
  | nil => cases hc; simp
  | cons a P ih =>
    obtain ⟨c,Q,ha,hc1,rfl⟩ := List.forall₂_cons_left_iff.mp hc
    cases P with
    | nil => cases hc1; simp
    | cons z P =>
      obtain ⟨d,Q,hz,hc2,rfl⟩ := List.forall₂_cons_left_iff.mp hc1
      exact List.isChain_cons_cons.mpr ⟨ordered_cuts hn h ht ha hz,
        ih (u := u ++ [a]) (by simpa using h) (by simpa using ht) (.cons hz hc2)⟩

theorem Walk.first {E : List Arc} {r : Row} (h : Walk E r) :
    r.knots.head? = some (0,0) := by
  induction h with
  | root => rfl
  | @step r a _ _ _ ih =>
    rw [Row.knots,push]
    simp only [List.head?_append,ih,Option.some_or]

theorem match_count (h : List.Forall₂ (Matches X b) P Q) :
    ∀ q ∈ Q, below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1 := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact ha.2.1
    exact ih q h

def Follows (hn : 0 < n) : Prop :=
  ∀ b Y, spaced Y 0 → ∃ r P, Walk (generate hn b Y) r ∧ r.last = (scale b Y,n) ∧
    IsOptimal ramp (Scan.Q.real Y) P ∧ Approx.Trimmed P ∧
    List.Forall₂ (Matches (Scan.Q.real Y) b) P (r.knots.map (decode (scale b Y)))

theorem covers_of_follows (hn : 0 < n) (h : Follows hn) : Covers (generate hn) := by
  apply covers_of_raw hn
  intro b Y hy
  obtain ⟨r,P,hr,he,hp,ht,hc⟩ := h b Y hy
  have hd : 0 < (scale b Y:ℝ) := by exact_mod_cast scale_pos b Y
  refine ⟨r,P,hr,he,hp,⟨match_chain (u := []) hn hp ht hc,?_,?_,?_⟩,?_⟩
  · simp [List.head?_map,hr.first,decode]
  · simp [Row.knots,he,decode,hd.ne']
  · exact match_count hc
  · exact hc.imp (fun _ _ h => h.1)

end LinearZero.GridPath

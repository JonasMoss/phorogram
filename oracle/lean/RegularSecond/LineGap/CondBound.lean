module

public import RegularSecond.LineGap.Cond

/-! # The bound given the observations outside the unit interval -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f g' : ℝ → ℝ} {n R L U W : ℕ} {j : ℤ} {m F θ₀ c C κ Cc cc : ℝ} {D : Set (ℝ × ℝ)}

/-- What the mesh satisfies. -/
theorem mesh_facts (hm : 4 ≤ κ * m) (hm2 : 6 ≤ m) (hκ : κ ≤ 1 / 2) (hL : 0 < L) (hLR : L ≤ R)
    (hmR : m ≤ R) (hU : 2 * m * R ≤ U) (hD : ∀ P ∈ D, |P.1 - m| ≤ κ * m / 2 ∧ P.2 ∈ Ico (0:ℝ) 1) :
    m ^ 2 ≤ U.factorial ∧
    (∀ P ∈ D, 2 ≤ P.1 ∧ m / 2 ≤ P.1 ∧ P.1 ≤ 2 * m ∧ rd R P ∈ mesh R U) ∧
    ∀ Q ∈ mesh R U, (∃ P ∈ D, rd R P = Q) →
      (|Q.1 - m| ≤ κ * m ∧ OnMesh U.factorial (1 / Q.1) (Q.2 / Q.1 - j) ∧ Q.2 ∈ Ico (0:ℝ) 1) ∧
      |(rd L Q).1 - m| ≤ κ * m ∧
      OnMesh U.factorial (1 / (rd L Q).1) ((rd L Q).2 / (rd L Q).1 - j) ∧ rd L Q ∈ mesh L U := by
  have hR : 0 < R := hL.trans_le hLR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hLR' : (L:ℝ) ≤ R := by exact_mod_cast hLR
  have hm0 : 0 < m := by linarith
  have hκm : κ * m ≤ m / 2 := by nlinarith
  have hP (P) (h : P ∈ D) : m / 2 ≤ P.1 ∧ P.1 ≤ 2 * m := by
    have := abs_le.1 (hD P h).1
    constructor <;> linarith [this.1, this.2]
  have one {R : ℕ} (hR : 0 < R) (x : ℝ) : |(⌊x * R⌋ : ℝ) / R - x| ≤ 1 := by
    obtain ⟨a1, a2⟩ := floor_near hR x
    have : 1 / (R:ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hR)]; exact_mod_cast hR
    rw [abs_sub_comm, abs_of_nonneg a1]; linarith
  refine ⟨?_, fun P h => ⟨by linarith [(hP P h).1], (hP P h).1, (hP P h).2, ?_⟩, ?_⟩
  · have h1 : (U:ℝ) ≤ U.factorial := by exact_mod_cast Nat.self_le_factorial U
    have h2 : m * m ≤ 2 * m * R := by nlinarith
    rw [pow_two]; linarith
  · refine rd_mem hR (by linarith [(hP P h).1]) (le_trans ?_ hU) (hD P h).2
    gcongr; exact (hP P h).2
  · rintro Q hQ ⟨P, h, rfl⟩
    have a1 := abs_le.1 (hD P h).1
    have a2 := abs_le.1 (one hR P.1)
    have a3 := abs_le.1 (one hL (rd R P).1)
    change -1 ≤ (rd R P).1 - P.1 ∧ (rd R P).1 - P.1 ≤ 1 at a2
    change -1 ≤ (rd L (rd R P)).1 - (rd R P).1 ∧ (rd L (rd R P)).1 - (rd R P).1 ≤ 1 at a3
    have b1 : |(rd R P).1 - m| ≤ κ * m := by
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have b2 : |(rd L (rd R P)).1 - m| ≤ κ * m := by
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    have b3 := abs_le.1 b1
    have b4 := abs_le.1 b2
    have hs := mesh_snd hQ
    have hmem : rd L (rd R P) ∈ mesh L U := by
      have h0 := mesh_fst hR hQ
      refine rd_mem hL h0.1 (le_trans ?_ h0.2) hs
      gcongr; exact h0.1
    exact ⟨⟨b1, mesh_onMesh hR hQ (by linarith [b3.1]) j, hs⟩, b2,
      mesh_onMesh hL hmem (by linarith [b4.1]) j, hmem⟩

/-- Near ties of the grids in D, given the observations outside the unit interval. -/
theorem cond_bound (hf : WeakDensity f) (hn : 0 < n) (hp : 0 < pj f j)
    (hg : UnitH1 (bar f j (pj f j)) g') (hF : ∀ x, bar f j (pj f j) x ≤ F) (hF0 : 0 < F)
    (hK : CoupleFacts (bar f j (pj f j)) Cc cc)
    (hV : VarFacts (bar f j (pj f j)) j θ₀ c C κ m) (hθ₀ : 0 < θ₀) (hC : 0 < C) (hc : 0 < c)
    (hκ : κ ≤ 1 / 2) (hm : 4 ≤ κ * m) (hm2 : 6 ≤ m) (hL : 0 < L) (hLR : L ≤ R) (hmR : m ≤ R)
    (hU : 2 * m * R ≤ U) (hW : 2 * m * (|(j:ℝ)| + 2) + 1 ≤ W) (hη1 : ((W:ℝ) + 2) / R ≤ 1)
    (hDc : D.Countable) (hD : ∀ P ∈ D, |P.1 - m| ≤ κ * m / 2 ∧ P.2 ∈ Ico (0:ℝ) 1)
    {ε cs N₀ e : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 4) (hεL : 16 / ε ≤ L) (hcs : cs = min 1 c * (ε / 4) / 2)
    (h1 : C * (2 / L) ≤ cs / 16) (h2 : C / m ≤ cs / 16) (hN : 1 ≤ log N₀)
    (hN' : 2 * (((U + 1) * R : ℕ) : ℝ) ≤ N₀) (hq : 400 * (C / √m * log N₀) ≤ cs) (he : 0 < e)
    {Z : Fin n → ℝ} (hZ : 0 < num j Z) {u x₀ s Λ Λ' δ ξ θ : ℝ} (hu : EndsGood f j (2 / m) u Z)
    (hx₀ : 0 ≤ x₀) (hs : 0 ≤ s) (hΛ : √(num j Z) * (s * √(F * (2 / m))) ≤ Λ)
    (hΛ' : √(num j Z) * (s * (F * (2 / m))) ≤ Λ')
    (hδ : 2 * ((Cc * log (num j Z) + x₀) + (1 + num j Z * (F * ((W + 2) / R)))) ≤ δ)
    (hξ : 2 * m / n ^ 2 * (2 * (4 * u * (Λ + δ)) + 2 * (|excess f j Z| *
      (Λ' + 2 * W * (2 * (F * ((W + 2) / R)) * Λ) + δ)) + 2 * W * (2 * Λ * δ + δ ^ 2)) +
      1 / R / n ^ 2 * (2 * W * Λ ^ 2) ≤ ξ)
    (hT : θ + 2 * ξ ≤ unitT (num j Z) n θ₀ m * (e / √(log N₀))) :
    sampleLaw (bar f j (pj f j)) (num j Z) {y | fill j Z y ∈ TieP f n D θ ε} ≤
      ENNReal.ofReal ((num j Z) ^ 2 * (2 * F * ((W + 2) / R))) +
      (ENNReal.ofReal (Cc * exp (-cc * x₀)) +
      ENNReal.ofReal (((U + 1) * R : ℕ) * ((2 * W + 1) * (2 * exp (1 - s))) +
        (⌈3 * (2 * (ε / 4) * L + 1) ^ 2⌉₊ * (8 * exp 8 / cs * e) + 7 / N₀))) := by
  classical
  set g := bar f j (pj f j) with hgd
  set N := num j Z with hNd
  have hN0 : (0:ℝ) < N := by exact_mod_cast hZ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m := by linarith
  have hR : 0 < R := hL.trans_le hLR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
  obtain ⟨hMm, hDP, hmesh⟩ := mesh_facts (j := j) hm hm2 hκ hL hLR hmR hU hD
  set M := U.factorial
  have hM : 0 < M := Nat.factorial_pos U
  let S := (mesh R U).filter fun Q => ∃ P ∈ D, rd R P = Q
  have hS (Q) : Q ∈ S ↔ ∃ P ∈ D, rd R P = Q := by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    obtain ⟨P, hP, rfl⟩ := h; exact (hDP P hP).2.2.2
  have hS' (Q) (h : Q ∈ S) := hmesh Q (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2
  have hS1 (Q) (h : Q ∈ S) : m / 2 ≤ Q.1 := by
    have := (abs_le.1 (hS' Q h).1.1).1
    nlinarith
  have hScard : (S.card : ℝ) ≤ ((U + 1) * R : ℕ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (mesh_card R U)
  let fr (P : ℝ × ℝ) := frozen f j (1 / P.1) (P.2 / P.1) Z
  let V (Q : ℝ × ℝ) (H : ℕ → ℝ) := least D R fr Q + inner n M W j H Q
  have hVm (Q) : Measurable (V Q) := (measurable_inner n M W j Q).const_add _
  let SF : Set (ℕ → ℝ) := {H | ∃ i ∈ S, ∃ i' ∈ S, (∀ k ∈ S, V i H ≤ V k H) ∧
    ε / 4 ≤ dist2 (rd L i) i' ∧ V i' H ≤ V i H + (θ + 2 * ξ)}
  let SH : Set (ℕ → ℝ) := {H | ∃ Q ∈ S, ¬ TameP g M W j Λ Λ' H Q} ∪ SF
  have hSFm : MeasurableSet SF := by
    have e1 : SF = ⋃ i ∈ S, ⋃ i' ∈ S, (⋂ k ∈ S, {H | V i H ≤ V k H}) ∩
        ({_H | ε / 4 ≤ dist2 (rd L i) i'} ∩ {H | V i' H ≤ V i H + (θ + 2 * ξ)}) := by
      ext H; simp only [SF, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
    rw [e1]
    exact Finset.measurableSet_biUnion _ fun i _ => Finset.measurableSet_biUnion _ fun i' _ =>
      (Finset.measurableSet_biInter _ fun k _ => measurableSet_le (hVm i) (hVm k)).inter
        ((MeasurableSet.const _).inter (measurableSet_le (hVm i') ((hVm i).add_const _)))
  have hSHm : MeasurableSet SH := by
    refine MeasurableSet.union ?_ hSFm
    have e1 : {H | ∃ Q ∈ S, ¬ TameP g M W j Λ Λ' H Q} =
        ⋃ Q ∈ S, {H | TameP g M W j Λ Λ' H Q}ᶜ := by
      ext H; simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, exists_prop]
    rw [e1]
    exact Finset.measurableSet_biUnion _ fun Q _ => (measurableSet_tame g M W j Λ Λ' Q).compl
  let E : Set (Fin N → ℝ) := {y | fill j Z y ∈ TieP f n D θ ε} ∩ {y | Apart ((W + 2) / R) y}
  have hEm : MeasurableSet E :=
    ((measurableSet_tieP hf hDc (fun P hP => by linarith [(hDP P hP).1]) n θ ε).preimage
      (measurable_fill j Z)).inter (measurableSet_apart _ _)
  have hE : ∀ y ∈ E, (∀ i, y i ∈ Ioc (0:ℝ) 1) → ∀ H : ℕ → ℝ,
      (∀ k, |ecum g M y k - H k| ≤ Cc * log N + x₀) → H ∈ SH := by
    rintro y ⟨⟨P, hP, P', hP', hd, t1, t2⟩, hsep⟩ hy H hH
    by_cases ht : ∃ Q ∈ S, ¬ TameP g M W j Λ Λ' H Q
    · exact .inl ht
    push Not at ht
    refine .inr ?_
    refine tie_transfer (ℓ := lossP f (fill j Z y)) (fr := fr) (J := inner n M W j H) hS
      (fun P hP => ?_) (fun P hP => ?_) hL hLR hεL hε hP hP' hd t1 t2
    · have := (hDP P hP).1
      exact frozen_nonneg (by have : 0 < P.1 := by linarith
                              positivity) Z
    · obtain ⟨b1, b2, b3, _⟩ := hDP P hP
      have hQ : rd R P ∈ S := (hS _).2 ⟨P, hP, rfl⟩
      exact loss_close hf hn hp hg hF hM hR b1 b3 (hD P hP).2 b2 (by linarith) (hS' _ hQ).1.2.1 hW
        hη1 hy hsep hH hu hΛ0 (ht _ hQ) hδ hξ
  have hcouple := hK hZ hM x₀ hx₀ E SH hEm hSHm hE
  have hprob : IsProbabilityMeasure (law1 g) := hg.isProbability
  have hT0 : 0 < unitT N n θ₀ m := by unfold unitT; positivity
  let ν (Q : ℝ × ℝ) : ℝ := -(least D R fr Q / unitT N n θ₀ m) -
    θ₀ * Q.1 / √m * partT (atomP g M) (atomB M (1 / Q.1) (Q.2 / Q.1 - j))
  have hVν (w : Fin M → ℝ) (Q) (hQ : Q ∈ S) :
      V Q (gcum g N M w) = -(unitT N n θ₀ m * (ν Q + gForm (matB g M j θ₀ m Q) 0 w)) := by
    have hQ0 : 0 < Q.1 := by linarith [hS1 Q hQ]
    obtain ⟨P, hP, e⟩ := (hS Q).1 hQ
    obtain ⟨b1, b2, b3, _⟩ := hDP P hP
    have hnb := nearby_rd (m := m) (j := j) (W := W) (P := P) hR (by linarith)
      (by rw [e]; linarith [hS1 Q hQ]) (by
        rw [e]
        have := (abs_le.1 (hS' Q hQ).1.1).2
        nlinarith) (hD P hP).2 hW
    rw [e] at hnb
    have := inner_gauss (θ₀ := θ₀) hg hM hn hZ hm0 hθ₀ hQ0 (hS' Q hQ).1.2.1 (by linarith [hnb.low])
      (by linarith [hnb.high]) w
    simp only [V, ν]
    rw [this]; field_simp; ring
  have hgauss : (normalLaw (Fin M)).real (gcum g N M ⁻¹' SH) ≤
      ((U + 1) * R : ℕ) * ((2 * W + 1) * (2 * exp (1 - s))) +
        (⌈3 * (2 * (ε / 4) * L + 1) ^ 2⌉₊ * (8 * exp 8 / cs * e) + 7 / N₀) := by
    rw [preimage_union]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (tame_all hg hF hF0 hM hm0 (fun Q hQ => ⟨hS1 Q hQ, (hS' Q hQ).1.2.1⟩) hs hΛ hΛ').trans ?_
      gcongr
    · refine le_trans (measureReal_mono ?_) (mesh_forms (U := U) hV hC hc hm0 hM hMm hL
        (fun Q hQ => (hS' Q hQ).1) (fun Q hQ => (hS' Q hQ).2) (δ := ε / 4) (by positivity)
        (by linarith) hcs h1 h2 hN (by linarith) hq he ν)
      rintro w ⟨i, hi, i', hi', a1, a2, a3⟩
      refine ⟨i, hi, i', hi', fun k hk => ?_, a2, ?_⟩
      · have := a1 k hk
        rw [hVν w i hi, hVν w k hk, neg_le_neg_iff] at this
        exact le_of_mul_le_mul_left this hT0
      · rw [hVν w i hi, hVν w i' hi'] at a3
        have : unitT N n θ₀ m * (ν i + gForm (matB g M j θ₀ m i) 0 w) ≤ unitT N n θ₀ m *
            (ν i' + gForm (matB g M j θ₀ m i') 0 w + e / √(log N₀)) := by
          rw [mul_add _ (ν i' + _)]; linarith
        exact le_of_mul_le_mul_left this hT0
  have hsplit : {y : Fin N → ℝ | fill j Z y ∈ TieP f n D θ ε} ⊆
      {y | ¬ Apart ((W + 2) / R) y} ∪ E := fun y hy => by
    by_cases h : Apart ((W + 2) / R) y
    · exact .inr ⟨hy, h⟩
    · exact .inl h
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add
    (not_apart_le hprob hF hF0.le _) (hcouple.trans (add_le_add le_rfl ?_))))
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hgauss

end OracleCount.RegularSecond.LineGap

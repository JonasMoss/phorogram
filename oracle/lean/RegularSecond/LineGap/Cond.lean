module

public import RegularSecond.LineGap.Gauss
public import RegularSecond.LineGap.Pairs
public import RegularSecond.LineGap.Cluster

/-! # The bound given the observations outside the unit interval: preparations -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f g g' : ℝ → ℝ} {n N M R L U W : ℕ} {j : ℤ} {m F θ₀ c C κ : ℝ}

/-- The conclusion of `var_pair` for one m. -/
def VarFacts (g : ℝ → ℝ) (j : ℤ) (θ₀ c C κ m : ℝ) : Prop := ∀ M : ℕ, 0 < M → m ^ 2 ≤ M →
    (∀ P : ℝ × ℝ, |P.1 - m| ≤ κ * m → OnMesh M (1 / P.1) (P.2 / P.1 - j) →
      (matB g M j θ₀ m P).IsSymm ∧ OpBound (matB g M j θ₀ m P) (C / √m) ∧
        gVar (matB g M j θ₀ m P) 0 ≤ 2) ∧
    ∀ P P' : ℝ × ℝ, |P.1 - m| ≤ κ * m → |P'.1 - m| ≤ κ * m →
      OnMesh M (1 / P.1) (P.2 / P.1 - j) → OnMesh M (1 / P'.1) (P'.2 / P'.1 - j) →
      c * min 1 (dist2 P P') - C / m ≤
          gVar (matB g M j θ₀ m P) 0 - gCov (matB g M j θ₀ m P) 0 (matB g M j θ₀ m P') 0 ∧
        gVar (matB g M j θ₀ m P) 0 - gCov (matB g M j θ₀ m P) 0 (matB g M j θ₀ m P') 0 ≤
          C * (dist2 P P' + 1 / m)

/-- The conclusion of `Noise.couple`. -/
def CoupleFacts (f : ℝ → ℝ) (C c : ℝ) : Prop := ∀ {n M : ℕ}, 0 < n → 0 < M →
    ∀ (x : ℝ), 0 ≤ x → ∀ (E : Set (Fin n → ℝ)) (S : Set (ℕ → ℝ)), MeasurableSet E →
    MeasurableSet S → (∀ X ∈ E, (∀ i, X i ∈ Ioc (0:ℝ) 1) → ∀ H : ℕ → ℝ,
      (∀ k, |ecum f M X k - H k| ≤ C * log n + x) → H ∈ S) →
    sampleLaw f n E ≤ ENNReal.ofReal (C * exp (-c * x)) + normalLaw (Fin M) (gcum f n M ⁻¹' S)

/-- The normal vector is tame for all mesh points at once. -/
theorem tame_all (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hF0 : 0 < F) (hM : 0 < M) (hm : 0 < m)
    {S : Finset (ℝ × ℝ)} (hS : ∀ Q ∈ S, m / 2 ≤ Q.1 ∧ OnMesh M (1 / Q.1) (Q.2 / Q.1 - j))
    {s Λ Λ' : ℝ} (hs : 0 ≤ s) (hΛ : √N * (s * √(F * (2 / m))) ≤ Λ)
    (hΛ' : √N * (s * (F * (2 / m))) ≤ Λ') :
    (normalLaw (Fin M)).real {w | ∃ Q ∈ S, ¬ TameP g M W j Λ Λ' (gcum g N M w) Q} ≤
      S.card * ((2 * W + 1) * (2 * exp (1 - s))) := by
  have hsub : {w | ∃ Q ∈ S, ¬ TameP g M W j Λ Λ' (gcum g N M w) Q} ⊆ ⋃ Q ∈ S,
      {w | ¬ Tame g M (Finset.Ico (-W : ℤ) W) (√N * (s * √(F * (1 / Q.1))))
        (√N * (s * (F * (1 / Q.1)))) (1 / Q.1) (Q.2 / Q.1 - j) (gcum g N M w)} := by
    rintro w ⟨Q, hQ, h⟩
    refine mem_iUnion₂.2 ⟨Q, hQ, fun h' => h ?_⟩
    have h1 : 1 / Q.1 ≤ 2 / m := by
      have := (hS Q hQ).1
      rw [div_le_div_iff₀ (by linarith) hm]; linarith
    exact ⟨fun k hk => (h'.each k hk).trans (le_trans (by gcongr) hΛ),
      h'.sum.trans (le_trans (by gcongr) hΛ')⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun Q hQ => ?_).trans (nsmul_eq_mul _ _).le
  have hQ0 : 0 < Q.1 := by linarith [(hS Q hQ).1]
  refine (tame_tail hg hF hF0 hM (by positivity) (hS Q hQ).2 _).trans (le_of_eq ?_)
  have hcard : ((Finset.Ico (-W : ℤ) W).card : ℝ) = 2 * W := by
    rw [Int.card_Ico]
    have : ((W:ℤ) - (-W)).toNat = 2 * W := by omega
    rw [this]; push_cast; rfl
  rw [hcard]

/-- The cluster bound for the mesh points in S. -/
theorem mesh_forms (hV : VarFacts g j θ₀ c C κ m) (hC : 0 < C) (hc : 0 < c) (hm : 0 < m)
    (hM : 0 < M) (hMm : m ^ 2 ≤ M) (hL : 0 < L) {S : Finset (ℝ × ℝ)}
    (hS : ∀ Q ∈ S, |Q.1 - m| ≤ κ * m ∧ OnMesh M (1 / Q.1) (Q.2 / Q.1 - j) ∧ Q.2 ∈ Ico (0:ℝ) 1)
    (hΓ : ∀ Q ∈ S, |(rd L Q).1 - m| ≤ κ * m ∧
      OnMesh M (1 / (rd L Q).1) ((rd L Q).2 / (rd L Q).1 - j) ∧ rd L Q ∈ mesh L U)
    {δ cs N₀ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hcs : cs = min 1 c * δ / 2)
    (h1 : C * (2 / L) ≤ cs / 16) (h2 : C / m ≤ cs / 16) (hN : 1 ≤ log N₀)
    (hN' : 2 * (S.card : ℝ) ≤ N₀) (hq : 400 * (C / √m * log N₀) ≤ cs) (he : 0 < e) (ν : ℝ × ℝ → ℝ) :
    (normalLaw (Fin M)).real {w | ∃ i ∈ S, ∃ i' ∈ S,
      (∀ k ∈ S, ν k + gForm (matB g M j θ₀ m k) 0 w ≤ ν i + gForm (matB g M j θ₀ m i) 0 w) ∧
      δ ≤ dist2 (rd L i) i' ∧ ν i + gForm (matB g M j θ₀ m i) 0 w ≤
        ν i' + gForm (matB g M j θ₀ m i') 0 w + e / √(log N₀)} ≤
      ⌈3 * (2 * δ * L + 1) ^ 2⌉₊ * (8 * exp 8 / cs * e) + 7 / N₀ := by
  classical
  have hmin : 0 < min 1 c := by positivity
  have hcs0 : 0 < cs := by rw [hcs]; positivity
  have hcs1 : cs ≤ 1 := by
    rw [hcs]
    have : min 1 c * δ ≤ 1 * 1 := by gcongr; exact min_le_left _ _
    linarith
  obtain ⟨V1, V2⟩ := hV M hM hMm
  let Γ := S.image (rd L)
  have hΓ' (α) (hα : α ∈ Γ) : |α.1 - m| ≤ κ * m ∧ OnMesh M (1 / α.1) (α.2 / α.1 - j) ∧
      α ∈ mesh L U := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hα; exact hΓ Q hQ
  have h := cluster_forms (κ := Fin M) (ι := {Q // Q ∈ S}) (Γ := {α // α ∈ Γ})
    (fun i => matB g M j θ₀ m i.1) (fun α => matB g M j θ₀ m α.1)
    (fun i => ⟨rd L i.1, Finset.mem_image_of_mem _ i.2⟩) (fun α i => δ ≤ dist2 α.1 i.1)
    (fun i => ν i.1) (N := N₀) (c := cs) (ε := e) (q := C / √m)
    (K := ⌈3 * (2 * δ * L + 1) ^ 2⌉₊) hN (by
      rw [Fintype.card_coe, Fintype.card_coe]
      have : (Γ.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_image_le
      linarith)
    (fun i => (V1 _ (hS _ i.2).1 (hS _ i.2).2.1).1) (fun α => (V1 _ (hΓ' _ α.2).1 (hΓ' _ α.2).2.1).1)
    (fun i => (V1 _ (hS _ i.2).1 (hS _ i.2).2.1).2.1)
    (fun α => (V1 _ (hΓ' _ α.2).1 (hΓ' _ α.2).2.1).2.1) (by positivity)
    (fun i => (V1 _ (hS _ i.2).1 (hS _ i.2).2.1).2.2)
    (fun α => (V1 _ (hΓ' _ α.2).1 (hΓ' _ α.2).2.1).2.2) hcs0 hcs1 (fun i => ?_) (fun α i hαi => ?_)
    (fun i => ?_) hq he
  · refine le_trans (measureReal_mono ?_) h
    rintro w ⟨i, hi, i', hi', a1, a2, a3⟩
    exact ⟨⟨i, hi⟩, ⟨i', hi'⟩, fun k => a1 k.1 k.2, a2, a3⟩
  · have hi := hS _ i.2
    have hi' := hΓ _ i.2
    refine ((V2 _ _ hi'.1 hi.1 hi'.2.1 hi.2.1).2).trans ?_
    have := dist2_rd hL i.1
    rw [dist2_symm] at this
    calc _ ≤ C * (2 / L + 1 / m) := by gcongr
      _ = C * (2 / L) + C / m := by ring
      _ ≤ _ := by linarith
  · have hi := hS _ i.2
    have hi' := hΓ' _ α.2
    refine le_trans ?_ ((V2 _ _ hi'.1 hi.1 hi'.2.1 hi.2.1).1)
    have h3 : δ ≤ min 1 (dist2 α.1 i.1) := le_min hδ1 hαi
    have h4 : min 1 c * δ ≤ c * min 1 (dist2 α.1 i.1) := by gcongr; exact min_le_right _ _
    have : cs * 2 = min 1 c * δ := by rw [hcs]; ring
    linarith
  · have h3 := mesh_near_card (U := U) hL hδ.le (hS _ i.2).2.2
    have h4 : Nat.card {α : {α // α ∈ Γ} // ¬ δ ≤ dist2 α.1 i.1} ≤
        Nat.card {α : {Q // Q ∈ mesh L U} // ¬ δ ≤ dist2 α.1 i.1} :=
      Nat.card_le_card_of_injective
        (fun α => (⟨⟨α.1.1, (hΓ' _ α.1.2).2.2⟩, α.2⟩ :
          {α : {Q // Q ∈ mesh L U} // ¬ δ ≤ dist2 α.1 i.1}))
        fun α α' h => Subtype.ext (Subtype.ext (congrArg
          (fun t : {α : {Q // Q ∈ mesh L U} // ¬ δ ≤ dist2 α.1 i.1} => t.1.1) h :))
    have h5 := h3.trans (Nat.le_ceil _)
    exact h4.trans (by exact_mod_cast h5)

end OracleCount.RegularSecond.LineGap

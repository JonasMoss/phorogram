module

public import PhiFinite.CellsKink
public import PhiFinite.MatchBound
public import PhiFinite.LawMain
import Mathlib.Tactic

/-! # The kinks agree on two fine meshes

Stage 6, part D, in `oracle/notes/phi-law-finite.md`: Proposition 5, from Step 2 (`SlopesAgree`).
The chains of the meshes δ = pd and δ' = p'd are partitions of the common mesh d. By `chain_mean`
their mean cost is close to the least one, so by `SlopesAgree` they have nearly the same mean slopes
on cells of a small length. The variation of these is the sum of the kinks up to the knots with a
short bin, and `short_kinks_rare` bounds those. -/

open MeasureTheory ProbabilityTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cst tot best)

/-- **Step 2** of section 8. Two partitions with a small mean excess have nearly the same mean
slopes. They are any functions of the path. A bounds the mean cost and x the mean excess, per unit
length. -/
def SlopesAgree : Prop :=
  ∀ ϑ r₁ A : ℝ, 0 < ϑ → 0 < r₁ → r₁ ≤ 1 → 0 < A →
    ∃ x δ₀ L : ℝ, 0 < x ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m H : ℕ) (π π' : (ℕ → ℝ) → Finset ℕ), 0 < δ → δ ≤ δ₀ → r₁/2 ≤ H*δ → H*δ ≤ r₁ →
      L ≤ δ*m → (∀ g, Part (π g) m) → (∀ g, Part (π' g) m) →
      (∀ P, MeasurableSet {g | π g = P}) → (∀ P, MeasurableSet {g | π' g = P}) →
      Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw →
      Integrable (fun g => tot (cst δ (path δ g)) (π' g) 0 m) gaussLaw →
      ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw ≤ A * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw ≤ A * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw ≤ x * (δ*m) →
      ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw ≤ x * (δ*m) →
        Integrable (fun g => cellDiff δ (path δ g) (π g) (π' g) H (m/H)) gaussLaw ∧
          ∫ g, cellDiff δ (path δ g) (π g) (π' g) H (m/H) ∂gaussLaw ≤ ϑ * (δ*m)

variable {d e : ℝ} {p M : ℕ} {S : Set ℕ}

/-- The chain of the mesh pd as a partition of the mesh d. -/
def fine (d e : ℝ) (p : ℕ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : Finset ℕ :=
  spread p (chain (p*d) e S M (groupSum p g))

theorem fine_measurable (d e : ℝ) (p : ℕ) (S : Set ℕ) (M : ℕ) {F : (ℕ → ℝ) → Finset ℕ → ℝ}
    (hF : ∀ P, Measurable fun g => F g P) : Measurable fun g => F g (fine d e p S M g) :=
  of_pts_measurable (F := fun g P => F g (spread p P))
    (fun i j => (finCost_measurable (p*d) e (wall_measurable (p*d) e S M) i j).comp
      (groupSum_measurable p)) M fun P => hF (spread p P)

theorem fine_eq_measurable (d e : ℝ) (p : ℕ) (S : Set ℕ) (M : ℕ) (P : Finset ℕ) :
    MeasurableSet {g | fine d e p S M g = P} := by
  classical
  have h := fine_measurable d e p S M (F := fun _ Q => if Q = P then (1:ℝ) else 0)
    fun _ => measurable_const
  have e1 : {g | fine d e p S M g = P} =
      (fun g => if fine d e p S M g = P then (1:ℝ) else 0) ⁻¹' {1} := by
    ext g
    rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  rw [e1]
  exact h (measurableSet_singleton _)

theorem group_integral (hp : 0 < p) {F : (ℕ → ℝ) → ℝ} (hF : Integrable F gaussLaw) :
    Integrable (fun g => F (groupSum p g)) gaussLaw ∧
      ∫ g, F (groupSum p g) ∂gaussLaw = ∫ g, F g ∂gaussLaw := by
  have h := hF
  rw [← gaussLaw_group hp] at h
  refine ⟨h.comp_measurable (groupSum_measurable p), ?_⟩
  conv_rhs => rw [← gaussLaw_group hp]
  exact (integral_map (groupSum_measurable p).aemeasurable h.aestronglyMeasurable).symm

/-- The mean cost of the chain on the mesh d. -/
theorem fine_cost (hd : 0 < d) (he : 0 < e) (hp : 0 < p) (hM : 0 < M) :
    Integrable (fun g => tot (cst d (path d g)) (fine d e p S M g) 0 (p*M)) gaussLaw ∧
      ∫ g, tot (cst d (path d g)) (fine d e p S M g) 0 (p*M) ∂gaussLaw ≤
        ∫ g, opt (finCost (p*d) e (wall (p*d) e S M g) g) M ∂gaussLaw := by
  have hpd : 0 < p*d := mul_pos (Nat.cast_pos.2 hp) hd
  obtain ⟨h1, h2⟩ := group_integral hp (chain_integrable (p*d) e hpd he S M)
  have h3 (g : ℕ → ℝ) := spread_cost hd he hp S hM g
  have hm : Measurable fun g => tot (cst d (path d g)) (fine d e p S M g) 0 (p*M) :=
    fine_measurable d e p S M (F := fun g P => tot (cst d (path d g)) P 0 (p*M)) fun P =>
      Finset.measurable_fun_sum _ fun x _ =>
        ((SharpCount.Mesh.cst_continuous d _ _ x).comp (SharpCount.Mesh.path_cont d)).measurable
  have h4 : Integrable (fun g => tot (cst d (path d g)) (fine d e p S M g) 0 (p*M)) gaussLaw :=
    h1.mono' hm.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (SharpCount.Mesh.tot_cst_nonneg hd _ _ _)]; exact h3 g)
  exact ⟨h4, (integral_mono h4 h1 h3).trans_eq h2⟩

/-- The knots with a short bin. -/
theorem fine_short (hd : 0 < d) (he : 0 < e) (he1 : e ≤ 1) (hp : 0 < p) (hS : ∀ k ∈ S, Odd k)
    {ρ x : ℝ} (hx : 0 ≤ x)
    (h : ∫⁻ g, ENNReal.ofReal (shortKink (p*d) ρ g (pts (finCost (p*d) e (wall (p*d) e S M g) g) M))
      ∂gaussLaw ≤ ENNReal.ofReal x) :
    Integrable (fun g => shortKink d ρ g (fine d e p S M g)) gaussLaw ∧
      ∫ g, shortKink d ρ g (fine d e p S M g) ∂gaussLaw ≤ x := by
  have hpd : 0 < p*d := mul_pos (Nat.cast_pos.2 hp) hd
  have h0 (g : ℕ → ℝ) : 0 ≤ shortKink (p*d) ρ g (chain (p*d) e S M g) := kinks_nonneg _ _ _ _
  have hm : Measurable fun g => shortKink (p*d) ρ g (chain (p*d) e S M g) :=
    of_pts_measurable (F := fun g P => shortKink (p*d) ρ g P)
      (finCost_measurable (p*d) e (wall_measurable (p*d) e S M)) M fun P => by
        unfold shortKink kinkSum
        exact Finset.measurable_fun_sum _ fun x _ =>
          ((slope_measurable _ _).sub (slope_measurable _ _)).norm.div_const _
  have h1 : Integrable (fun g => shortKink (p*d) ρ g (chain (p*d) e S M g)) gaussLaw :=
    (chain_kink_integrable hpd he he1 hS M).mono' hm.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (h0 g)]
      exact kinkSum_mono fun _ _ _ _ => trivial)
  have h2 : ∫ g, shortKink (p*d) ρ g (chain (p*d) e S M g) ∂gaussLaw ≤ x := by
    refine (ENNReal.ofReal_le_ofReal_iff hx).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ h0)]
    exact h
  obtain ⟨h3, h4⟩ := group_integral hp h1
  simp only [← spread_short hd hp] at h3 h4
  exact ⟨h3, h4.trans_le h2⟩

theorem fine_kink (hd : 0 < d) (he : 0 < e) (he1 : e ≤ 1) (hp : 0 < p) (hS : ∀ k ∈ S, Odd k) :
    Integrable (fun g => kinkSum d g (fine d e p S M g) (fun _ _ _ => True)) gaussLaw := by
  have hpd : 0 < p*d := mul_pos (Nat.cast_pos.2 hp) hd
  have h := (group_integral hp (chain_kink_integrable hpd he he1 hS M)).1
  simp only [← spread_kink hd hp] at h
  exact h

/-- Step 1 for two partitions of one mesh. -/
theorem kinks_near (hd : 0 < d) (g : ℕ → ℝ) {π π' : Finset ℕ} {m H : ℕ} {ρ : ℝ} (hH : 0 < H)
    (h : Part π m) (h' : Part π' m) (hρ : 3 * (H * d) ≤ ρ) :
    |kinkSum d g π (fun _ _ _ => True) - kinkSum d g π' (fun _ _ _ => True)| ≤
      2 * cellDiff d (path d g) π π' H (m/H) + (shortKink d ρ g π + shortKink d ρ g π') := by
  have j1 : m/H*H ≤ m := Nat.div_mul_le_self m H
  have j2 : m < m/H*H + H := Nat.lt_div_mul_add hH
  have a1 := cells_le_kink hd g hH h j1
  have a2 := cells_le_kink hd g hH h' j1
  have b1 := kink_le_cells hd g hH h j2
  have b2 := kink_le_cells hd g hH h' j2
  have mono (P : Finset ℕ) : shortKink d (3 * (H * d)) g P ≤ shortKink d ρ g P :=
    kinkSum_mono fun _ _ _ h => h.imp (fun h => h.trans_le hρ) fun h => h.trans_le hρ
  have c := abs_le.1 (cellVar_near d hd (path d g) π π' H (m/H))
  have s1 := mono π
  have s2 := mono π'
  have n1 : 0 ≤ shortKink d ρ g π := kinks_nonneg _ _ _ _
  have n2 : 0 ≤ shortKink d ρ g π' := kinks_nonneg _ _ _ _
  rw [abs_le]
  constructor <;> linarith [c.1, c.2]

/-- **Proposition 5**, from Step 2. -/
theorem kinks_agree_of (hSl : SlopesAgree) : KinksAgree := by
  intro e ε he he1 hε
  obtain ⟨ρ₀, δ₁, hρ₀, hδ₁, H1⟩ := short_kinks_rare e (ε/8) he he1 (by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 (ρ₀/3) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := hr ▸ min_le_left _ _
  have hr3 : r ≤ ρ₀/3 := hr ▸ min_le_right _ _
  have hC := sharpC_nonneg
  obtain ⟨x, δ₂, L₂, hx, hδ₂, H2⟩ := hSl (ε/8) r (sharpC + 1) (by positivity) hr0 hr1 (by linarith)
  obtain ⟨δ₃, hδ₃, H3⟩ := chain_mean e (min x 1) he he1 (lt_min hx one_pos)
  refine ⟨min (min δ₁ δ₂) (min δ₃ (r/2)), by positivity, ?_⟩
  intro δ δ' a a' hδ hδ0 hδ' hδ0' ha ha' haa
  obtain ⟨L₃, H3a⟩ := H3 δ hδ ((hδ0.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨L₄, H3b⟩ := H3 δ' hδ' ((hδ0'.trans (min_le_right _ _)).trans (min_le_left _ _))
  refine ⟨max (max 1 L₂) (max L₃ L₄), fun M M' S S' hM hM' hl hL hS hS' => ?_⟩
  have l1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  -- the common mesh
  have hac : (0:ℝ) < a := Nat.cast_pos.2 ha
  have hac' : (0:ℝ) < a' := Nat.cast_pos.2 ha'
  obtain ⟨d, hd⟩ : ∃ d, d = δ/a' := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ by positivity
  have e1 : δ = a'*d := by rw [hd]; field_simp
  have e2 : δ' = a*d := by
    rw [hd]; field_simp; linarith
  have hdδ : d ≤ δ := by
    rw [hd]; exact div_le_self hδ.le (by exact_mod_cast ha')
  have dm : a'*M = a*M' := by
    have h1 : d * ((a'*M : ℕ) : ℝ) = d * ((a*M' : ℕ) : ℝ) := by
      push_cast; rw [e1, e2] at hl; linarith
    exact_mod_cast mul_left_cancel₀ hd0.ne' h1
  have lm : d * ((a'*M : ℕ) : ℝ) = δ*M := by rw [e1]; push_cast; ring
  have pos {η : ℝ} {N : ℕ} (h : 1 ≤ η * N) : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h'
    · norm_num at h
    · exact h'
  have hM0 := pos l1
  have hM0' := pos (hl ▸ l1)
  have hl0 : 0 < δ*M := by linarith
  -- the cells
  obtain ⟨H, hH⟩ : ∃ H, H = ⌊r/d⌋₊ := ⟨_, rfl⟩
  have k1 : (H:ℝ) ≤ r/d := hH ▸ Nat.floor_le (by positivity)
  have k2 : r/d < H + 1 := hH ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ hd0] at k1
  rw [div_lt_iff₀ hd0] at k2
  have k3 : d ≤ r/2 := hdδ.trans ((hδ0.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hH0 : 0 < H := by
    by_contra h
    have : H = 0 := by omega
    rw [this] at k2; push_cast at k2; linarith
  -- the two chains
  have part := fun g => spread_part ha' (chain_part (a'*d) e S hM0 (groupSum a' g))
  have part' := fun g => dm ▸ spread_part ha (chain_part (a*d) e S' hM0' (groupSum a g))
  obtain ⟨i1, c1⟩ := fine_cost (S := S) hd0 he ha' hM0
  obtain ⟨i2, c2⟩ := fine_cost (S := S') hd0 he ha hM0'
  have m1 := H3a M S hM l3 hS
  have m2 := H3b M' S' hM' (hl ▸ l4) hS'
  rw [← e1] at c1
  rw [← e2, ← dm] at c2
  rw [← dm] at i2
  rw [← hl] at m2
  have x1 : (sharpC + min x 1) * (δ*M) ≤ (sharpC + 1) * (δ*M) :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_right x 1]) hl0.le
  have x2 : (sharpC + min x 1) * (δ*M) ≤ sharpC * (δ*M) + x * (δ*M) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left x 1]) hl0.le
  have lo := best_mean_ge hd0 (a'*M)
  obtain ⟨i3, c3⟩ := H2 d (a'*M) H (fine d e a' S M) (fine d e a S' M') hd0
    (hdδ.trans ((hδ0.trans (min_le_left _ _)).trans (min_le_right _ _))) (by linarith) k1
    (by rw [lm]; exact l2) part part' (fine_eq_measurable d e a' S M)
    (fine_eq_measurable d e a S' M') i1 i2 (by rw [lm]; linarith) (by rw [lm]; linarith)
    (by rw [lm] at lo ⊢; linarith) (by rw [lm] at lo ⊢; linarith)
  -- the short bins
  have s1 := H1 δ M S hδ ((hδ0.trans (min_le_left _ _)).trans (min_le_left _ _)) hM l1 hS
  have s2 := H1 δ' M' S' hδ' ((hδ0'.trans (min_le_left _ _)).trans (min_le_left _ _)) hM'
    (hl ▸ l1) hS'
  rw [← hl] at s2
  obtain ⟨i4, c4⟩ := fine_short hd0 he he1 ha' hS (x := ε/8 * (δ*M)) (by positivity)
    (by rw [← e1]; exact s1)
  obtain ⟨i5, c5⟩ := fine_short hd0 he he1 ha hS' (x := ε/8 * (δ*M)) (by positivity)
    (by rw [← e2]; exact s2)
  -- together
  have b1 : beta δ e S M = (∫ g, kinkSum d g (fine d e a' S M g) (fun _ _ _ => True) ∂gaussLaw) /
      (δ*M) := by
    rw [← lm, e1]; exact beta_group hd0 ha' e S M
  have b2 : beta δ' e S' M' = (∫ g, kinkSum d g (fine d e a S' M' g) (fun _ _ _ => True)
      ∂gaussLaw) / (δ*M) := by
    rw [← lm, dm, e2]; exact beta_group hd0 ha e S' M'
  have j1 := fine_kink (M := M) hd0 he he1 ha' hS
  have j2 := fine_kink (M := M') hd0 he he1 ha hS'
  have key (g : ℕ → ℝ) := kinks_near hd0 g hH0 (part g) (part' g) (ρ := ρ₀) (by linarith)
  have f := integral_mono (j1.sub j2).abs ((i3.const_mul 2).add (i4.add i5)) key
  have f1 := integral_add (i3.const_mul 2) (i4.add i5)
  have f2 := integral_add i4 i5
  rw [integral_const_mul] at f1
  simp only [Pi.add_apply, Pi.sub_apply] at f f1 f2
  rw [b1, b2, ← sub_div, abs_div, abs_of_pos hl0, div_le_iff₀ hl0, ← integral_sub j1 j2]
  refine abs_integral_le_integral_abs.trans (f.trans ?_)
  rw [lm] at c3
  have hεl : 0 < ε * (δ*M) := by positivity
  linarith

end OracleCount.PhiFinite

module

public import PhiFinite.SlopesPath

/-! # The means in Step 2

Section 8 of `oracle/notes/phi-law-finite.md`. `path_mean` is the mean of `path_bound`, for two
partitions that are any functions of the path. The second differences have means of order t² by
`second_mean`, since the pins do not depend on the path between them. -/

open MeasureTheory ProbabilityTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

/-- A functional of the path and of a random partition is measurable. -/
theorem partition_measurable {π : (ℕ → ℝ) → Finset ℕ} (hπ : ∀ P, MeasurableSet {g | π g = P})
    {f : Finset ℕ → (ℕ → ℝ) → ℝ} (hf : ∀ P, Measurable (f P)) : Measurable fun g => f (π g) g := by
  let _ : MeasurableSpace (Finset ℕ) := ⊤
  have h1 : Measurable π := measurable_to_countable' fun P => hπ P
  have h2 : Measurable fun x : Finset ℕ × (ℕ → ℝ) => f x.1 x.2 :=
    measurable_from_prod_countable_right fun P => hf P
  exact h2.comp (h1.prodMk measurable_id)

theorem cellSlope_measurable (δ : ℝ) (P : Finset ℕ) (y H : ℕ) :
    Measurable fun g => cellSlope δ (path δ g) P y H := by
  refine Finset.measurable_sum _ fun x _ => ?_
  unfold Slp slp
  exact (((path_continuous δ _).measurable.sub (path_continuous δ _).measurable).div_const
    _).const_mul δ

theorem noPin_measurable (δ γ : ℝ) (Λ N b : ℕ) : MeasurableSet (NoPin δ γ Λ N b) := by
  have e : NoPin δ γ Λ N b = ⋂ k, ⋂ _ : k < N, (FlatAt δ γ Λ (cand b Λ k))ᶜ := by
    ext g; simp [NoPin]
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (sig_le _ _ (flatAt_sig δ γ Λ _)).compl

/-- The number of the blocks without a pin. -/
theorem noPin_mean {δ γ q : ℝ} {Λ N : ℕ} (hq : ∀ b, gaussLaw.real (NoPin δ γ Λ N b) ≤ q)
    (J : ℕ) (b : ℕ → ℕ) :
    Integrable (fun g => ∑ i ∈ Finset.range J,
      (NoPin δ γ Λ N (b i)).indicator (1 : (ℕ → ℝ) → ℝ) g) gaussLaw ∧
    ∫ g, ∑ i ∈ Finset.range J,
      (NoPin δ γ Λ N (b i)).indicator (1 : (ℕ → ℝ) → ℝ) g ∂gaussLaw ≤ J*q := by
  have hi (i : ℕ) : Integrable ((NoPin δ γ Λ N (b i)).indicator (1 : (ℕ → ℝ) → ℝ)) gaussLaw :=
    (integrable_const (1:ℝ)).indicator (noPin_measurable δ γ Λ N (b i))
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  calc _ ≤ ∑ _i ∈ Finset.range J, q := Finset.sum_le_sum fun i _ => by
        rw [integral_indicator_one (noPin_measurable δ γ Λ N (b i))]
        exact hq _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The second differences between the pins. -/
theorem second_sum : ∃ C : ℝ, 0 < C ∧ ∀ (δ γ t : ℝ) (Λ N H b z m : ℕ), 0 < δ → δ ≤ 1 → 0 < H →
    H*δ ≤ 1 → 0 < t → t ≤ 1 → 0 < N → 2*z ≤ b → 2*N*Λ = z*H →
    Integrable (fun g => ∑ i ∈ Finset.range (m/H/b), ∑ k ∈ blockCore b z i,
      second δ (path δ g) t (k*H) H (pinL δ γ Λ N (b*H) g i) (pinR δ γ Λ N (b*H) (z*H) g i))
      gaussLaw ∧
    ∫ g, ∑ i ∈ Finset.range (m/H/b), ∑ k ∈ blockCore b z i,
      second δ (path δ g) t (k*H) H (pinL δ γ Λ N (b*H) g i) (pinR δ γ Λ N (b*H) (z*H) g i)
      ∂gaussLaw ≤ (m/H/b : ℕ) * (b * (C*t^2)) := by
  obtain ⟨C, hC, h⟩ := second_mean
  refine ⟨C, hC, fun δ γ t Λ N H b z m hδ hδ1 hH hr ht ht1 hN hz hZ => ?_⟩
  set B := b*H with hBdef
  have hZB : 2*(z*H) ≤ B := by rw [← mul_assoc]; exact Nat.mul_le_mul_right H hz
  have key (i : ℕ) (hi : i < m/H/b) (k : ℕ) (hk : k ∈ blockCore b z i) :=
    h δ t (k*H) H m hδ hδ1 hH hr ht ht1 (fun g => pinL δ γ Λ N B g i)
      (fun g => pinR δ γ Λ N B (z*H) g i) (pick_measurable δ γ Λ N _) (pick_measurable δ γ Λ N _)
  have pos (i k : ℕ) (hk : k ∈ blockCore b z i) :
      i*B + z*H ≤ k*H ∧ k*H + H ≤ i*B + (B-z*H) := by
    rw [blockCore, Finset.mem_Ico] at hk
    have h1 := Nat.mul_le_mul_right H hk.1
    have h2 := Nat.mul_le_mul_right H (show k+1 ≤ i*b + (b-z) from hk.2)
    have e1 : (i*b+z)*H = i*B + z*H := by rw [hBdef]; ring
    have e2 : (i*b+(b-z))*H = i*B + (B-z*H) := by
      rw [Nat.add_mul, Nat.sub_mul, mul_assoc]
    rw [e1] at h1
    rw [e2, Nat.add_mul, one_mul] at h2
    exact ⟨h1, h2⟩
  have one (i : ℕ) (hi : i ∈ Finset.range (m/H/b)) (k : ℕ) (hk : k ∈ blockCore b z i) := by
    obtain ⟨p1, p2⟩ := pos i k hk
    have hiB : (i+1)*B ≤ m := block_end (Finset.mem_range.1 hi)
    exact key i (Finset.mem_range.1 hi) k hk
      (fun g => by have := pinL_mem (δ := δ) (γ := γ) (g := g) (B := B) hN hZ i; omega)
      (fun g => by have := pinR_mem (δ := δ) (γ := γ) (g := g) hN hZ hZB i; omega)
      (fun g => by have := pinR_mem (δ := δ) (γ := γ) (g := g) hN hZ hZB i; omega)
      (fun g θ => pick_shift hN θ (.inl (by rw [hZ]; exact p1)) g)
      (fun g θ => pick_shift hN θ (.inr p2) g)
  refine ⟨integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun k hk =>
    (one i hi k hk).1, ?_⟩
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun k hk => (one i hi k hk).1]
  calc _ ≤ ∑ _i ∈ Finset.range (m/H/b), (b:ℝ) * (C*t^2) := Finset.sum_le_sum fun i hi => by
        rw [integral_finsetSum _ fun k hk => (one i hi k hk).1]
        refine (Finset.sum_le_sum fun k hk => (one i hi k hk).2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (blockCore b z i).card ≤ b := by rw [blockCore, Nat.card_Ico]; omega
        have : ((blockCore b z i).card : ℝ) ≤ b := Nat.cast_le.2 this
        gcongr
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The mean of `path_bound`.** -/
theorem path_mean : ∃ C : ℝ, 0 < C ∧ ∀ (δ γ t τ q : ℝ) (G Λ N H b z m : ℕ)
    (π π' : (ℕ → ℝ) → Finset ℕ), 0 < δ → δ ≤ 1/128 → 0 < γ → γ ≤ 1/64 → γ/2 ≤ G*δ → G*δ ≤ γ →
    2*G ≤ Λ → 0 < N → Even Λ → 0 < H → H*δ ≤ 1 → 0 < b → Even b → 2*z ≤ b → 2*N*Λ = z*H →
    0 < t → t ≤ 1 → 0 < τ → (∀ c, gaussLaw.real (NoPin δ γ Λ N c) ≤ q) →
    (∀ g, Part (π g) m) → (∀ g, Part (π' g) m) →
    (∀ P, MeasurableSet {g | π g = P}) → (∀ P, MeasurableSet {g | π' g = P}) →
    Integrable (fun g => tot (cst δ (path δ g)) (π g) 0 m) gaussLaw →
    Integrable (fun g => tot (cst δ (path δ g)) (π' g) 0 m) gaussLaw →
    Integrable (fun g => ∑ k ∈ Finset.range (m/H), |cellSlope δ (path δ g) (π g) (k*H) H -
        cellSlope δ (path δ g) (π' g) (k*H) H|) gaussLaw ∧
    ∫ g, ∑ k ∈ Finset.range (m/H), |cellSlope δ (path δ g) (π g) (k*H) H -
        cellSlope δ (path δ g) (π' g) (k*H) H| ∂gaussLaw ≤
      ((m/H/b : ℕ) * (b * (C*t^2)) + b * ((∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw) +
          (∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw -
          ∫ g, best (cst δ (path δ g)) 0 m ∂gaussLaw) + 24*γ*(m/H/b : ℕ)))/(2*t) +
      δ*(H*(b + 2*z*(m/H/b : ℕ) + b*(2*((m/H/b : ℕ)*q) +
          12 * (1 / ((Λ*δ/2)^2 * ((b*H : ℕ)*δ)) + 2 / (Λ*δ/2)^3) *
            (∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw +
              ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw))))/(2*τ) +
      τ * (∫ g, tot (cst δ (path δ g)) (π g) 0 m ∂gaussLaw +
        ∫ g, tot (cst δ (path δ g)) (π' g) 0 m ∂gaussLaw) := by
  obtain ⟨C, hC, hsec⟩ := second_sum
  refine ⟨C, hC, fun δ γ t τ q G Λ N H b z m π π' hδ hδ1 hγ hγ1 hG hG1 hGΛ hN hΛ hH hr hb hbe hz hZ
    ht ht1 hτ hq hπ hπ' hm hm' hF hF' => ?_⟩
  obtain ⟨iS, eS⟩ := hsec δ γ t Λ N H b z m hδ (by linarith) hH hr ht ht1 hN hz hZ
  obtain ⟨i1, e1⟩ := noPin_mean hq (m/H/b) fun i => i*(b*H)
  obtain ⟨i2, e2⟩ := noPin_mean hq (m/H/b) fun i => i*(b*H)+(b*H-z*H)
  have iB := best_cst_integrable hδ 0 m
  set J := m/H/b
  set κ := 12 * (1 / ((Λ*δ/2)^2 * ((b*H : ℕ)*δ)) + 2 / (Λ*δ/2)^3)
  set S : (ℕ → ℝ) → ℝ := fun g => ∑ i ∈ Finset.range J, ∑ k ∈ blockCore b z i,
      second δ (path δ g) t (k*H) H (pinL δ γ Λ N (b*H) g i) (pinR δ γ Λ N (b*H) (z*H) g i)
  set n1 : (ℕ → ℝ) → ℝ := fun g =>
    ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*(b*H))).indicator (1 : (ℕ → ℝ) → ℝ) g
  set n2 : (ℕ → ℝ) → ℝ := fun g =>
    ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*(b*H)+(b*H-z*H))).indicator (1 : (ℕ → ℝ) → ℝ) g
  set F : (ℕ → ℝ) → ℝ := fun g => tot (cst δ (path δ g)) (π g) 0 m
  set F' : (ℕ → ℝ) → ℝ := fun g => tot (cst δ (path δ g)) (π' g) 0 m
  set M : (ℕ → ℝ) → ℝ := fun g => best (cst δ (path δ g)) 0 m
  set D : (ℕ → ℝ) → ℝ := fun g => ∑ k ∈ Finset.range (m/H),
    |cellSlope δ (path δ g) (π g) (k*H) H - cellSlope δ (path δ g) (π' g) (k*H) H| with hD
  set c0 : ℝ := b*(24*γ*J)/(2*t) + δ*(H*(b+2*z*J))/(2*τ) with hc0
  set c1 : ℝ := 1/(2*t) with hc1
  set c2 : ℝ := δ*(H*b)/(2*τ) with hc2
  set c3 : ℝ := b/(2*t) + δ*(H*(b*κ))/(2*τ) + τ with hc3
  set c4 : ℝ := -(2*b/(2*t)) with hc4
  have hbd (g : ℕ → ℝ) : D g ≤
      c1 * S g + (c2 * (n1 g + n2 g) + (c3 * (F g + F' g) + (c4 * M g + c0))) := by
    refine (path_bound hδ hδ1 hγ hγ1 hG hG1 hGΛ hN hΛ hH hb hbe hz hZ (hπ g) (hπ' g) ht hτ g).trans
      (le_of_eq ?_)
    simp only [hc0, hc1, hc2, hc3, hc4, S, n1, n2, F, F', M]
    ring
  have j1 : Integrable (fun g => c1 * S g) gaussLaw := iS.const_mul c1
  have j2 : Integrable (fun g => c2 * (n1 g + n2 g)) gaussLaw := (i1.add i2).const_mul c2
  have j3 : Integrable (fun g => c3 * (F g + F' g)) gaussLaw := (hF.add hF').const_mul c3
  have j4 : Integrable (fun g => c4 * M g + c0) gaussLaw :=
    (iB.const_mul c4).add (integrable_const c0)
  have j34 : Integrable (fun g => c3 * (F g + F' g) + (c4 * M g + c0)) gaussLaw := j3.add j4
  have j24 : Integrable (fun g => c2 * (n1 g + n2 g) + (c3 * (F g + F' g) + (c4 * M g + c0)))
    gaussLaw := j2.add j34
  have hΦ := j1.add j24
  have hDm : Measurable D := by
    refine Finset.measurable_sum _ fun k _ => ?_
    have a1 := partition_measurable hm (f := fun P g => cellSlope δ (path δ g) P (k*H) H)
      fun P => cellSlope_measurable δ P _ _
    have a2 := partition_measurable hm' (f := fun P g => cellSlope δ (path δ g) P (k*H) H)
      fun P => cellSlope_measurable δ P _ _
    exact continuous_abs.measurable.comp (a1.sub a2)
  have hD0 (g : ℕ → ℝ) : 0 ≤ D g := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDi : Integrable D gaussLaw := hΦ.mono' hDm.aestronglyMeasurable (ae_of_all _ fun g => by
    rw [Real.norm_of_nonneg (hD0 g)]; exact hbd g)
  refine ⟨hDi, (integral_mono hDi hΦ hbd).trans ?_⟩
  have e : ∫ g, (c1 * S g + (c2 * (n1 g + n2 g) + (c3 * (F g + F' g) + (c4 * M g + c0))))
      ∂gaussLaw = c1 * ∫ g, S g ∂gaussLaw + (c2 * (∫ g, n1 g ∂gaussLaw + ∫ g, n2 g ∂gaussLaw) +
        (c3 * (∫ g, F g ∂gaussLaw + ∫ g, F' g ∂gaussLaw) + (c4 * ∫ g, M g ∂gaussLaw + c0))) := by
    rw [integral_add j1 j24, integral_add j2 j34, integral_add j3 j4,
      integral_add (iB.const_mul c4) (integrable_const c0), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_add i1 i2,
      integral_add hF hF', integral_const, probReal_univ, one_smul]
  refine (le_of_eq e).trans ?_
  have f1 : c1 * ∫ g, S g ∂gaussLaw ≤ c1 * (J * (b * (C*t^2))) :=
    mul_le_mul_of_nonneg_left eS (by positivity)
  have f2 : c2 * (∫ g, n1 g ∂gaussLaw + ∫ g, n2 g ∂gaussLaw) ≤ c2 * (J*q + J*q) :=
    mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
  refine (add_le_add f1 (add_le_add_left f2 _)).trans (le_of_eq ?_)
  simp only [hc0, hc1, hc2, hc3, hc4]
  ring

end OracleCount.PhiFinite

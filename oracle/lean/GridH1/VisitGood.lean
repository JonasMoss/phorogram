module

public import GridH1.VisitCount
public import PilotFine.Few

/-! # Quiet cells of a fixed set that contain a knot

`good_cells` in `GridCounts` for cells of a set S₀ of share at most μ among the cells of depth d+m.
The bound gains the factor μ^β, for β < 1/6, from the bound for the time in a small set.
`good_few` derives it from any bound for the windows, for curves with few cells of large energy. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open PilotFine
variable {β : ℝ} {d m : ℕ}

/-- A bound for all windows and all samples: the time in the tube over the cells of S₀ is at most
K r, and the fourth moment of K is at most M times the share of S₀ to the power 4 β. -/
def NodeBound (β M : ℝ) : Prop := ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ (n d m j : ℕ) (i : Fin (2^(d+j))) (S₀ : Finset ℕ), 0 < n → j ≤ m → width (d+j) ≤ 1/2 →
      1 ≤ (n:ℝ)*width (d+m) →
    ∃ K : (Fin n → ℝ) → ℝ, (∀ X, nodeShare d m j i S₀ ≤ K X) ∧
      Integrable (fun X => K X^4) (iidLaw (densLaw f) n) ∧
      (∫ X, K X^4 ∂iidLaw (densLaw f) n) ≤ M*nodeShare d m j i S₀^(4*β) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ u, HasEnergyOn u 0 1 1 →
        ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        volume.real ((⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k) ∩
          timeTubeSet (preState (1/√((n:ℝ)*width (d+j)))
            (windowJumps (left (d+j) i) (width (d+j)) (times f X))) u r) ≤ K X*r

/-- The factor of one window: the time in the tube over the cells of S₀. -/
theorem node_factor (hβ : 0 ≤ β) (hβ' : β < 1/6) : ∃ M : ℝ, 0 ≤ M ∧ NodeBound β M := by
  obtain ⟨M, hM⟩ := rare_window hβ hβ'
  refine ⟨|M 4|+1, by positivity, fun {f g} hf n d m j i S₀ hn hj hhalf hcount => ?_⟩
  have := hf.prob
  set x := nodeShare d m j i S₀
  have hx : 0 ≤ x := nodeShare_nonneg _ _ _ _ _
  have hwj := width_pos (d+j)
  have hwm := width_pos (d+m)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : (x^β)^4 = x^(4*β) := by rw [← rpow_natCast, ← rpow_mul hx]; ring_nf
  have hvol := volume_cells (a := left (d+j) i) hwj (d+m) (inNode d m j i S₀)
  change _ = x at hvol
  rcases (inNode d m j i S₀).eq_empty_or_nonempty with he | hne
  · refine ⟨fun _ => x^β, fun _ => by
      rw [show x = 0 by simp [x, nodeShare, he]]; positivity, integrable_const _, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul, hp]
      exact le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg (M 4)])
    · refine ae_of_all _ fun X u _ r hr => ?_
      have : 0 ≤ r := (by positivity : (0:ℝ) ≤ 1/√((n:ℝ)*width (d+j))).trans hr.1
      simp only [he, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, empty_inter,
        measureReal_empty]
      positivity
  have hwmj : width (d+m) ≤ width (d+j) := width_anti.antitone (by omega)
  have hnb : 1 ≤ (n:ℝ)*width (d+j) := hcount.trans (by gcongr)
  have hx1 : x ≤ 1 := by
    rw [← hvol]
    refine (measureReal_mono (iUnion₂_subset (t := Ioc (0:ℝ) 1) fun k hk => ?_) (by simp)).trans
      (by simp)
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hk
    refine Ioc_subset_Ioc (div_nonneg (by linarith) hwj.le) ?_
    rw [div_le_one hwj]; linarith
  have hxl : 1/((n:ℝ)*width (d+j)) ≤ x := by
    have h1 : (1:ℝ) ≤ (inNode d m j i S₀).card := by exact_mod_cast hne.card_pos
    calc 1/((n:ℝ)*width (d+j)) ≤ width (d+m)/width (d+j) := by
          rw [div_le_div_iff₀ (by positivity) hwj]; nlinarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxl
  have hab : left (d+j) i + width (d+j) ≤ 1 := by
    have := right_le (d := d+j) i.isLt
    linarith [right_sub_left (d+j) i]
  obtain ⟨R, -, hR1, hR, hRa⟩ := hM f g hf n hn (left (d+j) i) (width (d+j))
    (1/√((n:ℝ)*width (d+j))) x (left_nonneg _ _) hwj hab hhalf (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb))
    (by rw [div_pow, sq_sqrt (by positivity)]; field_simp)
    (by rw [div_pow, sq_sqrt (by positivity), one_pow]; exact hxl) hx1
    (⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k)
    (by
      rw [← hvol]
      exact measureReal_mono inter_subset_left
        (measure_biUnion_lt_top (Finset.finite_toSet _) fun _ _ => measure_Ioc_lt_top).ne)
  refine ⟨fun X => R X*x^β, fun X => ?_, ?_, ?_, ?_⟩
  · have h1 := rpow_le_rpow_of_exponent_ge hxpos hx1 (show β ≤ 1 by linarith)
    rw [rpow_one] at h1
    exact h1.trans (le_mul_of_one_le_left (by positivity) (hR1 X))
  · simp only [mul_pow]; exact (hR 4).1.mul_const _
  · simp only [mul_pow]
    rw [integral_mul_const, hp]
    exact mul_le_mul_of_nonneg_right 
      ((hR 4).2.trans ((le_abs_self _).trans (by linarith))) (by positivity)
  · filter_upwards [hRa] with X hX u hu r hr
    exact (hX u hu r hr).trans_eq (by ring)

/-- **Quiet cells of S₀ with a knot**, for all curves with few cells of large energy at once, from a
bound for the windows. -/
theorem good_few {M A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hβ : 0 ≤ β) (hβ' : 4*β ≤ 1) (hM : 0 ≤ M)
    (hnode : NodeBound β M) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J, ∀ (S₀ : Finset ℕ) (μ s : ℝ), 0 < μ →
    (S₀.card:ℝ) ≤ μ*2^(d+m) → 1 ≤ s →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw (densLaw f) n ≤ A*(s*(T*√((2:ℝ)^m)*μ^β)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, Few v d J (D X) → ∀ S ⊆ S₀,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietAt s n T (times f X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  refine ⟨900*(2+2*A₀+4*M), by positivity, ?_⟩
  intro n T d J hT hs f g hf D hD0 hDi hDm m hmJ S₀ μ s hμ hS₀ hs1
  have := hf.prob
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hs0 : 0 < s := by linarith
  have hex (j : ℕ) (i : Fin (2^(d+j))) := fun hj : j ≤ m =>
    hnode hf n d m j i S₀ hn hj (hs.half j (hj.trans hmJ)) (hs.count m hmJ)
  choose! K hK using hex
  have hμβ : 0 < μ^β := by positivity
  have hK0 (j) (hj : j ≤ m) (i X) : 0 ≤ K j i X :=
    (nodeShare_nonneg _ _ _ _ _).trans ((hK j i hj).1 X)
  obtain ⟨U, hU, hU0, hUm, hUs⟩ := few_sum_total (P := iidLaw (densLaw f) n) (T := T)
    (A := 2+2*A₀) (M := 4*M) (m := m+1) (B := fun j => 2^(d+j))
    (K := fun j i X => K j i X/μ^β) (D := fun X => (2:ℝ)^d+2*D X) hT'.le
    (fun j hj i X => div_nonneg (hK0 j (by omega) i X) hμβ.le)
    (fun j hj i => by
      simp only [div_pow]; exact (hK j i (by omega)).2.1.div_const _)
    (fun j hj => by
      have hj' : j ≤ m := by omega
      have hp : (μ^β)^4 = μ^(4*β) := by rw [← rpow_natCast, ← rpow_mul hμ.le]; ring_nf
      simp only [div_pow, integral_div, hp]
      rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
      refine (Finset.sum_le_sum fun i _ => (hK j i hj').2.2.1).trans ?_
      rw [← Finset.mul_sum]
      have h1 := share_power (p := 4*β) (by positivity) hβ' hμ
        (fun i : Fin (2^(d+j)) => nodeShare d m j i S₀) (fun i => nodeShare_nonneg _ _ _ _ _)
        (nodeShare_sum j S₀ hS₀)
      refine (mul_le_mul_of_nonneg_left h1 hM).trans ?_
      push_cast
      rw [pow_add]
      calc _ = 2*M*(2^j*μ^(4*β))*2^d := by ring
        _ ≤ 2*M*(2^j*μ^(4*β))*(2*T) := mul_le_mul_of_nonneg_left hs.root (by positivity)
        _ = _ := by ring)
    (fun X => by have := hD0 X; positivity)
    ((integrable_const _).add (hDi.const_mul 2))
    (by
      rw [integral_add (integrable_const _) (hDi.const_mul 2), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      nlinarith [hs.root])
    (by positivity)
  have hsm : 0 < √((2:ℝ)^m) := by positivity
  refine ⟨fun X => 45*s*√((2:ℝ)^m)*μ^β/T*U X, hU.const_mul _, fun X => by
    have := hU0 X; positivity, ?_, ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ 45*s*√((2:ℝ)^m)*μ^β/T*(20*(2+2*A₀+4*M)*T^2) :=
          mul_le_mul_of_nonneg_left hUm (by positivity)
      _ = _ := by field_simp; ring
  · have hae : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j : ℕ, ∀ i : Fin (2^(d+j)), j ≤ m →
        ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        volume.real ((⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k) ∩
          timeTubeSet (preState (1/√((n:ℝ)*width (d+j)))
            (windowJumps (left (d+j) i) (width (d+j)) (times f X))) u r) ≤ K j i X*r := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
      by_cases hj : j ≤ m
      · filter_upwards [(hK j i hj).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hj h).elim
    filter_upwards [hae, hf.reg n] with X hX hR v hv S hSS hS
    obtain ⟨t, htc, htp, hcov⟩ := few_stopping (hD0 X) hv hmJ
    have h1 := leaves_count (w := times f X) (v := v) hR.inj hT' hs1 hs.cube (hs.count m hmJ) hSS t
      (fun j i => K j i X) (fun j hj i _ => (hK j i hj).1 X) (fun j hj i _ => hX j i hj) htp
      (fun k hk => hcov _ ⟨(left_nonneg _ _).trans_lt (left_lt_right _ _), right_le (hS k hk).1⟩)
      fun k hk => (hS k hk).2
    rw [leaves_scale hT' hμβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hUs X t fun j hj => htc j (by omega))
      (by positivity))

/-- A curve of energy E has at most E cells of any depth with energy above one. -/
theorem few_of_energy {v : ℝ → ℝ} {E : ℝ} (hE : 0 ≤ E) (hv : HasEnergyOn v 0 1 E) (d J : ℕ) :
    Few v d J E := fun j _ => by
  let I := {k : Fin (2^(d+j)) // ¬ HasEnergyOn v (left (d+j) k) (right (d+j) k) 1}
  have h1 := hv.failing_card (ι := I) (s := fun i => left (d+j) i.1) (t := fun i => right (d+j) i.1)
    ⟨fun _ => left_nonneg _ _, fun _ => left_lt_right _ _, fun i => right_le i.1.isLt,
      fun i k hik => (lt_or_gt_of_ne fun e => hik (Subtype.ext (Fin.ext e))).imp
        ((left_mono _).monotone ·) ((left_mono _).monotone ·)⟩ fun i => i.2
  have h2 : ((Finset.range (2^(d+j))).filter fun k =>
      ¬ HasEnergyOn v (left (d+j) k) (right (d+j) k) 1).card ≤ Fintype.card I := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective (Finset.univ : Finset I)
      (f := fun i => i.1.val) fun a b h => Subtype.ext (Fin.ext h)]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_image.mpr ⟨⟨⟨k, Finset.mem_range.mp h3⟩, h4⟩, Finset.mem_univ _, rfl⟩
  exact ((Nat.cast_le.mpr h2).trans h1).trans
    (le_mul_of_one_le_left hE (one_le_pow₀ (by norm_num)))

/-- `good_few` for curves of energy at most 2 D. -/
theorem good_energy {M A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hβ : 0 ≤ β) (hβ' : 4*β ≤ 1) (hM : 0 ≤ M)
    (hnode : NodeBound β M) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J, ∀ (S₀ : Finset ℕ) (μ s : ℝ), 0 < μ →
    (S₀.card:ℝ) ≤ μ*2^(d+m) → 1 ≤ s →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw (densLaw f) n ≤ A*(s*(T*√((2:ℝ)^m)*μ^β)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ S ⊆ S₀,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietAt s n T (times f X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  obtain ⟨A, hA, h⟩ := good_few (A₀ := 2*A₀) (by positivity) hβ hβ' hM hnode
  refine ⟨A, hA, fun n T d J hT hs {f g} hf D hD0 hDi hDm m hm S₀ μ s hμ hS₀ hs1 => ?_⟩
  obtain ⟨U, h1, h2, h3, h4⟩ := h n T d J hT hs hf (fun X => 2*D X)
    (fun X => mul_nonneg zero_le_two (hD0 X)) (hDi.const_mul 2)
    (by rw [integral_const_mul]; linarith) m hm S₀ μ s hμ hS₀ hs1
  refine ⟨U, h1, h2, h3, ?_⟩
  filter_upwards [h4] with X hX v hv using
    hX v (few_of_energy (mul_nonneg zero_le_two (hD0 X)) hv d J)

/-- Quiet cells of S₀ with a knot, for all curves of energy at most 2 D at once. -/
theorem good_cells_in {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hβ : 0 ≤ β) (hβ' : β < 1/6) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J, ∀ (S₀ : Finset ℕ) (μ s : ℝ), 0 < μ →
    (S₀.card:ℝ) ≤ μ*2^(d+m) → 1 ≤ s →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw (densLaw f) n ≤ A*(s*(T*√((2:ℝ)^m)*μ^β)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ S ⊆ S₀,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietAt s n T (times f X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  obtain ⟨M, hM, hnode⟩ := node_factor hβ hβ'
  exact good_energy hA₀ hβ (by linarith) hM hnode

end OracleCount.GridH1

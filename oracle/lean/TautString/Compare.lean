module

public import TautString.Approach
public import TautString.Gap

/-! # The sample against the Gaussian model

`sample_compare`: for a fixed window and all fine meshes, the probabilities of the events of
`Majorant.lean` for the sample are close to those of the Gaussian model, when n is large. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk MeshExcess

variable {f g : ℝ → ℝ} {x θ lam : ℝ} {K l m n : ℕ} {u η : ℝ}

/-- The half-width of the window. -/
def width (lam : ℝ) (K n : ℕ) : ℝ := K*(lam/cube n)

theorem mesh_first (hl : 0 < l) : mesh x lam (K*l) l n 0 = x - width lam K n := by
  have : (0:ℝ) < l := by exact_mod_cast hl
  simp only [mesh, at_, width]; push_cast; field_simp; ring

theorem mesh_mid : mesh x lam m l n m = x := by simp [mesh, at_]

theorem mesh_last (hl : 0 < l) : mesh x lam (K*l) l n (2*(K*l)) = x + width lam K n := by
  have : (0:ℝ) < l := by exact_mod_cast hl
  simp only [mesh, at_, width]; push_cast; field_simp; ring

/-- The scaled path moves little inside the cells. -/
theorem cell_move (h : Falls f g x θ lam) (hn : 0 < n) (hl : 0 < l) {X : Fin n → ℝ}
    (hc : Calm f X (rho θ lam n) η (mesh x lam (K*l) l n) (2*(K*l)))
    (hd : ∀ t : ℝ, |t| ≤ K → |rho θ lam n * (prim f (at_ x lam n t) - prim f x -
      line f x θ lam u n * (at_ x lam n t - x)) + (t^2 + 2*u*t)| ≤ η/4)
    (hη : (2*K+2*|u|)/l ≤ η/2) :
    ∀ j < 2*(K*l), ∀ y ∈ Icc (mesh x lam (K*l) l n j) (mesh x lam (K*l) l n (j+1)),
      |rho θ lam n * (upCdf X y - line f x θ lam u n * y) -
        rho θ lam n * (upCdf X (mesh x lam (K*l) l n j) -
          line f x θ lam u n * mesh x lam (K*l) l n j)| ≤ 2*η := by
  intro j hj y hy
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hw : 0 < lam/cube n := div_pos h.len (cube_pos hn)
  set t := (y-x)/(lam/cube n)
  set s := ((j:ℝ)-(K*l:ℕ))/l
  have ey : y = at_ x lam n t := by simp only [at_, t]; rw [div_mul_cancel₀ _ hw.ne']; ring
  have ez : mesh x lam (K*l) l n j = at_ x lam n s := rfl
  have ez' : mesh x lam (K*l) l n (j+1) = at_ x lam n (s+1/l) := by
    simp only [mesh, s]; congr 1; push_cast; ring
  have mono {a b : ℝ} : at_ x lam n a ≤ at_ x lam n b ↔ a ≤ b := by
    simp only [at_, add_le_add_iff_left]; exact mul_le_mul_iff_left₀ hw
  have h1 := hc j hj y hy
  rw [ez, ez', ey, mem_Icc, mono, mono] at hy
  have hs1 : -(K:ℝ) ≤ s := by
    simp only [s]; rw [le_div_iff₀ hl']; push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hs2 : s + 1/l ≤ K := by
    have : (j:ℝ)+1 ≤ 2*(K*l) := by exact_mod_cast hj
    simp only [s]; rw [← add_div, div_le_iff₀ hl']; push_cast; linarith
  have hinv : 0 < 1/(l:ℝ) := by positivity
  have h2 := hd t (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h3 := hd s (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h4 : |(t^2+2*u*t) - (s^2+2*u*s)| ≤ η/2 := by
    refine le_trans ?_ hη
    rw [show (t^2+2*u*t) - (s^2+2*u*s) = (t+s+2*u)*(t-s) by ring, abs_mul, div_eq_mul_one_div]
    refine mul_le_mul ?_ (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_nonneg _)
      (by positivity)
    exact abs_le.mpr ⟨by linarith [hy.1, neg_abs_le u], by linarith [hy.2, le_abs_self u]⟩
  rw [ey, ez] at h1 ⊢
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The events for the sample lie between events for the scaled count errors. -/
theorem sample_sandwich (h : Falls f g x θ lam) (hn : 0 < n) (hK : 0 < K) (hl : 0 < l)
    {X : Fin n → ℝ} (hX : ∀ j ≤ 2*(K*l), ∀ i, X i ≠ mesh x lam (K*l) l n j)
    (hc : Calm f X (rho θ lam n) η (mesh x lam (K*l) l n) (2*(K*l)))
    (hd : ∀ t : ℝ, |t| ≤ K → |rho θ lam n * (prim f (at_ x lam n t) - prim f x -
      line f x θ lam u n * (at_ x lam n t - x)) + (t^2 + 2*u*t)| ≤ η/4)
    (hη : (2*K+2*|u|)/l ≤ η/2) :
    let H := hillVec (K*l) l u
      (errVec f (√l*(rho θ lam n/n)) (mesh x lam (K*l) l n) (2*(K*l)) X)
    let c := line f x θ lam u n
    let w := width lam K n
    (RightUp (upCdf X) x w c → BeatEq (-(7*η)) H (K*l)) ∧
    (Beat (7*η) H (K*l) → RightUp (upCdf X) x w c) ∧
    (LeftUp (upCdf X) x w c → ¬ Beat (7*η) H (K*l)) ∧
    (¬ BeatEq (-(7*η)) H (K*l) → (∃ j ∈ Finset.Ioc (K*l) (2*(K*l)), H (K*l) + 7*η < H j) →
      LeftUp (upCdf X) x w c) := by
  intro H c w
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hm : 0 < K*l := Nat.mul_pos hK hl
  have hη0 : 0 ≤ η := by linarith [(abs_nonneg _).trans (hd 0 (by simp))]
  have hρ : 0 < rho θ lam n := div_pos (by have := cube_pos hn; positivity) h.unit
  obtain ⟨a, ha⟩ := mesh_close (η := η) (u := u) (m := K*l) h hn hl hX fun j hj => by
    have h1 := hd (((j:ℝ)-(K*l:ℕ))/l) (by
      rw [abs_le, le_div_iff₀ hl', div_le_iff₀ hl']
      have : (j:ℝ) ≤ 2*(K*l) := by exact_mod_cast hj
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      constructor <;> linarith)
    exact h1.trans (by linarith)
  have hz : StrictMono (mesh x lam (K*l) l n) := by
    intro i j hij
    have : 0 < lam/cube n := div_pos h.len (cube_pos hn)
    unfold mesh at_
    gcongr
  have key := sandwich (V := fun y => rho θ lam n * (upCdf X y - c*y)) (H := H) hz hm ha
    (cell_move h hn hl hc hd hη)
  simpa only [RightUp, LeftUp, mesh_mid, mesh_first hl, mesh_last hl, mul_lt_mul_iff_right₀ hρ] using key

/-- **Comparison with the Gaussian model.** -/
theorem sample_compare (h : Falls f g x θ lam) (hK : 0 < K) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |(iidLaw (densLaw f) n).real {X | RightUp (upCdf X) x (width lam K n)
        (line f x θ lam u n)} - cross K l u| ≤ ε ∧
      |(iidLaw (densLaw f) n).real {X | LeftUp (upCdf X) x (width lam K n)
        (line f x θ lam u n)} - (1 - cross K l u)| ≤ ε := by
  have := h.dens.prob
  obtain ⟨η₀, hη₀, hgap⟩ := gap hK u (show 0 < ε/8 by positivity)
  obtain ⟨C, hC, hosc⟩ := osc_bound
  set η := η₀/7
  have hη : 0 < η := by positivity
  have e7 : 7*η = η₀ := by simp only [η]; ring
  have t1 : Tendsto (fun l : ℕ => C*K/η^4*(1/(l:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C*K/η^4)
  have t2 : Tendsto (fun l : ℕ => (2*K+2*|u|)*(1/(l:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*K+2*|u|)
  filter_upwards [hgap, t1.eventually_le_const (show 0 < ε/8 by positivity),
    t2.eventually_le_const (show 0 < η/2 by positivity), eventually_gt_atTop 0]
    with l ⟨hT, hZ⟩ hl1 hl2 hl
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  set m := K*l
  let A₁ := {v : EuclideanSpace ℝ (Fin (2*m)) | BeatEq (-(7*η)) (hillVec m l u v) m}
  let A₂ := {v : EuclideanSpace ℝ (Fin (2*m)) | ¬ Beat (7*η) (hillVec m l u v) m}
  let A₃ := {v : EuclideanSpace ℝ (Fin (2*m)) | ∀ j ∈ Finset.Ioc m (2*m),
    hillVec m l u v j ≤ hillVec m l u v m + 7*η}
  have c1 : IsClosed A₁ := beatEq_closed m l u _
  have c2 : IsClosed A₂ := (beat_open m l u _).isClosed_compl
  have c3 : IsClosed A₃ := by
    have e : A₃ = ⋂ j ∈ Finset.Ioc m (2*m),
      {v | hillVec m l u v j ≤ hillVec m l u v m + 7*η} := by ext; simp [A₃]
    rw [e]
    exact isClosed_biInter fun j _ =>
      isClosed_le (hillVec_continuous m l u j) ((hillVec_continuous m l u m).add_const _)
  have hlim (g : ℕ → ℝ) (j : ℕ) (hj : j ≤ 2*m) := hillVec_limit m l u g hj
  -- the same events in the model
  have hT' : gaussLaw.real {g | BeatEq (-η₀) (hill m l u g) m ∧ ¬ Beat η₀ (hill m l u g) m} ≤
    ε/8 := hT
  have hZ' : gaussLaw.real {g | ∀ j ∈ Finset.Ioc m (2*m),
    hill m l u g j ≤ hill m l u g m + η₀} ≤ ε/8 := hZ
  have hBm : MeasurableSet {g | Beat 0 (hill m l u g) m} :=
    beat_measurable (fun j => hill_measurable m l u j) 0 m
  have g1 : gaussLaw.real {g | limitVec 1 (2*m) g ∈ A₁} ≤ cross K l u + ε/8 := by
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le {g | Beat 0 (hill m l u g) m}
      {g | BeatEq (-η₀) (hill m l u g) m ∧ ¬ Beat η₀ (hill m l u g) m}).trans
        (by change cross K l u + _ ≤ _; linarith))
    intro g hg
    have hg : BeatEq (-η₀) (hill m l u g) m := by
      rw [← e7]; exact (Beat.congr (hlim g) _).2.mp hg
    by_cases h1 : Beat 0 (hill m l u g) m
    · exact .inl h1
    · exact .inr ⟨hg, fun h2 => h1 (h2.anti hη₀.le)⟩
  have g2 : gaussLaw.real {g | limitVec 1 (2*m) g ∈ A₂} ≤ 1 - cross K l u + ε/8 := by
    have e : gaussLaw.real {g | Beat 0 (hill m l u g) m}ᶜ = 1 - cross K l u :=
      probReal_compl_eq_one_sub hBm
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le {g | Beat 0 (hill m l u g) m}ᶜ
      {g | BeatEq (-η₀) (hill m l u g) m ∧ ¬ Beat η₀ (hill m l u g) m}).trans (by linarith))
    intro g hg
    have hg : ¬ Beat η₀ (hill m l u g) m := by
      rw [← e7]; exact fun h1 => hg ((Beat.congr (hlim g) _).1.mpr h1)
    by_cases h1 : Beat 0 (hill m l u g) m
    · refine .inr ⟨?_, hg⟩
      obtain ⟨j, hj, h2⟩ := h1.eq
      exact ⟨j, hj, fun i hi => by linarith [h2 i hi]⟩
    · exact .inl h1
  have g3 : gaussLaw.real {g | limitVec 1 (2*m) g ∈ A₃} ≤ ε/8 := by
    refine (measureReal_mono fun g hg => ?_).trans hZ'
    intro j hj
    have := hg j hj
    rwa [hlim g j (Finset.mem_Ioc.mp hj).2, hlim g m (by omega), e7] at this
  have hε8 : 0 < ε/8 := by positivity
  filter_upwards [hosc h K l hl η hη, h.drift_limit K u (show 0 < η/4 by positivity),
    h.point_closed m hl c1 hε8, h.point_closed m hl c2 hε8, h.point_closed m hl c3 hε8,
    eventually_gt_atTop 0] with n n1 n2 n3 n4 n5 hn
  set P := iidLaw (densLaw f) n
  have hPp : IsProbabilityMeasure P := by unfold P iidLaw; infer_instance
  let N := {X : Fin n → ℝ | ¬ ∀ j ≤ 2*m, ∀ i, X i ≠ mesh x lam m l n j}
  have hN : P.real N = 0 := by
    have : ∀ᵐ X ∂P, ∀ j ≤ 2*m, ∀ i, X i ≠ mesh x lam m l n j :=
      ae_all_iff.mpr fun j => by
        filter_upwards [ae_ne_point h.dens n (mesh x lam m l n j)] with X hX _ using hX
    rw [measureReal_def, show P N = 0 from ae_iff.mp this, ENNReal.toReal_zero]
  let Q := {X : Fin n → ℝ | ¬ Calm f X (rho θ lam n) η (mesh x lam m l n) (2*m)}
  have hQ : P.real (Q ∪ N) ≤ ε/8 := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hN, add_zero]
    refine n1.trans (le_of_eq_of_le ?_ hl1)
    field_simp
  let ξ (X : Fin n → ℝ) := errVec f (√l*(rho θ lam n/n)) (mesh x lam m l n) (2*m) X
  have key (X : Fin n → ℝ) (hX : X ∉ Q ∪ N) := sample_sandwich (u := u) h hn hK hl
    (X := X) (η := η) (not_not.mp fun h1 => hX (.inr h1)) (not_not.mp fun h1 => hX (.inl h1)) n2
    (by rw [div_eq_mul_one_div]; exact hl2)
  let R := {X : Fin n → ℝ | RightUp (upCdf X) x (width lam K n) (line f x θ lam u n)}
  let L := {X : Fin n → ℝ | LeftUp (upCdf X) x (width lam K n) (line f x θ lam u n)}
  have n3 : P.real (ξ ⁻¹' A₁) ≤ _ := n3
  have n4 : P.real (ξ ⁻¹' A₂) ≤ _ := n4
  have n5 : P.real (ξ ⁻¹' A₃) ≤ _ := n5
  have one (A : Set (Fin n → ℝ)) : 1 ≤ P.real A + P.real Aᶜ := by
    have := measureReal_union_le (μ := P) A Aᶜ
    rwa [union_compl_self, probReal_univ] at this
  have r1 : P.real R ≤ P.real (ξ ⁻¹' A₁) + P.real (Q ∪ N) := by
    refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
    by_cases hb : X ∈ Q ∪ N
    · exact .inr hb
    · exact .inl ((key X hb).1 hX)
  have r2 : P.real Rᶜ ≤ P.real (ξ ⁻¹' A₂) + P.real (Q ∪ N) := by
    refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
    by_cases hb : X ∈ Q ∪ N
    · exact .inr hb
    · exact .inl fun h1 => hX ((key X hb).2.1 h1)
  have r3 : P.real L ≤ P.real (ξ ⁻¹' A₂) + P.real (Q ∪ N) := by
    refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
    by_cases hb : X ∈ Q ∪ N
    · exact .inr hb
    · exact .inl ((key X hb).2.2.1 hX)
  have r4 : P.real Lᶜ ≤ P.real (ξ ⁻¹' A₁) + P.real (ξ ⁻¹' A₃) + P.real (Q ∪ N) := by
    have h0 := measureReal_union_le (μ := P) (ξ ⁻¹' A₁) (ξ ⁻¹' A₃)
    refine (measureReal_mono fun X hX => ?_).trans ((measureReal_union_le
      (ξ ⁻¹' A₁ ∪ ξ ⁻¹' A₃) (Q ∪ N)).trans (add_le_add h0 le_rfl))
    by_cases hb : X ∈ Q ∪ N
    · exact .inr hb
    by_cases h1 : X ∈ ξ ⁻¹' A₁
    · exact .inl (.inl h1)
    · refine .inl (.inr ?_)
      by_contra h2
      refine hX ((key X hb).2.2.2 h1 ?_)
      have h3 : ¬ ∀ j ∈ Finset.Ioc m (2*m),
        hillVec m l u (ξ X) j ≤ hillVec m l u (ξ X) m + 7*η := h2
      push Not at h3
      exact h3
  have o1 := one R
  have o2 := one L
  change |P.real R - _| ≤ ε ∧ |P.real L - _| ≤ ε
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end OracleCount.TautString

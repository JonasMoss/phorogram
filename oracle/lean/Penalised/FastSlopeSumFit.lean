module
public import Penalised.FastSlopeSumSample
import Mathlib.Tactic

/-! Every regular tile admits competitors and all its regular patches are feasible long bins. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumFit
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope SlopeSumSample
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}

structure Site (n k : ℕ) (f : ℝ → ℝ) (α γ w h L p v x : ℝ) : Prop where
  safe : Safe n k f α γ w h L
  left : 0 ≤ x
  right : x+tileWidth h L ≤ 1
  price : p ∈ Icc (L/2) (2*L)
  tilt : |v| ≤ 1
  legal : w ≤ unitWidth f α γ h L p v x/2
  cutoff : h/L^6 < unitWidth f α γ h L p v x/2
  room : unitWidth f α γ h L p v x ≤ tileWidth h L

theorem site_at (R : Safe n k f α γ w h L) (hw : 4*L*w ≤ h) (hc : h/L^6 < h/(4*L))
    (P : Conditions f D S l A) (hb : ∀ e ∈ S, Bounds f α γ h L e)
    (he : e ∈ S) (hx' : e.1 < x) (hy : x+tileWidth h L < e.2)
    (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1) : Site n k f α γ w h L p v x := by
  obtain ⟨hl,_,hu⟩ := P.partition.proper e (P.subset he)
  have hh := R.small.1
  have hm : 0 < L := by linarith [R.level]
  have hq : x ∈ Ioo e.1 e.2 := ⟨hx',(lt_add_of_pos_right _
    (by unfold tileWidth;positivity : 0 < tileWidth h L)).trans hy⟩
  obtain ⟨hr,h₁,h₂⟩ := (hb e he).scale _ hq
  have hd := SlopeBlockExpense.spacing_mem (v := v) (z := ratio f α γ x) R.level hp (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans ((hb e he).tilt _ (Ioo_subset_Icc_self hq)))
  have h₃ : h/(4*L) ≤ unitWidth f α γ h L p v x/2 := by
    rw [div_le_iff₀ (by positivity),unitWidth]
    linarith only [mul_le_mul_of_nonneg_left h₁ hh.le,
      mul_le_mul_of_nonneg_left hd.1 (show 0 ≤ h*PressureIntegral.radius f x*L by positivity)]
  refine ⟨R,hl.trans hx'.le,hy.le.trans hu,hp,hv,?_,hc.trans_le h₃,?_⟩
  · exact le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith only [hw])) h₃
  unfold unitWidth tileWidth
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hh.le) hd.2
    ((by norm_num : (0:ℝ) ≤ 1/2).trans hd.1) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 4) R.level 3) hm.le,hm]

theorem site (R : Safe n k f α γ w h L) (hw : 4*L*w ≤ h) (hc : h/L^6 < h/(4*L))
    (P : Conditions f D S l A) (hb : ∀ e ∈ S, Bounds f α γ h L e)
    (ht : Tiling G S (tileWidth h L)) (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1)
    (hx : x ∈ G) : Site n k f α γ w h L p v x := by
  obtain ⟨e,he,hx',hy⟩ := ht.inside _ hx
  exact site_at R hw hc P hb he hx' hy hp hv

theorem Site.exists_patch (R : Site n k f α γ w h L p v x) :
    ∃ D, Regular f α γ h L p v x D := by
  let u := unitWidth f α γ h L p v x
  have hu : 0 < u := by unfold u; linarith [R.safe.width,R.legal]
  obtain ⟨D,hD⟩ := WienerHorizon.fill (T := tileWidth h L/u) ((one_le_div hu).mpr R.room)
  refine ⟨SlopeBlockPatch.cells x u 1 D,?_,?_⟩
  · have hs := SlopeBlockPatch.piece hD.1 hu zero_lt_one x
    simpa only [SlopeBlockModel.coord,mul_one,mul_zero,add_zero,mul_div_cancel₀ _ hu.ne'] using hs
  intro _ he
  obtain ⟨e,hm,rfl⟩ := Finset.mem_image.mp he
  change SlopeBlockModel.coord x u 1 e.2 - SlopeBlockModel.coord x u 1 e.1 ∈ Icc (u/2) (2*u)
  rw [SlopeBlockModel.length_eq,mul_one]
  obtain ⟨hl,hh⟩ := hD.2 _ hm
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl hu.le],
    by linarith only [mul_le_mul_of_nonneg_left hh hu.le]⟩

theorem Site.legal_patch (R : Site n k f α γ w h L p v x) (hD : Regular f α γ h L p v x D) :
    Feasible w x (x+tileWidth h L) D ∧ longs D (h/L^6) = D :=
  ⟨⟨hD.1,fun _ he => R.legal.trans (hD.2 _ he).1⟩,Finset.filter_true_of_mem
    fun _ he => (R.cutoff.trans_le (hD.2 _ he).1).not_ge⟩

theorem Site.bound (R : Site n k f α γ w h L p v x)
    (Y : Fin n → ℝ) (hD : Regular f α γ h L p v x D) :
    |scoreAt α γ f h L p v Y D| ≤ tileWidth h L * SlopeSumEnvelope.ceiling n k := by
  have hh := R.safe.small.1
  have hl : 0 < L := by linarith [R.safe.level]
  simpa only [add_sub_cancel_left] using SlopeSumEnvelope.patch R.safe R.price R.tilt
    R.left R.right (lt_add_of_pos_right _ (by unfold tileWidth; positivity))
    (R.legal_patch hD).1 Y

end OracleCount.Penalised.Extreme.Fast.SlopeSumFit

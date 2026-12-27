module
public import Penalised.FastSlopeSumRunKeep
public import Penalised.FastSlopeSumOuterShift
public import Penalised.FastSlopeSumOuterFrame
import Mathlib.Tactic

/-! Delete a selected short by keeping its left endpoint and absorbing
it into the bin on its right. See oracle/notes/rare-exterior.md, A proxy
for all exterior choices, and oracle/notes/response-profile.md, Count
tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterDelete
open Real Set Filter ScanSampleRate MarkedPieces ShapeReplace SlopeSumBounds
  SlopeSumRunScale SlopeSumRunEvent SlopeSumMarked SlopeSumOffer

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {D S : Bins}
  {l U α γ w h L K p q v θ x y t u B a b M T δ R Z C : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}

/-- A single logarithmic allowance for deleting any mark of this fit.
Both the scan test and the exterior comparison use this same allowance. -/
structure Bound (Y : Fin n → ℝ) (D : Bins) (α p h L C : ℝ) : Prop where
  level : 0 ≤ L
  nonneg : 0 ≤ C*log L
  pair : ∀ t u B, (t,u) ∈ D → (u,B) ∈ D → u-t ≤ h/L^6 →
    criterion α p Y {(t,u)} + criterion α p Y {(u,B)} - criterion α p Y {(t,B)} ≤ C*log L

theorem deterministic (P : MarkedCell.Model (ext f) g l U M) (ha : 0 ≤ α)
    (hr : ShapeResidual.Ready n w (ShapeHeight.coeff l U 80) α l (M*(2*R)) h L)
    (hw : 0 < w) (hx : 0 ≤ x) (hy : x+tileWidth h L ≤ 1)
    (hR : 0 < R) (hR' : R ≤ L^3) (hb : 0 ≤ b) (hlog : 1 ≤ log L)
    (hT : b*log L ≤ L) (hY : Evidence f Y l U w h L x Z b)
    (hp : p ∈ Icc L (2*L)) (hd : Feasible w x (x+tileWidth h L) D)
    (hs : Separated f Y D h L p δ R T) :
    Bound Y D α p h L ((b+13)*U^α) := by
  have hU := P.pos.trans_le P.ordered
  have hL : 0 ≤ L := by linarith only [hr.level]
  have hl := zero_le_one.trans hlog
  refine ⟨hL,by positivity,?_⟩
  intro t u B ht hu hshort
  have h₁ : u-t < R*h := hs.1 _ ht
  have h₂ : B-u < R*h := hs.1 _ hu
  have h₃ : w ≤ u-t := hd.2 _ ht
  have h₄ : w ≤ B-u := hd.2 _ hu
  have h₅ : 0 ≤ t := hx.trans (hd.1.proper _ ht).1
  have h₆ : B ≤ 1 := (hd.1.proper _ hu).2.2.trans hy
  have hmax : R*h ≤ h*L^3 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hR' hr.pos.le
  have hz := hY.pairs.1 (t,u,B)
    ⟨h₅,h₆,h₃,h₁.le.trans hmax,h₄,h₂.le.trans hmax⟩
    (show u ∈ Icc x (x+tileWidth h L) from
      ⟨(hd.1.proper _ hu).1,(hd.1.proper _ ht).2.2⟩)
  have hm (a) (ha : a ∈ Icc t B) (b) (hb : b ∈ Icc t B) :
      |ext f a-ext f b| ≤ M*(2*R)*h := by
    refine (P.lip a (Icc_subset_Icc h₅ h₆ ha) b (Icc_subset_Icc h₅ h₆ hb)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) P.nn
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h₁,h₂]
  obtain ⟨r,hr',hc⟩ := SlopeSumTerminalCost.pair hr P.dens P.slopes P.pos
    hY.heights ha hw ⟨hL.trans hp.1,hp.2⟩ h₅ h₆ h₃ h₄ (mul_nonneg P.nn (by positivity))
      hm hz (by linarith only [hT]) (.inl hshort)
  have hr₀ := P.pos.trans_le hr'.1
  calc
    _ ≤ (L+b*log L-p+13)*r^α := hc
    _ ≤ ((b+13)*log L)*r^α := mul_le_mul_of_nonneg_right
      (by linarith only [hp.1,hlog]) (rpow_pos_of_pos hr₀ _).le
    _ ≤ ((b+13)*log L)*U^α := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hr₀.le hr'.2 ha) (by positivity)
    _ = _ := by ring

/-- An empty interface needs no deletion. A marked interface has the
same loss bound in every positive reference height. -/
theorem Bound.cut_value (H : Bound Y D α p h L C) (hc : ShapeInterface.Cut D (h/L^6) a t u B)
    (hv : 0 < v) :
    ShapeSwap.value α p v Y a B t u ≤
      ShapeSwap.value α p v Y a B t t + C*log L/v^α := by
  by_cases he : u = t
  · subst u
    exact le_add_of_nonneg_right (div_nonneg H.nonneg (rpow_pos_of_pos hv _).le)
  obtain ⟨ht,hshort⟩ := hc.short he
  have hp := div_le_div_of_nonneg_right (H.pair _ _ _ ht hc.2.1 hshort) (rpow_pos_of_pos hv α).le
  rw [sub_div,add_div,SlopeSumTerminalCost.single,SlopeSumTerminalCost.single,
    SlopeSumTerminalCost.single] at hp
  simp only [ShapeSwap.value,ite_eq_right he,ite_true,add_zero]
  linarith only [hp]

/-- The short contributes no long reward. Removing it saves at least q
even if its neighbour or the merged bin is itself short. -/
theorem Bound.marked_pair (H : Bound Y D α p h L C) (hd : Piece x y D)
    (ht : (t,u) ∈ D) (hu : (u,B) ∈ D) (hs : u-t ≤ h/L^6)
    (hK : 0 ≤ K) (hθ : |θ| ≤ 1) (hq : 0 ≤ q) (γ : ℝ) (f : ℝ → ℝ) :
    let g := marked α p Y (reward γ f h L K θ q Y)
    g (t,u) + g (u,B) + q ≤ g (t,B) + C*log L + 2*K := by
  have ht' : t < u := (hd.proper _ ht).2.1
  have hu' : u < B := (hd.proper _ hu).2.1
  have hsave := SlopeSumTerminalPair.saving ht' hu' hq (.inl hs)
  rw [show fee h L q (t,u) = q by exact ite_eq_left hs] at hsave
  dsimp only [marked]
  rw [(SlopeSumOffer.short hK H.level γ f θ q Y hs).1]
  unfold reward
  linarith only [H.pair _ _ _ ht hu hs,hsave,
    (abs_le.mp (SlopeSumOffer.weight hK hθ γ f h L Y (u,B))).2,
    (abs_le.mp (SlopeSumOffer.weight hK hθ γ f h L Y (t,B))).1]

/-- The merged bin belongs to a feasible tile partition with the same
exterior. This also handles shorts crossing a scan boundary. -/
theorem Bound.merge (H : Bound Y D α p h L C) (hd : Feasible w x y D)
    (hw : 0 < w) (ht : (t,u) ∈ D) (hu : (u,B) ∈ D) (hs : u-t ≤ h/L^6)
    (hK : 0 ≤ K) (hθ : |θ| ≤ 1) (hq : 0 ≤ q) (γ : ℝ) (f : ℝ → ℝ) :
    let g := marked α p Y (reward γ f h L K θ q Y)
    let E := (D \ {(t,u),(u,B)}) ∪ {(t,B)}
    Feasible w x y E ∧ (t,B) ∈ E ∧
      (∑ e ∈ D, g e) ≤ (∑ e ∈ E, g e) + C*log L + 2*K := by
  intro g E
  have h₁ : w ≤ u-t := hd.2 _ ht
  have h₂ : w ≤ B-u := hd.2 _ hu
  have hl := sub_pos.mp (hw.trans_le h₁)
  have hr := sub_pos.mp (hw.trans_le h₂)
  have hsub : {(t,u),(u,B)} ⊆ D :=
    Finset.insert_subset ht (Finset.singleton_subset_iff.mpr hu)
  have hold : Piece t B {(t,u),(u,B)} := by
    rw [← Finset.singleton_union]
    exact (Feasible.singleton hw h₁).1.append (Feasible.singleton hw h₂).1 hl.le hr.le
  have hnew := Feasible.singleton hw (show w ≤ B-t by linarith only [h₁,hr])
  obtain ⟨he,heq⟩ := SlopeSumOuterFrame.change hd hsub hold hnew (hd.1.proper _ ht).1
    (hd.1.proper _ hu).2.2 g
  refine ⟨he,Finset.mem_union_right _ (Finset.mem_singleton_self _),?_⟩
  rw [Finset.sum_singleton,Finset.sum_insert (by simp [hl.ne]),Finset.sum_singleton] at heq
  have hcost := H.marked_pair hd.1 ht hu hs hK hθ hq γ f
  change (∑ e ∈ E, g e) - (∑ e ∈ D, g e) = g (t,B) - (g (t,u)+g (u,B)) at heq
  change g (t,u) + g (u,B) + q ≤ g (t,B) + C*log L + 2*K at hcost
  linarith only [heq,hcost,hq]

/-- One bound for every selected patch on every tile with the retained
evidence and width control. The centre and the price may vary. -/
theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hR : 0 < R) (hb : 0 ≤ b) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x, 0 ≤ x → x+tileWidth (W i) (V i) ≤ 1 →
      ∀ (Y : Fin (N i) → ℝ) Z, Evidence f Y l U (A i) (W i) (V i) x Z b →
      ∀ p ∈ Icc (V i) (2*V i), ∀ F, Feasible (A i) x (x+tileWidth (W i) (V i)) F →
      ∀ δ T, Separated f Y F (W i) (V i) p δ R T → Bound Y F α p (W i) (V i) C := by
  obtain ⟨M,hm⟩ := MarkedPieces.model hf P
  have hu := P.pos.trans_le hm.ordered
  have hr := ShapeResidual.eventually_ready reg P.pos (ShapeHeight.coeff_pos P.pos hu 80).le
    (M*(2*R)) α
  refine ⟨(b+13)*U^α,by positivity,?_⟩
  filter_upwards [hr,reg.pos_w,((tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp
    reg.level).eventually (eventually_ge_atTop R),
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
    SlopeSumRunScale.small_log reg.level b zero_lt_one]
      with i hi hw hR' hlog hsmall x hx hy Y Z hY p hp F hF δ T hs
  exact deterministic hm ha hi hw hx hy hR hR' hb hlog (by simpa using hsmall) hY hp hF hs

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterDelete

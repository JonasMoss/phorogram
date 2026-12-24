module
public import HaarRisk.ExtendBias
public import Information.Threshold
import HaarRisk.Tree
import GridCounts.Join
import BorelCounts.Marked
import AlmostSure.Regular
import Mathlib.Tactic

/-! Deterministically remove all short cells, preserving count-noise control
for every sample simultaneously. Each new bin contains a distinct original
cell with at most one short extension on either side. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.HaarRisk
open Information SharpRisk GeneralPilot
variable {n : ℕ} {f g : ℝ → ℝ} {B Q : Bins} {l x r m τ : ℝ}

private def noise (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  massErr f X e.1 e.2 ^ 2 / (e.2-e.1)

private theorem noise_join (hn : 0 < n) (hQ : FreePartition Q)
    (he : (l,x) ∈ Q) (hr : (x,r) ∈ Q) (X : Fin n → ℝ) :
    ∑ e ∈ joinBin Q l x r, noise f X e ≤ ∑ e ∈ Q, noise f X e := by
  have hlx : l < x := (hQ.proper _ he).2.1
  have hxr : x < r := (hQ.proper _ hr).2.1
  have hne : (x,r) ∈ Q.erase (l,x) :=
    Finset.mem_erase.mpr ⟨fun h => hlx.ne (Prod.mk.inj h).1.symm, hr⟩
  unfold joinBin
  rw [Finset.sum_insert (hQ.not_mem_join he hr), ← Finset.add_sum_erase Q _ he,
    ← Finset.add_sum_erase _ _ hne, ← add_assoc]
  have h := noiseEnergy_nonneg f X hlx hxr
  unfold noiseEnergy at h
  exact add_le_add_left (sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))) _

private def Core (B : Bins) (m τ : ℝ) (e : ℝ × ℝ) :=
  ∃ d ∈ B, e.1 ≤ d.1 ∧ d.2 ≤ e.2 ∧ m*(d.1-e.1) ≤ τ ∧ m*(e.2-d.2) ≤ τ

/-- Scan left to right, joining an undersized cell to its successor. Only
the final cell may need a join in the reverse direction. -/
private theorem scan (f : ℝ → ℝ) (hn : 0 < n) (hm : 0 < m) (ht : 0 < τ)
    (htm : τ ≤ m) (hB : FreePartition B) :
    ∃ Q : Bins, FreePartition Q ∧ Q.card ≤ B.card ∧ (∀ e ∈ Q, τ ≤ m*(e.2-e.1)) ∧
      (∀ e ∈ Q, Core B m τ e) ∧
      ∀ X : Fin n → ℝ, ∑ e ∈ Q, noise f X e ≤ ∑ e ∈ B, noise f X e := by
  classical
  let short := fun e : ℝ × ℝ => m*(e.2-e.1) < τ
  let P := fun Q : Bins => FreePartition Q ∧
    (∀ e ∈ Q, ∃ d ∈ B, e.1 ≤ d.1 ∧ d.2 = e.2 ∧ m*(d.1-e.1) ≤ τ) ∧
    (∀ e ∈ Q, short e → ∀ d ∈ Q, e.2 ≤ d.1 → d ∈ B) ∧
    ∀ X : Fin n → ℝ, ∑ e ∈ Q, noise f X e ≤ ∑ e ∈ B, noise f X e
  have hinit : P B :=
    ⟨hB, fun e he => ⟨e,he,le_rfl,rfl,by simpa using ht.le⟩,
      fun _ _ _ _ hd _ => hd, fun _ => le_rfl⟩
  have hex : ∃ c, ∃ Q, P Q ∧ Q.card = c := ⟨_, B, hinit, rfl⟩
  obtain ⟨Q,⟨hQ,hcore,htail,hcost⟩,hc⟩ := Nat.find_spec hex
  have hcard := hc.trans_le (Nat.find_min' hex ⟨B,hinit,rfl⟩)
  have cor (e) (he : e ∈ Q) : Core B m τ e := by
    obtain ⟨d,hd,hl,hr,h1⟩ := hcore e he
    exact ⟨d,hd,hl,hr.le,h1,by rw [hr]; simpa using ht.le⟩
  by_cases h : (Q.filter short).Nonempty
  case neg =>
    exact ⟨Q,hQ,hcard,fun e he => le_of_not_gt fun h' =>
      h ⟨e,Finset.mem_filter.mpr ⟨he,h'⟩⟩,cor,hcost⟩
  obtain ⟨⟨l,x⟩,he,hmin⟩ := Finset.exists_min_image _ Prod.fst h
  obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
  change m*(x-l) < τ at hs
  have hprev (d) (hd : d ∈ Q) (hlt : d.1 < l) : τ ≤ m*(d.2-d.1) :=
    le_of_not_gt fun h' => hlt.not_ge (hmin d (Finset.mem_filter.mpr ⟨hd,h'⟩))
  obtain ⟨hl,hlx,hx⟩ := hQ.proper _ he
  simp only at hl hlx hx
  rcases hx.eq_or_lt with rfl|hx
  · have hl' : 0 < l := hl.lt_of_ne (by intro h0; subst l; simp at hs; linarith)
    obtain ⟨⟨p,t⟩,hp,hpl⟩ := PartitionOn.prev hQ he hl'
    change t = l at hpl
    subst t
    have hpl : p < l := (hQ.proper _ hp).2.1
    have hc' := hQ.join_card hp he
    refine ⟨_, hQ.join hp he, by omega, ?_, ?_, fun X => (noise_join hn hQ hp he X).trans (hcost X)⟩
    · intro e hh
      rcases Finset.mem_insert.mp hh with rfl|hh
      · have := hprev _ hp hpl
        simp only at this ⊢
        nlinarith
      have hneq := (Finset.mem_erase.mp hh).1
      have he' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh)
      have he1 := hQ.proper _ he'
      apply hprev _ he'
      rcases (hQ.sep _ he' _ he).resolve_left hneq with h|h <;>
        simp only at h <;> linarith [he1.2.1,he1.2.2]
    · intro e hh
      rcases Finset.mem_insert.mp hh with rfl|hh
      · obtain ⟨d,hd,hl',hr,h1⟩ := hcore _ hp
        exact ⟨d,hd,hl',hr.le.trans hlx.le,h1,by rw [hr]; exact hs.le⟩
      exact cor _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))
  · obtain ⟨⟨t,r⟩,hr,htx⟩ := PartitionOn.next hQ he hx
    change t = x at htx
    subst t
    have hxr : x < r := (hQ.proper _ hr).2.1
    have hq : P (joinBin Q l x r) := by
      refine ⟨hQ.join he hr, ?_, ?_, fun X => (noise_join hn hQ he hr X).trans (hcost X)⟩
      · intro e hh
        rcases Finset.mem_insert.mp hh with rfl|hh
        · exact ⟨_,htail _ he hs _ hr le_rfl,hlx.le,rfl,hs.le⟩
        exact hcore _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh))
      · intro e hh hs' d hd hle
        have hle' : x ≤ e.2 := by
          rcases Finset.mem_insert.mp hh with rfl|hh
          · exact hxr.le
          have he' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh)
          have hmin' : l ≤ e.1 := hmin e (Finset.mem_filter.mpr ⟨he',hs'⟩)
          rcases hQ.sep _ he _ he' with h|h|h
          · rw [← h]
          · exact h.trans (hQ.proper _ he').2.1.le
          · exact False.elim ((hQ.proper _ he').2.1.not_ge (h.trans hmin'))
        rcases Finset.mem_insert.mp hd with rfl|hd
        · exact False.elim (hlx.not_ge (hle'.trans hle))
        exact htail _ he hs _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)) (hle'.trans hle)
    have h1 := Nat.find_min' hex ⟨_,hq,rfl⟩
    have h2 := hQ.join_card he hr
    omega


private def approx (f : ℝ → ℝ) (e : ℝ × ℝ) := bias f e.1 e.2

private theorem core_sum (hD : Dens f g) (hm : 0 < m) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hB : FreePartition B) (hQ : FreePartition Q) (hcore : ∀ e ∈ Q, Core B m τ e) :
    m^2 * (∑ e ∈ Q, approx f e) ≤ (1+16*τ)*(m^2 * ∑ e ∈ B, approx f e) +
      16*τ*(∫ x in (0:ℝ)..1, g x ^ 2) := by
  unfold Core at hcore
  choose! d hd hl hr he he' using hcore
  have hinj : InjOn d ↑Q := by
    intro e he a ha h
    have hp := (hB.proper _ (hd e he)).2.1
    have ha1 := hl a ha
    have ha2 := hr a ha
    rw [← h] at ha1 ha2
    rcases hQ.sep _ he _ ha with h|h|h
    · exact h
    · exact False.elim (hp.not_ge ((hr e he).trans (h.trans ha1)))
    · exact False.elim (hp.not_ge (ha2.trans (h.trans (hl e he))))
  have hsub : Q.image d ⊆ B := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact hd e he
  have hs : ∑ e ∈ Q, approx f (d e) ≤ ∑ e ∈ B, approx f e := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e he _ => bias_nonneg (hB.proper _ he).2.1.le)
  have hp : AlmostSure.PartOn 0 1 Q := ⟨hQ.proper,hQ.sep,hQ.covers⟩
  have hh : ∑ e ∈ Q, m^2*approx f e ≤ ∑ e ∈ Q,
      ((1+16*τ)*(m^2*approx f (d e)) + 16*τ*(∫ x in e.1..e.2, g x ^ 2)) :=
    Finset.sum_le_sum fun e h =>
      extend_bias hD hm ht ht' (hl e h) (hB.proper _ (hd e h)).2.1 (hr e h) (he e h) (he' e h)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hp.sum_integral zero_le_one (hD.sq 0 1)] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) (by positivity)) _)

private theorem loss_decomp (hf : H1Density f) (hB : FreePartition B) (X : Fin n → ℝ) :
    lossOf f X B = (∑ e ∈ B, approx (ext f) e) + ∑ e ∈ B, noise (ext f) X e := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hw,hr⟩ := hB.proper _ he
  unfold approx noise
  rw [← binLossOf_bias hf.dens.cont X hw]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hw.le]
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

/-- Removing short bins costs at most a linear perturbation of scaled
loss. The coarsening is fixed before the observations are supplied. -/
public theorem coarsen (hf : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ τ : ℝ, 0 < τ → τ ≤ 1/4 →
      ∀ B : Bins, FreePartition B → ∃ Q : Bins, FreePartition Q ∧ Q.card ≤ B.card ∧
        (∀ e ∈ Q, τ ≤ widthScale n*(e.2-e.1)) ∧ ∀ X : Fin n → ℝ,
        widthScale n^2*lossOf f X Q ≤ (1+C*τ)*(widthScale n^2*lossOf f X B) + C*τ := by
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let E := ∫ x in (0:ℝ)..1, g x ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨16*(1+E),by positivity,fun n hn τ ht ht' B hB => ?_⟩
  let m := widthScale n
  have hm1 : 1 ≤ m := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hm : 0 < m := by linarith
  obtain ⟨Q,hQ,hcard,hw,hcore,hnoise⟩ := scan (ext f) hn hm ht (by linarith) hB
  refine ⟨Q,hQ,hcard,hw,fun X => ?_⟩
  have hb := core_sum hf.dens hm ht (by linarith) hB hQ hcore
  have ha : 0 ≤ ∑ e ∈ B, approx (ext f) e :=
    Finset.sum_nonneg fun e he => bias_nonneg (hB.proper _ he).2.1.le
  have hN : 0 ≤ ∑ e ∈ B, noise (ext f) X e :=
    Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (hB.proper _ he).2.1.le)
  rw [loss_decomp hf hQ, loss_decomp hf hB, mul_add]
  refine (add_le_add hb (mul_le_mul_of_nonneg_left (hnoise X) (sq_nonneg m))).trans ?_
  have h1 : 1 + 16*τ ≤ 1 + 16*(1+E)*τ := by nlinarith
  have h2 : 1 ≤ 1 + 16*(1+E)*τ := by nlinarith
  have h3 : 16*τ*E ≤ 16*(1+E)*τ := by linarith
  rw [mul_add (m^2) (∑ e ∈ B, approx (ext f) e), mul_add (1 + 16*(1+E)*τ), add_right_comm]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
    (le_mul_of_one_le_left (by positivity) h2)) h3

end OracleCount.HaarRisk

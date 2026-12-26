module
public import Penalised.FastScanWinShift
public import Penalised.FastScanMove
import Mathlib.Tactic

/-! The inner shift for the lower selection bound. An initially
competitive pair of anchors suffices. Other anchors and the exterior
choices may change arbitrarily after translation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanLowerShift
open Real Set Function ScanWinShift ScanReveal ScanEnvelope ScanMove
open OracleCount.Penalised.Local hiding value

variable {Ξ ι : Type*} {T o d δ L H r A ε R η V t : ℝ}

def candidate (D : Table) (W : Path) (o T d δ r H ε R η : ℝ) : Prop :=
  o+T ≤ D.τ ∧ R+η+ε < δ * (D.g*(2*r)-4*H/r) ∧
  ∃ t ∈ Icc (o+2*d) (o+T-2*d), trend D W t r H ∧
    ∃ a ∈ D.anchors, ∃ k : ℝ, 0 < k ∧ R+η < k*δ ∧
    (∀ y ∈ rivals D W ∅, y ≤ value D W t a + R) ∧
    ∀ U ∈ ({W,inner o T d δ W} : Set Path), ∀ s ∈ Icc o (o+T),
      |value D U s a - value D U t a + k*(U s-U t)| ≤ η

def decisive (D : Ξ → Table) (o T L B V ε : ℝ) : Set (Ξ × View) :=
  {q | let z := point o q.2
       o+T ≤ (D q.1).τ ∧ z ∈ Ioo o (o+T) ∧ inside T L B V q.2.2 ∧
       winsAt (D q.1) (replay o T q.2) (Ioo o (o+T)) z ε}

theorem decisive_iff (ht : 0 < T) (ho : 0 ≤ o) {D : Ξ → Table}
    {i : Ξ} {W : Path} {B : ℝ} (hτ : o+T ≤ (D i).τ) :
    (i,seen ht o W) ∈ decisive D o T L B V ε ↔
      loc ht o W ∈ Ioo o (o+T) ∧ inside T L B V (seen ht o W).2 ∧
      winsAt (D i) W (Ioo o (o+T)) (loc ht o W) ε := by
  let U := replay o T (seen ht o W)
  have h₁ : U (D i).τ = W (D i).τ := replay_eq ho ht W
    ((add_nonneg ho ht.le).trans hτ) (.inr (.inr hτ))
  have h₂ : U (loc ht o W) = W (loc ht o W) := replay_eq ho ht W
    (ho.trans (minimum ht o W).1.1) (.inl rfl)
  have hriv : rivals (D i) U (Ioo o (o+T)) = rivals (D i) W (Ioo o (o+T)) := by
    refine rivals_eq h₁ fun s hs hn => replay_eq ho ht W hs.1 (.inr ?_)
    exact or_iff_not_imp_left.mpr fun h => le_of_not_gt (fun h' => hn ⟨not_le.mp h,h'⟩)
  change (o+T ≤ (D i).τ ∧ loc ht o W ∈ Ioo o (o+T) ∧ inside T L B V (seen ht o W).2 ∧
    winsAt (D i) U (Ioo o (o+T)) (loc ht o W) ε) ↔ _
  simp only [hτ,true_and,winsAt,hriv,value,error,h₁,h₂]


theorem to_decisive (hT : 0 < T) (ho : 0 ≤ o) (hd : 0 < d) (hr : 0 < r)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) {D : Ξ → Table} {i : Ξ} {W : Path}
    (h : candidate (D i) W o T d δ r H ε R η)
    (h₁ : W o - W (loc hT o W) ≤ A) (h₂ : W (o+T) - W (loc hT o W) ≤ A) :
    (i,seen hT o (inner o T d δ W)) ∈ decisive D o T L (L*d) (√L*(A+δ)) ε := by
  obtain ⟨hτ,hgain,t,ht,htrend,a,ha,k,hk,hkδ,hnear,hcomp⟩ := h
  have ht' : t ∈ Icc o (o+T) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hz := (minimum hT o W).1
  have hv := hnear _ (.inr ⟨_,⟨ho.trans hz.1,hz.2.trans hτ⟩,notMem_empty _,a,ha,rfl⟩)
  have hclose := close_of_gain (W := W) hT o t hk hkδ
    (P := fun s => value (D i) W s a) (hcomp W (by simp)) hv
  let U := inner o T d δ W
  have hi : loc hT o U ∈ Ioo (o+d) (o+T-d) := inner_time hT hd ht hclose
  refine (decisive_iff hT ho hτ).mpr ⟨⟨by linarith [hi.1],by linarith [hi.2]⟩,
    inner_marks hT hd ht hclose h₁ h₂ hL,?_⟩
  have hgain' : δ * ((D i).g*(2*r)-4*H/r) ≤ value (D i) U t a - value (D i) W t a :=
    gain_at hd (show t ∈ Icc (o+d+d) (o+T-2*d) from ⟨by linarith [ht.1],ht.2⟩)
      (by linarith) hr hδ htrend ha
  have hm := value_at_min (W := U) hT o ht' hk.le
    (P := fun s => value (D i) U s a) (hcomp U (by simp [U]))
  have he : rivals (D i) U (Ioo o (o+T)) = rivals (D i) W (Ioo o (o+T)) := by
    refine rivals_eq (stays hd ht _ W (fun hx => by linarith [hx.2])) fun s _ hs =>
      stays hd ht _ W (fun hx => hs ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  refine ⟨a,ha,δ * ((D i).g*(2*r)-4*H/r)-(R+η+ε),sub_pos.mpr hgain,?_⟩
  rw [he]
  intro y hy
  have hsub : rivals (D i) W (Ioo o (o+T)) ⊆ rivals (D i) W ∅ := by
    rintro y (hskip|⟨s,hs,_,h'⟩)
    · exact .inl hskip
    exact .inr ⟨s,hs,notMem_empty _,h'⟩
  linarith [hnear _ (hsub hy)]


theorem strict_subset (hT : 0 < T) (ho : 0 ≤ o) (D : Ξ → Table) (L B V ε : ℝ) :
    ScanExternal.base hT o (decisive D o T L B V ε) ⊆ strict D (Ioo o (o+T)) ε := by
  rintro ⟨i,W⟩ h
  have hτ : o+T ≤ (D i).τ := h.1
  obtain ⟨hz,_,hw⟩ := (decisive_iff hT ho hτ).mp h
  exact ⟨loc hT o W,hz,⟨ho.trans hz.1.le,hz.2.le.trans hτ⟩,hw⟩

theorem disjoint (hT : 0 < T) {o : ι → ℝ} (ho : ∀ i, 0 ≤ o i) (D : Ξ → Table)
    (L B V : ℝ) (he : 0 ≤ ε) (hd : Pairwise (Disjoint on fun i => Ioo (o i) (o i+T))) :
    Pairwise (Disjoint on fun i =>
      ScanExternal.base hT (o i) (decisive D (o i) T L B V ε)) := by
  intro i j hij
  exact (strict_disjoint D he (hd hij)).mono
    (strict_subset hT (ho i) ..) (strict_subset hT (ho j) ..)

theorem moves (hT : 0 < T) (ho : 0 ≤ o) (hd : 0 < d) (hwidth : 4*d ≤ T)
    (hr : 0 < r) (hL : 0 ≤ L) (hδ : 0 ≤ δ) {D : Ξ → Table} {E : Set (Ξ × Path)}
    (h : ∀ q ∈ E, candidate (D q.1) q.2 o T d δ r H ε R η)
    (h₁ : ∀ q ∈ E, q.2 o - q.2 (loc hT o q.2) ≤ A)
    (h₂ : ∀ q ∈ E, q.2 (o+T) - q.2 (loc hT o q.2) ≤ A)
    (h₃ : ∀ q ∈ E, |q.2 (o+d+d)-q.2 (o+d)| ≤ V ∧
      |q.2 (o+T-2*d+d)-q.2 (o+T-2*d)| ≤ V) :
    ScanTile.Moves d (-δ) V E (ScanExternal.base hT o
      (decisive D o T L (L*d) (√L*(A+δ)) ε)) :=
  ⟨o+d,o+T-2*d,by linarith,by linarith,
    fun q hq => to_decisive hT ho hd hr hL hδ (h q hq) (h₁ q hq) (h₂ q hq),h₃⟩

end OracleCount.Penalised.Extreme.Fast.ScanLowerShift

module

public import PilotLower.Windows
public import GridH1.FitError

/-! # The fits to a pilot on one good sample

Fix a good sample and a pilot whose slope error ψ is small in mean square. At least half of the good
windows are not lost to ψ. In each of them the fit has two knots around the block, small loss in
between, and many observations with small drift. `Marks` collects what the lower bound needs: a set
of marked cells, and a set I of cells around them that carries a loss of order n^(1/3) only. The loss
of the fit against f outside of I is not controlled, and it may be much larger. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridH1 PilotFine
variable {f g ψ t : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {P : Bins}
  {a lo hi A B A₀ L d ρ γ V κ₀ η β δ c₀ T N R₀ κ Λ c : ℝ} {O : Set ℝ}

/-- Two knots of the fit around a block, and the observations with small drift in the block. -/
theorem Err.window (S : Setup f g a lo hi A B A₀ L d ρ γ V κ₀ η β δ c₀ O)
    {U : Set ℝ} (hU : Calm g a A B U) (hD : Dens f g) (he : Err f ψ t) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hX : Reg f X) (hG : 0 < G) (hT1 : 1 ≤ T^2*d) (hj : 1/T ≤ γ/8)
    (hGT : hi*(T/G) ≤ 1) (hGρ : T/G ≤ ρ/4) {R p : ℝ} {Oψ : Set ℝ}
    (hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R)
    (hp : GoodAt f g a lo hi A B A₀ L d γ η β δ U T R G X p)
    (hOψ : ∀ y ∉ Oψ, ∀ l r, A ≤ l → l ≤ y → y ≤ r → r ≤ B → ∫ x in l..r, ψ x ≤ |a|/32*(r-l))
    (hk : KeepErr f ψ A B hi Oψ T (2*L) d κ p)
    (hκ : 6*(((8*L+2)/lo)^2*κ)/lo*(4*L+1) ≤ (η/2*√d/2)^2/4)
    (hP : GridFit t X G P) (hloss : lossOf f X P < c₀) :
    (∃ b₁ b₂ : ℕ, Window f X G P T A B p L d (lo*(η/2)^2) b₁ b₂) ∧
    ∀ J : ℕ, (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2 →
      J*(β*T*√d) ≤ ((Finset.univ.filter fun i : Fin n => T*prim f (X i) ∈ Ioc p (p+d) ∧
        (T*prim f (X i) - p)/d ∉ badTimes f T A B U p d (T*lo/(d*G)) ∧
        |drift X P (X i)| ≤ J+1).card:ℝ) := by
  have sp := S.spot
  have hlo := sp.pos
  have hAB := sp.lt
  have hd := S.par.hd
  have hd1 := S.par.hd1
  have hL1 := S.par.wide.one
  have hA₀ := S.hA₀
  have hγ := S.par.hγ
  have hin := S.inside n X P hP.1.free hloss
  have hm : 1 ≤ (n:ℝ)*(d/T) := by rw [hn, show T^3*(d/T) = T^2*d by field_simp]; exact hT1
  have hAu := mul_le_mul_of_nonneg_left (hD.mono (show A ≤ A+(B-A)/4 by linarith)) hT.le
  have hBu := mul_le_mul_of_nonneg_left (hD.mono (show B-(B-A)/4 ≤ B by linarith)) hT.le
  obtain ⟨h1, h2, hkeep, hl, hc⟩ := hp
  have hs' (l r : ℝ) (hAl : A ≤ l) (hlr : l < r) (hrB : r ≤ B)
      (ho : (T*prim f l ≤ p-4*L ∧ p-2*L ≤ T*prim f r) ∨
        (T*prim f l ≤ p+2*d+2*L ∧ p+2*d+4*L ≤ T*prim f r)) :
      NearSlope g a l r ∧ ∫ y in l..r, ψ y ≤ |a|/32*(r-l) := by
    rcases ho with ⟨o1, o2⟩ | ⟨o1, o2⟩
    · exact ⟨hkeep.near hD sp hU hT hL1 hd hd1 S.hδ1 hAl hlr hrB o1
          (by linarith : p-4*L+2*L ≤ _) le_rfl (by linarith),
        hk.near hOψ hD sp hT hL1 hAl hlr hrB o1 (by linarith : p-4*L+2*L ≤ _)
          (by linarith) (by linarith)⟩
    · exact ⟨hkeep.near hD sp hU hT hL1 hd hd1 S.hδ1 hAl hlr hrB o1
          (by linarith : p+2*d+2*L+2*L ≤ _) (by linarith) (by linarith),
        hk.near hOψ hD sp hT hL1 hAl hlr hrB o1 (by linarith : p+2*d+2*L+2*L ≤ _)
          (by linarith) (by linarith)⟩
  have hV' (l r : ℝ) (hAl : A ≤ l) (hlr : l ≤ r) (hrB : r ≤ B) (o1 : p-4*L ≤ T*prim f l)
      (o2 : T*prim f r ≤ p+2*d+4*L) : T*(∫ x in l..r, g x ^ 2) ≤ V/2 := by
    rw [S.hV, mul_div_cancel_left₀ _ (two_ne_zero)]
    exact hkeep.energy hD sp hT hd1 hAl hlr hrB o1 o2
  obtain ⟨⟨hu, ha⟩, hwin⟩ := he.block (κ₂ := 6*(((8*L+2)/lo)^2*κ)) hP hD sp S.par S.wide S.two
    S.hκ₀ (by rw [S.hV]; positivity) hG hT hn hX hj hGT hGρ (u := A+(B-A)/4) (v := B-(B-A)/4)
    (by linarith) (by linarith) (by linarith) hin h1 h2 hs' hV' hκ
    (fun l r hAl hlr hrB o1 o2 => by
      have := hk.energy he.sq hD sp hT hAl hlr hrB (by linarith) (by linarith)
      gcongr)
    (hX.buff hT hn hd hd1 (by linarith) S.hA₀ (by linarith [S.par.hγ1]) hl hc hg)
  exact ⟨hwin, fun J hJ =>
    shift_cross hD sp hT hn hd hm hX (by linarith) (by linarith) S.hβ hc hu ha J hJ⟩

/-- Marked cells of a fit P: many observations with small drift lie in them, every long bin around a
marked cell has slope close to a, with small error of the pilot, and the cells of these bins carry
little loss. -/
structure Marks (f g ψ : ℝ → ℝ) (a A B : ℝ) (O : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (G : ℕ) (P : Bins)
    (T c D Λ κ : ℝ) (m : ℕ → Prop) (I : Finset ℕ) : Prop where
  sub : I ⊆ Finset.range G
  mem : ∀ e, m e → e ∈ I
  spot : ∀ e, m e → SpotAt A B O G e
  loss : (n:ℝ)*∑ e ∈ I, GridH1.cellErr f X P G e ≤ Λ*T
  many : ∀ b : ℝ, D ≤ b → b ≤ T → c*b*T^2 ≤
    ((Finset.univ.filter fun i : Fin n => m ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b).card:ℝ)
  bins : ∀ l r e Q : ℕ, ((l:ℝ)/G, (r:ℝ)/G) ∈ P → m e → 2 ≤ Q → l+Q ≤ e → e+Q ≤ r →
    Finset.Ico l r ⊆ I ∧ NearSlope g a ((l:ℝ)/G) ((r:ℝ)/G) ∧
    (∃ z ∈ Icc ((l:ℝ)/G) ((r:ℝ)/G), z ∉ O) ∧ A ≤ (l:ℝ)/G ∧ (r:ℝ)/G ≤ B ∧
    ∀ u w : ℝ, u ≤ w → u ≤ (r:ℝ)/G → (l:ℝ)/G ≤ w → w-u ≤ 1/T → A ≤ u ∧ w ≤ B ∧
      T*(∫ x in u..w, ψ x ^ 2) ≤ κ

theorem sum_biUnion_le {ι : Type*} (s : Finset ι) (t : ι → Finset ℕ) (F : ℕ → ℝ)
    (hF : ∀ e, 0 ≤ F e) : ∑ e ∈ s.biUnion t, F e ≤ ∑ p ∈ s, ∑ e ∈ t p, F e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hp]
    have h := Finset.sum_union_inter (s₁ := t p) (s₂ := s.biUnion t) (f := F)
    have h2 : 0 ≤ ∑ e ∈ t p ∩ s.biUnion t, F e := Finset.sum_nonneg fun e _ => hF e
    linarith

/-- The loss of the fit against f is small on the whole. -/
theorem Err.loss_small (he : Err f ψ t) (hD : Dens f g) (hG : 0 < G) (hP : GridFit t X G P)
    {C : Bins} (hC : PartitionOn (OnGrid G) C) (h1 : lossOf f X C < c₀/8)
    (h2 : 24*∫ x in (0:ℝ)..1, ψ x ^ 2 ≤ c₀) : lossOf f X P < c₀ := by
  have hk (B : Bins) (hB : PartitionOn (OnGrid G) B) :
      OracleCount.IsKnot B 0 ∧ OracleCount.IsKnot B 1 ∧ insideBins B 0 1 = B :=
    ⟨fun e he ht => (ht.not_ge (hB.proper _ he).1).elim, fun e he _ => (hB.proper _ he).2.2,
      Finset.filter_true_of_mem fun e he => ⟨(hB.proper e he).1, (hB.proper e he).2.2⟩⟩
  obtain ⟨k0, k1, k2⟩ := hk P hP.1
  obtain ⟨c0, c1, c2⟩ := hk C hC
  have h3 := hC.inside_patch le_rfl le_rfl c0 c1
  rw [c2] at h3
  have h4 := he.loss_between hD.cont hG hP le_rfl one_pos le_rfl k0 k1 h3
  rw [k2] at h4
  have h5 : (1-0:ℝ)^2 = 1 := by norm_num
  rw [h5, one_mul] at h4
  have h6 : 0 ≤ ∫ x in (0:ℝ)..1, ψ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  linarith

theorem marks_exist (S : Setup f g a lo hi A B A₀ L d ρ γ V κ₀ η β δ c₀ O)
    {O' : Set ℝ} (hD : Dens f g) (ha : a ≠ 0) (he : Err f ψ t) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hG : 0 < G) (hT1 : 1 ≤ T^2*d) (hj : 1/T ≤ γ/8) (hGT : hi*(T/G) ≤ 1) (hGρ : T/G ≤ ρ/4)
    (hTAB : 1/T ≤ (B-A)/4)
    (hS : GoodSample f g a lo hi A B A₀ L d γ η β δ c₀ (O ∪ O') T (c*T) G X) (hκ0 : 0 < κ)
    (hκ : 6*(((8*L+2)/lo)^2*κ)/lo*(4*L+1) ≤ (η/2*√d/2)^2/4)
    (hψ : ∫ x in (0:ℝ)..1, ψ x ^ 2 ≤ R₀) (hR : 24*R₀ ≤ c₀)
    (hR' : (16*L+3*d)/d*(hi*(128/|a| * √R₀) + 1/κ*R₀) ≤ c/2) (hP : GridFit t X G P)
    {κ' : ℝ} (h0 : 0 < κ') (h1' : κ' ≤ 1/2) (h2' : κ' ≤ η*√d/2) :
    ∃ m I, Marks f g ψ a A B (O ∪ O') X G P T (c/2*(κ'/2)*β*√d) (2/κ') (lo*(η/2)^2*(1/d)) κ m I := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have sp := S.spot
  have hlo := sp.pos
  have hAB := sp.lt
  have hd := S.par.hd
  have hd1 := S.par.hd1
  have hL1 := S.par.wide.one
  have hη : 0 < η := by linarith [S.par.hη]
  have hhi := sp.hi_pos
  have hsd : 0 < √d := sqrt_pos.mpr hd
  have hU : Calm g a A B (O ∪ O') := fun y hy => S.calm y fun h => hy (.inl h)
  have ha' := abs_pos.mpr ha
  obtain ⟨hX, ⟨C, hC, hCl⟩, R, s, hg, hcard, hs, hdis⟩ := hS
  have hloss := he.loss_small hD hG hP hC hCl (by linarith)
  have hin := S.inside n X P hP.1.free hloss
  have hψ0 : 0 ≤ ∫ x in (0:ℝ)..1, ψ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hsq : ∫ x in A..B, ψ x ^ 2 ≤ R₀ := (he.mono_sq sp.left hAB.le sp.right).trans hψ
  have hint : ∫ x in A..B, ψ x ≤ √R₀ := by
    refine le_sqrt_of_sq_le ((integral_cauchy hAB (he.sq.int _ _) (he.sq.sq _ _)).trans ?_)
    have h3 : 0 ≤ ∫ x in A..B, ψ x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hAB.le fun _ => sq_nonneg _
    calc _ ≤ 1*∫ x in A..B, ψ x ^ 2 := by gcongr; linarith [sp.left, sp.right]
      _ ≤ _ := by linarith
  obtain ⟨Oψ, hOm, hOψ, hOv⟩ := exists_flat he.sq he.nonneg (θ := |a|/32) (by positivity) hAB.le
  have hOv' : volume.real (Oψ ∩ Icc A B) ≤ 128/|a| * √R₀ := by
    have hI : 0 ≤ ∫ x in A..B, ψ x :=
      intervalIntegral.integral_nonneg_of_forall hAB.le he.nonneg
    have h3 : volume.real (Oψ ∩ Icc A B) ≤ 4/(|a|/32) * ∫ x in A..B, ψ x :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans hOv)
    refine h3.trans ?_
    have e : 4/(|a|/32) = 128/|a| := by field_simp; norm_num
    rw [e]; gcongr
  -- the windows that remain
  let K (p : ℝ) := KeepErr f ψ A B hi Oψ T (2*L) d κ p
  let s' := s.filter K
  have hs's : s' ⊆ s := Finset.filter_subset _ _
  have hcard' : c/2*T ≤ (s'.card:ℝ) := by
    have h3 := few_lost (L := 2*L) (κ := κ) (hi := hi) hD.cont he.sq hAB.le hT hhi hd
      (by linarith) hκ0 hOm s hdis
    have h4 : ((s.filter fun p => ¬ K p).card:ℝ) ≤ T*(c/2) := by
      refine h3.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hR') hT.le)
      rw [show 8*(2*L)+3*d = 16*L+3*d by ring]
      gcongr
    have hsplit : ((s.filter K).card:ℝ) + (s.filter fun p => ¬ K p).card = s.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) K
    change _ ≤ ((s.filter K).card:ℝ)
    linarith
  have hmo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hlt {x y : ℝ} (hxy : T*prim f x < T*prim f y) : x < y :=
    lt_of_not_ge fun hle => hxy.not_ge (hmo hle)
  have key (p : ℝ) (hp : p ∈ s') := Err.window S hU hD he hT hn hX hG hT1 hj hGT hGρ hg
    (hs p (hs's hp)) hOψ (Finset.mem_filter.mp hp).2 hκ hP hloss
  have hb (p : ℝ) : ∃ b₁ b₂ : ℕ, p ∈ s' → Window f X G P T A B p L d (lo*(η/2)^2) b₁ b₂ := by
    by_cases hp : p ∈ s'
    · obtain ⟨b₁, b₂, hw⟩ := (key p hp).1
      exact ⟨b₁, b₂, fun _ => hw⟩
    · exact ⟨0, 0, fun h => (hp h).elim⟩
  choose b₁ b₂ hw using hb
  let I := s'.biUnion fun p => Finset.Ico (b₁ p) (b₂ p)
  let m (e : ℕ) : Prop := SpotAt A B (O ∪ O') G e ∧ e ∈ I
  have hbb (p) (hp : p ∈ s') : (b₁ p:ℝ)/G < (b₂ p:ℝ)/G :=
    hlt (by linarith [(hw p hp).time.2, (hw p hp).time'.1])
  have hrange (p) (hp : p ∈ s) : 0 ≤ p ∧ p+d ≤ T := by
    have h3 := (hs p hp).left
    have h4 := (hs p hp).right
    have h5 := hmo (show 0 ≤ A+(B-A)/4 by linarith [sp.left])
    have h6 := hmo (show B-(B-A)/4 ≤ 1 by linarith [sp.right])
    rw [prim_zero, mul_zero] at h5
    rw [hD.prim_one, mul_one] at h6
    constructor <;> linarith
  have hsT : (s'.card:ℝ) ≤ 1/d*T := by
    have h1 : volume.real (⋃ p ∈ s', Ioc p (p+d)) = s'.card*d := by
      rw [measureReal_biUnion_finset (hdis.subset (by exact_mod_cast hs's))
        (fun _ _ => measurableSet_Ioc) fun _ _ => by simp,
        Finset.sum_congr rfl fun p _ => (by
          rw [Real.volume_real_Ioc_of_le (by linarith)]; ring : volume.real (Ioc p (p+d)) = d)]
      simp
    have h2 : volume.real (⋃ p ∈ s', Ioc p (p+d)) ≤ volume.real (Ioc 0 T) :=
      measureReal_mono (iUnion₂_subset fun p hp =>
        Ioc_subset_Ioc (hrange p (hs's hp)).1 (hrange p (hs's hp)).2) (by simp)
    rw [h1, Real.volume_real_Ioc_of_le hT.le, sub_zero] at h2
    rw [one_div_mul_eq_div, le_div_iff₀ hd]
    exact h2
  refine ⟨m, I, ⟨?_, fun e he => he.2, fun e he => he.1, ?_, fun b hbD hbT => ?_, ?_⟩⟩
  · intro e he
    obtain ⟨p, hp, h3⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp h3).2.trans_le (hw p hp).le)
  · -- the loss
    have h3 (p) (hp : p ∈ s') :
        (n:ℝ)*∑ e ∈ Finset.Ico (b₁ p) (b₂ p), GridH1.cellErr f X P G e ≤ lo*(η/2)^2 := by
      obtain ⟨w1, w2, w3, w4, w5, -, -, w6⟩ := hw p hp
      have hlt' : b₁ p < b₂ p := by exact_mod_cast (div_lt_div_iff_of_pos_right hG').mp (hbb p hp)
      refine le_trans (le_of_eq ?_) w6
      rw [hP.1.inside_lossOf hD.cont X (sp.left.trans w2.1.le) (hbb p hp)
        (w3.2.le.trans sp.right) w4 w5, Finset.sum_Ico_eq_sum_range,
        cellErr_sum hP.1 hD.cont hG _ _ (by omega), Nat.add_sub_cancel' hlt'.le]
    calc _ ≤ (n:ℝ)*∑ p ∈ s', ∑ e ∈ Finset.Ico (b₁ p) (b₂ p), GridH1.cellErr f X P G e := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          exact sum_biUnion_le _ _ _ fun e => cellErr_nonneg f X P G e
      _ = ∑ p ∈ s', (n:ℝ)*∑ e ∈ Finset.Ico (b₁ p) (b₂ p), GridH1.cellErr f X P G e := Finset.mul_sum ..
      _ ≤ ∑ _ ∈ s', lo*(η/2)^2 := Finset.sum_le_sum h3
      _ = s'.card*(lo*(η/2)^2) := by simp
      _ ≤ (1/d*T)*(lo*(η/2)^2) := by gcongr
      _ = _ := by ring
  · -- the observations
    rw [div_le_iff₀ h0] at hbD
    have hb0 : 0 < b := pos_of_mul_pos_left (by linarith) h0.le
    let J := ⌊κ'*b⌋₊
    have hJ1 : (J:ℝ) ≤ κ'*b := Nat.floor_le (by positivity)
    have hJ2 : κ'*b/2 ≤ J := by
      have := Nat.lt_floor_add_one (κ'*b); change κ'*b < (J:ℝ)+1 at this; linarith
    have hJ3 : (J:ℝ)+1 ≤ b := by nlinarith
    have hJε : (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2 := by
      rw [block_sqrt hT hn, mul_one_div, div_le_iff₀ (by positivity)]
      calc (J:ℝ) ≤ κ'*b := hJ1
        _ ≤ (η*√d/2)*T := mul_le_mul h2' hbT hb0.le (h0.le.trans h2')
        _ = _ := by ring
    let U (p : ℝ) := Finset.univ.filter fun i : Fin n => T*prim f (X i) ∈ Ioc p (p+d) ∧
      (T*prim f (X i) - p)/d ∉ badTimes f T A B (O ∪ O') p d (T*lo/(d*G)) ∧ |drift X P (X i)| ≤ J+1
    have hUdis : (s' : Set ℝ).PairwiseDisjoint U := by
      intro q hq q' hq' hne
      refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      exact Set.disjoint_left.mp (hdis (hs's hq) (hs's hq') hne) (Finset.mem_filter.mp h1).2.1
        (Finset.mem_filter.mp h2).2.1
    have hsub : s'.biUnion U ⊆ Finset.univ.filter fun i : Fin n =>
        m ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b := by
      intro i hi'
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.mp hi'
      obtain ⟨-, hwt, hbad, hdr⟩ := Finset.mem_filter.mp hq
      have hl := (hs p (hs's hp)).left
      have hr := (hs p (hs's hp)).right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, hdr.trans hJ3⟩
      · have hx : X i ∈ Icc (A+(B-A)/4) (B-(B-A)/4) :=
          ⟨(hlt (by linarith [hwt.1])).le, (hlt (by linarith [hwt.2])).le⟩
        have hxAB : X i ∈ Icc A B := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        obtain ⟨z, hz, hO, hzx⟩ := badTimes_near hD sp hT hd (by positivity) hxAB hbad
        have e1 : d*(T*lo/(d*G))/(T*lo) = 1/G := by field_simp
        rw [e1] at hzx
        obtain ⟨r1, r2, -, -⟩ := round_pair hG (hX.mem i).1.le
        have h3 : |X i - ((⌊X i*G⌋₊:ℕ):ℝ)/G| ≤ 1/G := by
          rw [abs_of_nonneg (by linarith)]; linarith
        refine ⟨X i, hx, z, hz, hO, h3, ?_⟩
        have h4 := abs_sub_le z (X i) (((⌊X i*G⌋₊:ℕ):ℝ)/G)
        rw [abs_sub_comm z (X i)] at h4
        have h5 : 2/(G:ℝ) = 1/G+1/G := by ring
        linarith
      · have hx1 : (b₁ p:ℝ)/G < X i := hlt (by linarith [(hw p hp).time.2, hwt.1])
        have hx2 : X i < (b₂ p:ℝ)/G := hlt (by linarith [(hw p hp).time'.1, hwt.2])
        refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_Ico.mpr ⟨Nat.le_floor ?_, ?_⟩⟩
        · exact ((div_lt_iff₀ hG').mp hx1).le
        · exact (Nat.floor_lt (mul_nonneg (hX.mem i).1.le hG'.le)).mpr ((lt_div_iff₀ hG').mp hx2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hUdis] at hc
    have hc' : ∑ q ∈ s', ((U q).card:ℝ) ≤ ((Finset.univ.filter fun i : Fin n =>
        m ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b).card:ℝ) := by exact_mod_cast hc
    refine le_trans ?_ (hc'.trans_eq (by congr))
    have hβ := S.hβ
    calc _ = (c/2*T)*((κ'*b/2)*(β*T*√d)) := by ring
      _ ≤ (s'.card:ℝ)*(J*(β*T*√d)) := by gcongr
      _ = ∑ _ ∈ s', J*(β*T*√d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun p hp => (key p hp).2 J hJε
  · -- the bins
    intro l r e Q hbin hme hQ hl hr
    obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp hme.2
    obtain ⟨he1, he2⟩ := Finset.mem_Ico.mp hep
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, -⟩ := hw p hp
    have hlr : (l:ℝ)/G < (r:ℝ)/G := (hP.1.proper _ hbin).2.1
    have hl1 : (b₁ p:ℝ)/G ≤ (l:ℝ)/G := by
      by_contra! hlt'
      have h3 := w4 _ hbin hlt'
      have h4 : r ≤ b₁ p := by exact_mod_cast (div_le_div_iff_of_pos_right hG').mp h3
      omega
    have hr1 : (r:ℝ)/G ≤ (b₂ p:ℝ)/G := by
      refine w5 _ hbin ?_
      exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : l < b₂ p)) hG'
    have hl2 : b₁ p ≤ l := by exact_mod_cast (div_le_div_iff_of_pos_right hG').mp hl1
    have hr2 : r ≤ b₂ p := by exact_mod_cast (div_le_div_iff_of_pos_right hG').mp hr1
    have hins := hme.1.inside hG hin hbin hQ hl hr
    refine ⟨fun x hx => ?_, hme.1.near hD hU hG hin hbin hQ hl hr, ?_, hins.1, hins.2, ?_⟩
    · obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp hx
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · obtain ⟨x, hx, z, hz, hO, h3, h4⟩ := hme.1
      have b1 : (l:ℝ)/G + 2/G ≤ (e:ℝ)/G := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
      have b2 : (e:ℝ)/G + 2/G ≤ (r:ℝ)/G := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) hG'.le
      obtain ⟨h5, h6⟩ := abs_le.mp h4
      exact ⟨z, ⟨by linarith, by linarith⟩, hO⟩
    · intro u w huw h3 h4 h5
      have h6 := (hs p (hs's hp)).left
      have h7 := (hs p (hs's hp)).right
      have hG1 : (1:ℝ)/T*(T*hi) = hi := by field_simp
      have a1 : A ≤ u := by
        have : A+(B-A)/4 < (b₁ p:ℝ)/G := hlt (by linarith [w6.1])
        linarith
      have a2 : w ≤ B := by
        have : (b₂ p:ℝ)/G < B-(B-A)/4 := hlt (by linarith [w7.2])
        linarith
      refine ⟨a1, a2, ?_⟩
      have hhiL := S.hiL
      have t1 : p-4*(2*L) ≤ T*prim f u := by
        rcases le_total ((b₁ p:ℝ)/G) u with h8 | h8
        · linarith [hmo h8, w6.1]
        · have h9 := (sp.time hD.cont hT.le a1 h8 w2.2.le).2
          have h10 : hi*(T*((b₁ p:ℝ)/G-u)) ≤ hi*(T*(1/T)) := by gcongr; linarith
          rw [mul_one_div_cancel hT.ne', mul_one] at h10
          linarith [w6.1]
      have t2 : T*prim f w ≤ p+2*d+4*(2*L) := by
        rcases le_total w ((b₂ p:ℝ)/G) with h8 | h8
        · linarith [hmo h8, w7.2]
        · have h9 := (sp.time hD.cont hT.le w3.1.le h8 a2).2
          have h10 : hi*(T*(w-(b₂ p:ℝ)/G)) ≤ hi*(T*(1/T)) := by gcongr; linarith
          rw [mul_one_div_cancel hT.ne', mul_one] at h10
          linarith [w7.2]
      exact ((Finset.mem_filter.mp hp).2 : K p).energy he.sq hD sp hT a1 huw a2 t1 t2

end OracleCount.PilotLower

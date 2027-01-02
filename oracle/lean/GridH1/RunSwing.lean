module

public import H1Counts.Inject
public import GridH1.RunInterior
public import GridMiddle.GridHit

/-! A local swing of the empirical residual forces a site into the
two outer strips of a flat run, for either sign of the target slope. -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle
variable {n G : ℕ} {X : Fin n → ℝ} {P : Bins} {A B L R w a b C x : ℝ}
  {f g : ℝ → ℝ} {O : Set ℝ}

/-- Both witnesses are near x. The residual can jump upward by many
counts, so the order of these two witnesses matters. -/
def RunSwing (X : Fin n → ℝ) (P : Bins) (G : ℕ) (a w x : ℝ) : Prop :=
  let d := n*(|a| *w^2/32)
  ∃ i j : ℕ, i ≤ j ∧ j ≤ G ∧ x-w ≤ (i:ℝ)/G ∧ (j:ℝ)/G ≤ x+w ∧
    2*d < drift X P ((i:ℝ)/G) ∧ drift X P ((j:ℝ)/G) ≤ -(2*d)

theorem RunSwing.contact (swing : RunSwing X P G a w x)
    (part : PartitionOn (OnGrid G) P) (hn : 0 < n) (hg : 0 < G)
    (ha : a ≠ 0) (hw : 0 < w) (height : ∀ y ∈ Ico (x-w) (x+w), histogram X P y ≤ C)
    (mesh : C*((n:ℝ)/G) ≤ n*(|a| *w^2/32)) :
    ∃ t, OnGrid G t ∧ x-w ≤ t ∧ t ≤ x+w ∧ RunContact X P a w t := by
  obtain ⟨i,j,hij,hj,hl,hr,h₁,h₂⟩ := swing
  let d := n*(|a| *w^2/32)
  have hd : 0 < d := by unfold d; positivity
  let shift := if 0 < a then 0 else 3*d
  have hs : 0 ≤ shift ∧ shift ≤ 3*d := by unfold shift; split <;> constructor <;> linarith
  obtain ⟨k,⟨hik,hkj⟩,hk,hk'⟩ := grid_hit_offset (d := d) (offset := shift) part hg hij hj
    (fun y hy => height y (Ico_subset_Ico hl hr hy)) mesh
    (by change 2*d < _ at h₁; linarith) (by change _ ≤ -(2*d) at h₂; linarith)
  refine ⟨(k:ℝ)/G,⟨k,hkj.trans hj,rfl⟩,hl.trans (by gcongr),le_trans (by gcongr) hr,?_⟩
  change d ≤ shift - _ at hk
  change shift - _ ≤ 2*d at hk'
  unfold RunContact
  rw [show n*(|a| *w^2/16) = 2*d by unfold d; ring]
  change _ ∧ d ≤ _ ∧ _
  unfold shift at hk hk'
  split_ifs at hk hk' with h
  · rw [abs_of_neg (show drift X P ((k:ℝ)/G) < 0 by linarith)]
    exact ⟨mul_pos h (by linarith),by linarith,by linarith⟩
  · rw [abs_of_pos (show 0 < drift X P ((k:ℝ)/G) by linarith)]
    exact ⟨mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp h) ha) (by linarith),
      by linarith,by linarith⟩

theorem RunSwing.edge (swing : RunSwing X P G a w x)
    (fit : GridFit f X G P) (hf : Dens f g) (hx : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (ha : a ≠ 0) (hw : 0 < w)
    (calm : OracleCount.Calm g a A B O) (good : ∃ y ∈ Icc A B, y ∉ O ∧ |y-x| ≤ w)
    (hL : 0 ≤ L) (hR : R ≤ 1) (hl : A ≤ L) (hr : R ≤ B)
    (kl : IsKnot P L) (kr : IsKnot P R) (gr : OnGrid G R)
    (osc : ∀ y ∈ Ico L R, ∀ z ∈ Ico L R, |histogram X P y - histogram X P z| ≤ |a| *w/2048)
    (height : ∀ y ∈ Ico L R, histogram X P y ≤ C)
    (mesh : C*((n:ℝ)/G) ≤ n*(|a| *w^2/32)) :
    min (x-L) (R-x) < 2*w := by
  by_contra! far
  obtain ⟨fl,fr⟩ := le_min_iff.mp far
  obtain ⟨t,gt,lt',rt',hit⟩ := swing.contact fit.1 hn hg ha hw
    (fun y hy => height y (Ico_subset_Ico (by linarith) (by linarith) hy)) mesh
  refine run_interior fit hf hx hn hL hR kl kr gr gt hw (by linarith) (by linarith) ?_ osc hit
  obtain ⟨y,hy,ho,close⟩ := good
  obtain ⟨h1,h2⟩ := abs_le.mp close
  intro l r hll hlt htr hrr
  exact calm.near hf (hl.trans hll) (by linarith) (hrr.trans hr) hy ho (by linarith) (by linarith)

theorem swing_selection (fit : GridFit f X G P) (hf : Dens f g) (hx : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (ha : a ≠ 0) (hw : 0 < w)
    (calm : OracleCount.Calm g a A B O)
    (hL : 0 ≤ L) (hR : R ≤ 1) (hl : A ≤ L) (hr : R ≤ B) (hlr : L < R)
    (kl : IsKnot P L) (kr : IsKnot P R) (gl : OnGrid G L) (gr : OnGrid G R)
    (osc : ∀ y ∈ Ico L R, ∀ z ∈ Ico L R, |histogram X P y - histogram X P z| ≤ |a| *w/2048)
    (height : ∀ y ∈ Ico L R, histogram X P y ≤ C)
    (mesh : C*((n:ℝ)/G) ≤ n*(|a| *w^2/32)) (cost : n*(|a| *w/2048)*(2*w) ≤ b)
    (S : Finset ℕ) (sites : ∀ k ∈ S, let x := (k:ℝ)/G
      x ∈ Icc L R ∧ |drift X P x| ≤ b ∧ (∃ y ∈ Icc A B, y ∉ O ∧ |y-x| ≤ w) ∧
      RunSwing X P G a w x) :
    EdgeSelection X P G A B (2*w) b S := by
  refine Or.inr ⟨L,R,_,hl,hr,hlr,kl,kr,gl,gr,fun y hy z hz =>
    osc y ⟨hy.1.le,hy.2⟩ z ⟨hz.1.le,hz.2⟩,cost,?_⟩
  intro k hk
  obtain ⟨loc,small,good,swing⟩ := sites k hk
  exact ⟨loc,(swing.edge fit hf hx hn hg ha hw calm good hL hR hl hr kl kr gr osc height mesh).le,small⟩

/-- End bins in the same separated band suffice. Interior bins need
no arithmetic restriction, and the cost of reversals is explicit. -/
theorem RunPoints.band_swing_selection {m i j : ℕ} {s : ℕ → ℕ} {u : ℕ → ℝ} {ρ v : ℝ}
    (p : RunPoints f G m s u) (seq : GridSeq P G m s)
    (fit : GridFit f X G P) (hf : Dens f g) (hx : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (ha : a ≠ 0) (hw : 0 < w)
    (calm : OracleCount.Calm g a A B O)
    (hij : i ≤ j) (hj : j < m) (hl : A ≤ (s i:ℝ)/G) (hr : (s (j+1):ℝ)/G ≤ B)
    (bi : band ((n:ℝ)/G) ρ v (GridFine.binHeight X G s i))
    (bj : band ((n:ℝ)/G) ρ v (GridFine.binHeight X G s j))
    (gap : 2*(∫ z in u i..u j, |g z|)+v < 1/(((n:ℝ)/G)*ρ^2)/4)
    (flat : v+((∫ z in u i..u j, |g z|)-|f (u j)-f (u i)|) ≤ |a| *w/2048)
    (height : ∀ y ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G), histogram X P y ≤ C)
    (mesh : C*((n:ℝ)/G) ≤ n*(|a| *w^2/32)) (cost : n*(|a| *w/2048)*(2*w) ≤ b)
    (S : Finset ℕ) (sites : ∀ k ∈ S, let x := (k:ℝ)/G
      x ∈ Icc ((s i:ℝ)/G) ((s (j+1):ℝ)/G) ∧ |drift X P x| ≤ b ∧
      (∃ y ∈ Icc A B, y ∉ O ∧ |y-x| ≤ w) ∧ RunSwing X P G a w x) :
    EdgeSelection X P G A B (2*w) b S := by
  have hi := hij.trans_lt hj
  have hlt : (s i:ℝ)/G < (s (j+1):ℝ)/G :=
    div_lt_div_of_pos_right (by exact_mod_cast (seq.le_of_le hij hj.le).trans_lt (seq.lt j hj))
      (by positivity)
  exact swing_selection fit hf hx hn hg ha hw calm (fit.1.proper _ (seq.mem i hi)).1
    (fit.1.proper _ (seq.mem j hj)).2.2 hl hr hlt (seq_knot seq fit.1 hg hi.le)
    (seq_knot seq fit.1 hg hj) (fit.1.knots _ (seq.mem i hi)).1
    (fit.1.knots _ (seq.mem j hj)).2
    (fun y hy z hz => (p.band_oscillation seq fit hf hn hg hij hj bi bj gap y hy z hz).trans flat)
    height mesh cost S sites

end OracleCount.GridH1

module
public import GridCounts.StableSplice
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Disputed turns from a cheap local replacement

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. A single splice witnesses every qualifying disputed
site on either path inside the common interval. No upper bound
on the number of edges in the replacement is needed.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r s R σ γ : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m a b c d i : ℕ}

theorem splice_turnNear (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m)
    (hab : a ≤ b) (hbj : b ≤ j) (hcd : c ≤ d) (hdm : d ≤ m)
    (hl : x a = y c) (hr : x b = y d)
    (hg : (∑ t ∈ Finset.Ico c d, edgeExcess S l (fee W id 0) (y t) (y (t+1))) ≤ γ) :
    turnNear S l r γ W x j ∧
    ∃ z : ℕ → ℝ, turnNear S l r γ W z (a+(d-c)+(j-b)) ∧
      ∀ i ≤ d-c, z (a+i) = y (c+i) := by
  obtain ⟨z,hz,hzy,he⟩ := splice_excess hs hx hb hy hab hbj hcd hdm hl hr
  have hzle := sub_le_iff_le_add'.mp (he.trans_le hg)
  have hxle := hb.best z _ (hz.left.trans hx.left.symm) (hz.right.trans hx.right.symm)
    hz.mem hz.inc
  exact ⟨⟨hx,hxle.trans hzle⟩,z,⟨hz,hzle⟩,hzy⟩

theorem splice_disputed_opt (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m)
    (hab : a ≤ b) (hbj : b ≤ j) (hcd : c ≤ d) (hdm : d ≤ m)
    (hl : x a = y c) (hr : x b = y d)
    (hg : (∑ t ∈ Finset.Ico c d, edgeExcess S l (fee W id 0) (y t) (y (t+1))) ≤ γ)
    (hai : a ≤ i) (hib : i+2 ≤ b) (hmiss : ¬ UsesSite y m (x (i+1)))
    (hw : x (i+1) - x i ≤ s)
    (he : R ≤ σ*(W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2)))) :
    disputedTurn S l r (x (i+1)) s R σ γ W := by
  obtain ⟨hn,z,hz,hzy⟩ := splice_turnNear hs hx hb hy hab hbj hcd hdm hl hr hg
  refine ⟨⟨x,j,hn,i,hib.trans hbj,rfl,hw,he⟩,z,_,hz,?_⟩
  rintro ⟨v,hv,hev⟩
  have ha : z a = x a := (hzy 0 (Nat.zero_le _)).trans hl.symm
  have hlast : z (a+(d-c)) = x b := by rw [hzy _ le_rfl,Nat.add_sub_of_le hcd,hr]
  have hv₀ : a ≤ v := by
    by_contra! h
    have h' := hz.1.mono hv (by show a ≤ _; omega) h
    rw [hev,ha] at h'
    exact h'.not_ge (hx.mono.monotoneOn (hab.trans hbj) (show i+1 ≤ j by omega) (by omega))
  have hv₁ : v ≤ a+(d-c) := by
    by_contra! h
    have h' := hz.1.mono (show a+(d-c) ≤ _ by omega) hv h
    rw [hev,hlast] at h'
    exact h'.not_ge (hx.mono.monotoneOn (show i+1 ≤ j by omega) hbj (by omega))
  apply hmiss
  refine ⟨c+(v-a),by omega,?_⟩
  rw [← hzy (v-a) (by omega),Nat.add_sub_of_le hv₀,hev]

theorem splice_disputed_alt (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m)
    (hab : a ≤ b) (hbj : b ≤ j) (hcd : c ≤ d) (hdm : d ≤ m)
    (hl : x a = y c) (hr : x b = y d)
    (hg : (∑ t ∈ Finset.Ico c d, edgeExcess S l (fee W id 0) (y t) (y (t+1))) ≤ γ)
    (hci : c ≤ i) (hid : i+2 ≤ d) (hmiss : ¬ UsesSite x j (y (i+1)))
    (hw : y (i+1) - y i ≤ s)
    (he : R ≤ σ*(W (y (i+1)) - splitChord W (y (i+1)) (y i) (y (i+2)))) :
    disputedTurn S l r (y (i+1)) s R σ γ W := by
  obtain ⟨hn,z,hz,hzy⟩ := splice_turnNear hs hx hb hy hab hbj hcd hdm hl hr hg
  refine ⟨⟨z,_,hz,a+(i-c),by omega,?_,?_,?_⟩,x,j,hn,hmiss⟩
  · rw [Nat.add_assoc,hzy _ (by omega),← Nat.add_assoc,Nat.add_sub_of_le hci]
  · rwa [hzy _ (by omega),Nat.add_sub_of_le hci]
  · rwa [hzy _ (by omega),Nat.add_sub_of_le hci,Nat.add_assoc a,hzy _ (by omega),
      ← Nat.add_assoc c,Nat.add_sub_of_le hci]

end OracleCount.GridCone

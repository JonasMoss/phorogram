module

public import LinearZero.RampCodeWidthBounds

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {α β : Type} {n b k j D : ℕ} {Y : Fin n → ℚ}


variable {W : ℕ}
variable {L : ℕ} {a z : Mark}

theorem chainW {l : List α} {f : α → α → P Bool} (h : ∀ x ∈ l, ∀ y ∈ l, Fits W (f x y)) :
    Fits W (chain f l) := by
  induction l using chain.induct with
  | case1 a b t ih =>
    simp only [chain,bindW,pureW,and_true]
    exact ⟨h _ List.mem_cons_self _ (by simp),ih fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
  | case2 l h =>
    rw [chain] <;> try assumption
    exact pureW _

theorem midWH (r : Room Y L W) (ha : MarkOK L a) (hz : MarkOK L z)
    (hk : k.size ≤ L) :
    Fits W (midP Y a z k) ∧ MarkOK (4*L) (out (midP Y a z k)) := by
  have := r.many
  have := r.big
  have := boundsH r ha hz k
  have hh : H (1/2) = 2 := by norm_num [H, Rat.div_def',Rat.num_divInt,Rat.den_divInt]; rfl
  simp -implicitDefEqProofs only [midP,bindW,out_bind,out_pure,add_out,mul_out,sub_out,pureW,
    boundsP_out,MarkOK]
  have := subH (bounds Y a z k).2 (bounds Y a z k).1
  have := mulH ((bounds Y a z k).2-(bounds Y a z k).1) (1/2)
  refine ⟨⟨boundsW r ha hz hk,subW (by omega),mulW (by omega),addW (by omega),trivial⟩,
    (addH ..).trans (by omega),by omega⟩

theorem MarkOK.mono {m : ℕ} (ha : MarkOK L a) (h : L ≤ m) : MarkOK m a :=
  ⟨ha.1.trans h,ha.2.trans h⟩

theorem originOK (h : 1 ≤ L) : MarkOK L (0,0) := ⟨h,Nat.zero_le _⟩

theorem checkMarks (r : Room Y L W) (l : List Mark) (h : ∀ x ∈ l, MarkOK (4*L) x) :
    Fits W (chain (fun p q => lt p.2 q.2) l) ∧
    Fits W (chain (fun p q => do return (← less p.1 q.1) && (← nle p.2 q.2)) l) ∧
    Fits W (every (fun p => do return (← inside Y p.1 p.2) && (← le 0 p.1) && (← le p.1 1)) l) := by
  have := r.many
  have := r.big
  refine ⟨chainW ?_,chainW ?_,?_⟩
  · intro x hx y hy
    exact (ltW ..).mpr ⟨(h x hx).2.trans (by omega),(h y hy).2.trans (by omega)⟩
  · intro x hx y hy
    obtain ⟨hx1,hx2⟩ := h x hx
    obtain ⟨hy1,hy2⟩ := h y hy
    simp only [bindW,nleW,pureW]
    exact ⟨lessW (by omega),⟨by omega,by omega⟩,trivial⟩
  simp only [every,bindW,pureW,and_true]
  apply eachW
  intro x hx
  obtain ⟨hx1,hx2⟩ := h x hx
  simp only [bindW,pureW]
  exact ⟨insideW r (by omega) (by omega),leW (by rw [zeroH]; omega),
    leW (by rw [oneH]; omega),trivial⟩

def KeyOK (L : ℕ) (e : Key) := MarkOK L e.1 ∧ MarkOK L e.2.1 ∧ ∀ k ∈ e.2.2, k.size ≤ L

theorem validW (r : Room Y L W) {e : Key} (h : KeyOK L e) :
    Fits W (validP Y e.1 e.2.1 e.2.2) := by
  obtain ⟨ha,hz,hc⟩ := h
  have := r.big
  have := r.many
  let f := midP Y e.1 e.2.1
  let t := out (f e.1.2)
  have ht : MarkOK (4*L) t := (midWH r ha hz ha.2).2
  have hs := checkMarks r (t :: (out (each f e.2.2) ++ [e.2.1])) (by
    intro p hp
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,each_out,List.mem_map] at hp
    rcases hp with rfl|⟨k,hk,rfl⟩|rfl
    · exact ht
    · exact (midWH r ha hz (hc _ hk)).2
    · exact hz.mono (by omega))
  simp -implicitDefEqProofs only [validP,bindW,pureW,and_true]
  refine ⟨(midWH r ha hz ha.2).1,eachW (fun k hk => (midWH r ha hz (hc _ hk)).1),
    hs.1,hs.2.1,hs.2.2,(nnW ..).mpr ⟨ht.2.trans (by omega),Nat.zero_le _⟩,
    markW (L := 4*L) ?_ (ha.mono (by omega)) (by omega)⟩
  split
  · exact originOK (by omega)
  · exact ht

end Width
end LinearZero.GridPath.Meter.Serial.Code

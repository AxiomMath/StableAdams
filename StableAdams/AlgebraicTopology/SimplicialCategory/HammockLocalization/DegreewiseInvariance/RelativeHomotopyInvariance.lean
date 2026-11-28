module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.CoefficientFamily
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.BaseCase
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.Concatenation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degreewise hammock relative homotopy invariance

Let `F : (C_•, U_•) → (D_•, V_•)` be
a relative simplicial functor (`RelSF`) between simplicial categories with sets of objects
(`C, D : Type u` with `Category.{u}`), identity on the fixed object set (the object map
`F.obj` is a bijection). If its maps of hom simplicial sets `C(x, y) → D(F x, F y)` and of marked
hom simplicial sets `U(x, y) → V(F x, F y)` are weak equivalences, then its specified entrywise
map `diag_{p,q} H(C_q, U_q)(x, y)_p ⟶ diag_{p,q} H(D_q, V_q)(F x, F y)_p` is weak for every
`x, y` (`degreewise_hammock_relative_homotopy_invariance`).

Proof: induction on the length of a word proves that every diagonal
fixed-word map is weak (`fixedWord_weak`): the empty word and the one-letter words are the base
cases (`weak_empty`, `weak_plus`, `weak_minus`), a longer word splits as `s t` with both nonempty
and the two-sided Grothendieck invariance gives the step (`step`). Proper-word colimit invariance
and the normalization isomorphisms give the actual entrywise map (`weak_HqMap_of_fixedWord`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]
  {D : Type u} [Category.{u} D] [SimplicialCategory D]
  {M : DegMarking C} {M' : DegMarking D} (F : RelSF M M') (hbij : Function.Bijective F.obj)
  (hUV : ∀ a b : C, SSetW.IsWeakEquivalence ((markedSFun F).app a b))

include hbij hUV in
/-- **The inductive step**, in all four sign cases. -/
theorem step (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)
    (IHs : ∀ x z, SSetW.IsWeakEquivalence (diag.map (degAMap F s x z)))
    (IHt : ∀ z y, SSetW.IsWeakEquivalence (diag.map (degAMap F t z y))) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F (cat s t) x y)) := by
  cases hls : s.s (lp hs) <;> cases hlt : t.s (fp ht)
  · exact step_MM F hbij hUV s t hs ht x y hls hlt (IHs x) (fun z => IHt z y)
  · exact step_MP F hbij hUV s t hs ht x y hls hlt (IHs x) (fun z => IHt z y)
  · exact step_PM F hbij hUV s t hs ht x y hls hlt (IHs x) (fun z => IHt z y)
  · exact step_PP F hbij hUV s t hs ht x y hls hlt (IHs x) (fun z => IHt z y)

lemma word_split (m : ℕ) (f : Fin (m + 2) → Bool) :
    (⟨m + 2, f⟩ : SWord) = cat ⟨m + 1, fun i => f (Fin.castSucc i)⟩ ⟨1, fun _ => f (Fin.last _)⟩ := by
  change (⟨m + 2, f⟩ : SWord) = ⟨(m + 1) + 1, Fin.append _ _⟩
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change f (Fin.last _) = Fin.append (fun i : Fin (m + 1) => f i.castSucc)
      (fun _ : Fin 1 => f (Fin.last _)) (Fin.natAdd (m + 1) 0)
    rw [Fin.append_right]
  · change f j.castSucc = Fin.append (fun i : Fin (m + 1) => f i.castSucc)
      (fun _ : Fin 1 => f (Fin.last _)) (Fin.castAdd 1 j)
    rw [Fin.append_left]

include hbij hUV in
/-- **Every diagonal fixed-word map is weak**, by induction on the length of the word. -/
theorem fixedWord_weak (hA : ∀ x y : C, SSetW.IsWeakEquivalence (F.hom x y)) :
    ∀ (w : SWord) (x y : C), SSetW.IsWeakEquivalence (diag.map (degAMap F w x y)) := by
  suffices h : ∀ n (w : SWord), w.n = n → ∀ x y : C,
      SSetW.IsWeakEquivalence (diag.map (degAMap F w x y)) from fun w => h w.n w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro ⟨n', f⟩ hw x y
  change n' = n at hw
  subst hw
  match n', f, ih with
  | 0, f, _ =>
    have : (⟨0, f⟩ : SWord) = wE := by
      congr 1; funext i; exact i.elim0
    rw [this]
    exact weak_empty F hbij.1 x y
  | 1, f, _ =>
    cases hf : f 0
    · have : (⟨1, f⟩ : SWord) = wM := by
        congr 1; funext i; rw [fin1_eq i, hf]
      rw [this]
      exact weak_minus F x y (hUV y x)
    · have : (⟨1, f⟩ : SWord) = wP := by
        congr 1; funext i; rw [fin1_eq i, hf]
      rw [this]
      exact weak_plus F x y (hA x y)
  | m + 2, f, ih =>
    rw [word_split m f]
    exact step F hbij hUV _ _ (Nat.succ_pos _) Nat.one_pos x y
      (fun x z => ih (m + 1) (by omega) _ rfl x z) (fun z y => ih 1 (by omega) _ rfl z y)

include hbij hUV in
/-- Let `F : (C_•, U_•) → (D_•, V_•)` be
a relative simplicial functor on the same fixed object set (`F.obj` bijective), whose maps on
all hom simplicial sets of both `C → D` and `U → V` are weak equivalences. Then its specified
entrywise map `diag_{p,q} H(C_q, U_q)(x, y)_p ⟶ diag_{p,q} H(D_q, V_q)(F x, F y)_p` is weak for
every `x, y`. -/
theorem degreewise_hammock_relative_homotopy_invariance
    (hA : ∀ x y : C, SSetW.IsWeakEquivalence (F.hom x y)) (x y : C) :
    SSetW.IsWeakEquivalence (diag.map (HqMap F x y)) :=
  weak_HqMap_of_fixedWord F x y fun w => fixedWord_weak F hbij hUV hA w x y

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.ReducedWalkCover
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
public import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.TreeContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Row evaluation as a map of simplicial sets; the free case

* `disc X`: the discrete (constant) simplicial set on a type;
* `evRow_eq_zero`: for a hammock between constant chains, all rows evaluate to the same arrow of
  `W⁻¹C` (the vertical arrows of the endpoint chains are identities);
* `evMap W x y : H(C, W)(x, y) ⟶ W⁻¹C(x, y)_disc`: **actual row evaluation**
  (`ReducedFreeAlgebraMonad.HammockPi0.evRow`, any row), a map of simplicial sets (it commutes with
  every row operator, followed by normalization);
* `weak_evMap_paths`: **the case `C = W = Path(G)`** for an arbitrary quiver `G`: under the
  signed-cover decomposition (`SignedWordHammockColimit.SignedCover.isIso_sigmaMap`) the row map is the coproduct over
  reduced walks `u : x ⇝ y` of the maps `H(G̃_x)(∅, u) ⟶ *`, each weak by tree contractibility
  (`SignedWordHammockColimit.TreeInf.tree_hammock_contractible`), followed by the bijection of reduced walks with
  `W[W⁻¹](x, y)` (`ReducedFreeAlgebraMonad.SignedPathRed.toLoc`). Empty index sets (disconnected endpoints) are
  included.
-/

open CategoryTheory Limits Quiver MonoidalCategory

universe w v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

/-! ### Discrete simplicial sets -/

/-- **The discrete simplicial set** on a type. -/
abbrev disc (X : Type w) : SSet.{w} := (Functor.const SimplexCategoryᵒᵖ).obj X

/-- A bijection of types as an isomorphism of discrete simplicial sets. -/
def discIso {X Y : Type w} (e : X ≃ Y) : disc X ≅ disc Y := (Functor.const _).mapIso e.toIso

lemma discIso_hom_app {X Y : Type w} (e : X ≃ Y) (n : SimplexCategoryᵒᵖ) (x : X) :
    (discIso e).hom.app n x = e x := rfl

/-- `∐_i (X_i)_disc ≅ (Σ_i X_i)_disc`. -/
def sigmaDisc {ι : Type w} (X : ι → Type w) : SigmaSS (fun i => disc (X i)) ≅ disc (Σ i, X i) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

lemma sigmaDisc_hom_app {ι : Type w} (X : ι → Type w) (n : SimplexCategoryᵒᵖ) (e : Σ i, X i) :
    (sigmaDisc X).hom.app n e = e := rfl

/-- `A_disc × B_disc ≅ (A × B)_disc`. -/
def prodDisc (A B : Type w) : disc A ⊗ disc B ≅ disc (A × B) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

lemma prodDisc_hom_app (A B : Type w) (n : SimplexCategoryᵒᵖ) (e : (disc A ⊗ disc B).obj n) :
    (prodDisc A B).hom.app n e = e := rfl

/-- `disc PUnit` is terminal. -/
def isTerminal_disc_punit : IsTerminal (disc PUnit.{w + 1}) :=
  IsTerminal.ofUniqueHom (fun X => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit })
    (fun X f => by ext n x; rfl)

lemma weak_to_disc_punit (X : SSet.{w}) (f : X ⟶ disc PUnit.{w + 1})
    (h : SSetW.IsWeakEquivalence (terminal.from X)) : SSetW.IsWeakEquivalence f := by
  have e : f = terminal.from X ≫ (terminalIsoIsTerminal isTerminal_disc_punit.{w}).hom :=
    isTerminal_disc_punit.{w}.hom_ext _ _
  rw [e]
  exact h.comp (SSetW.isWeakEquivalence_of_isIso _)

/-! ### All rows evaluate alike -/

section Rows

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

lemma evCol_le {q : ℕ} {i j : Fin (q + 1)} (h : i ≤ j) {F G : VChain W q} (c : Column F G) :
    W.Q.map (F.F.map (homOfLE h)) ≫ evCol j c = evCol i c ≫ W.Q.map (G.F.map (homOfLE h)) := by
  cases c with
  | fwd α =>
    change W.Q.map _ ≫ W.Q.map (α.app j) = W.Q.map (α.app i) ≫ W.Q.map _
    rw [← Functor.map_comp, ← Functor.map_comp, α.naturality]
  | bwd β hβ =>
    have := MorphismProperty.Q_inverts W _ (hβ i)
    have := MorphismProperty.Q_inverts W _ (hβ j)
    change W.Q.map _ ≫ inv (W.Q.map (β.app j)) = inv (W.Q.map (β.app i)) ≫ W.Q.map _
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, ← Functor.map_comp,
      ← Functor.map_comp, β.naturality]

lemma evRow_le {q : ℕ} {i j : Fin (q + 1)} (h : i ≤ j) {F : VChain W q} :
    ∀ {G : VChain W q} (r : Path F G),
      W.Q.map (F.F.map (homOfLE h)) ≫ evRow j r = evRow i r ≫ W.Q.map (G.F.map (homOfLE h))
  | _, .nil => by simp [evRow]
  | _, .cons r c => by
    change _ ≫ evRow j r ≫ evCol j c = (evRow i r ≫ evCol i c) ≫ _
    rw [← Category.assoc, evRow_le h r, Category.assoc, Category.assoc, evCol_le]

/-- **All rows of a hammock evaluate alike.** -/
theorem evRow_eq_zero {q : ℕ} {X Y : C} (r : HammockWord (W := W) q X Y) (i : Fin (q + 1)) :
    evRow i r = evRow 0 r := by
  have h := evRow_le (Fin.zero_le i) r
  erw [VChain.const_map, VChain.const_map, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h

variable (W) in
/-- **Actual row evaluation** `H(C, W)(x, y) ⟶ W⁻¹C(x, y)_disc`. -/
def evMap (x y : C) : hom W x y ⟶ disc (W.Q.obj x ⟶ W.Q.obj y) where
  app n := TypeCat.ofHom fun w => evRow 0 w.1
  naturality n m f := by
    ext w
    change evRow 0 (norm (HammockWord.restrict f.unop w.1)) = evRow 0 w.1
    rw [evRow_norm]
    exact (evRow_restrict f.unop 0 w.1).trans (evRow_eq_zero w.1 _)

end Rows

/-! ### The free case `C = W = Path(G)` -/

section Free

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathRed StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.SignedCover

variable {Q : Type u} [Quiver.{v} Q] (x : Q)

/-- The reduced walks `x ⇝ y`, as cover vertices over `y`, are the arrows of the reduced-walk
groupoid. -/
def fibEquiv (y : Q) : Fib x y ≃ (toR x ⟶ toR y) where
  toFun P := P.2 ▸ ω x P.1
  invFun r := ⟨⟨⟨y, r.1⟩, r.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨z, p⟩, hp⟩, h⟩
    change z = y at h
    subst h
    rfl
  right_inv _ := rfl

/-- `toLoc` is bijective on arrows. -/
def locHomEquiv (y : Q) :
    (toR x ⟶ toR y) ≃ ((⊤ : MorphismProperty (Paths Q)).Q.obj x ⟶ (⊤ : MorphismProperty (Paths Q)).Q.obj y) where
  toFun f := toLoc.map f
  invFun f := fromLoc.map f
  left_inv f := eq_of_heq (Functor.hcongr_hom (toLoc_fromLoc (V := Q)) f)
  right_inv f := eq_of_heq (Functor.hcongr_hom (fromLoc_toLoc (V := Q)) f)

lemma evRow_coverMapY {y : Q} (P : Fib x y) {n : SimplexCategoryᵒᵖ}
    (w : (hom (WU x) (Cover.root x : Paths (Cover Q x)) P.1).obj n) :
    evRow 0 ((coverMapY x P).app n w).1 = locHomEquiv x y (fibEquiv x y P) := by
  obtain ⟨P, rfl⟩ := P
  rw [coverMapY_app_of_eq]
  have h := fromLoc_evRow_coverMap x w 0
  refine (eq_of_heq (Functor.hcongr_hom (fromLoc_toLoc (V := Q)) _)).symm.trans ?_
  exact congrArg toLoc.map h

/-- The projection of the coproduct to its index. -/
def toIdx (y : Q) : sigmaH x y ⟶ disc (Fib x y) where
  app n := TypeCat.ofHom fun e => e.1
  naturality _ _ _ := rfl

lemma weak_toIdx (y : Q) : SSetW.IsWeakEquivalence (toIdx x y) := by
  let e : sigmaH x y ≅ SigmaSS (fun P : Fib x y => hom (WU x) (Cover.root x : Paths (Cover Q x)) P.1) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  let e' : SigmaSS (fun _ : Fib x y => disc PUnit.{max u v + 1}) ≅ disc (Fib x y) :=
    sigmaDisc _ ≪≫ discIso (Equiv.sigmaPUnit _)
  have h : toIdx x y = e.hom ≫ sigmaMapSS (fun P => (isTerminal_disc_punit.from _)) ≫ e'.hom := by
    ext n ⟨P, w⟩; rfl
  rw [h]
  refine (SSetW.isWeakEquivalence_of_isIso _).comp (((weak_sigmaMapSS _ fun P => ?_)).comp
    (SSetW.isWeakEquivalence_of_isIso _))
  exact weak_to_disc_punit _ _
    (SignedWordHammockColimit.TreeInf.tree_hammock_contractible ReducedFreeAlgebraMonad.SignedPathCover.isOrientedTree _ _)

/-- **The case `C = W = Path(G)`**:
actual row evaluation `H(W, W)(x, y) ⟶ W[W⁻¹](x, y)_disc` is a weak equivalence, for an
arbitrary quiver `G` (no finiteness or connectedness). -/
theorem weak_evMap_paths (y : Q) :
    SSetW.IsWeakEquivalence (evMap (⊤ : MorphismProperty (Paths Q)) (x : Paths Q) (y : Paths Q)) := by
  have hs := isIso_sigmaMap x y
  have h : sigmaMap x y ≫ evMap (⊤ : MorphismProperty (Paths Q)) (x : Paths Q) (y : Paths Q) =
      toIdx x y ≫ (discIso ((fibEquiv x y).trans (locHomEquiv x y))).hom := by
    ext n ⟨P, w⟩
    exact evRow_coverMapY x P w
  have h' : evMap (⊤ : MorphismProperty (Paths Q)) (x : Paths Q) (y : Paths Q) =
      inv (sigmaMap x y) ≫ toIdx x y ≫ (discIso ((fibEquiv x y).trans (locHomEquiv x y))).hom := by
    rw [← h, IsIso.inv_hom_id_assoc]
  rw [h']
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((weak_toIdx x y).comp
    (SSetW.isWeakEquivalence_of_isIso _))

end Free

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE

end

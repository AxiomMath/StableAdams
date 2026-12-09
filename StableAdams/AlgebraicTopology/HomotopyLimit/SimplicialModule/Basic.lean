module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy limit of a diagram of simplicial modules

For a ring `R` and a diagram `F : J ⥤ SimplicialObject (ModuleCat R)`, the `n`-simplices of the
Bousfield–Kan homotopy limit of the underlying diagram, `N(J/–) × Δ[n] ⟶ F`, form a submodule of the
module of all families of values (the compatibility conditions are linear). This gives

* `holimM J : (J ⥤ SimplicialObject (ModuleCat R)) ⥤ SimplicialObject (ModuleCat R)`, and
* **`holimMIso`**: its underlying simplicial set is `holim` of the underlying diagram, naturally
  in `F` (`holimMIso_naturality`).

With the Moore comparison of `StableAdams.ArithmeticFractureSquare.SimplicialModel` (homotopy sets of a simplicial module are
the homology of its normalized Moore complex, naturally):

* **`holim_isWeak_iff_homology`**: for `α : F ⟶ G`, `holim` of the underlying map is a weak
  equivalence iff `holimM α` induces isomorphisms on all homology modules of the normalized Moore
  complexes (`umap_isWeak_iff_homology` is the one-object case).
* `holimM_homology_isIso_of_objectwise`: objectwise homology isomorphisms induce homology
  isomorphisms of `holimM`.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open HoLim

section general

variable {R : Type u} [Ring R] {J : Type u₁} [Category.{v₁} J]

/-- The underlying diagram of simplicial sets. -/
abbrev underD (F : J ⥤ SimplicialObject (ModuleCat.{w} R)) : J ⥤ SSet.{w} :=
  F ⋙ (Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))

/-- The ambient module of all families of values of an `n`-simplex of the homotopy limit. -/
abbrev Fam (F : J ⥤ SimplicialObject (ModuleCat.{w} R)) (n : SimplexCategory) :
    Type (max u₁ v₁ w) :=
  ∀ (j : J) (m : SimplexCategoryᵒᵖ), ((cyl.{w} (J := J) n).obj j).obj m →
    ULift.{max u₁ v₁} ((F.obj j).obj m)

/-- **The `n`-simplices of the module-valued homotopy limit**: the compatible families. -/
def famSub (F : J ⥤ SimplicialObject (ModuleCat.{w} R)) (n : SimplexCategory) :
    Submodule R (Fam F n) where
  carrier := {f | (∀ (j : J) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
      (x : ((cyl.{w} (J := J) n).obj j).obj m),
      (f j m' (((cyl.{w} (J := J) n).obj j).map g x)).down = ((F.obj j).map g).hom (f j m x).down) ∧
    ∀ {j j' : J} (g : j ⟶ j') (m : SimplexCategoryᵒᵖ) (x : ((cyl.{w} (J := J) n).obj j).obj m),
      (f j' m (((cyl.{w} (J := J) n).map g).app m x)).down = ((F.map g).app m).hom (f j m x).down}
  add_mem' {f f'} hf hf' :=
    ⟨fun j m m' g x => by
      change (f j m' _).down + (f' j m' _).down = ((F.obj j).map g).hom ((f j m x).down + (f' j m x).down)
      rw [hf.1, hf'.1, map_add],
     fun g m x => by
      change (f _ m _).down + (f' _ m _).down = ((F.map g).app m).hom ((f _ m x).down + (f' _ m x).down)
      rw [hf.2, hf'.2, map_add]⟩
  zero_mem' :=
    ⟨fun j m m' g x => (map_zero ((F.obj j).map g).hom).symm,
     fun g m x => (map_zero ((F.map g).app m).hom).symm⟩
  smul_mem' c f hf :=
    ⟨fun j m m' g x => by
      change c • (f j m' _).down = ((F.obj j).map g).hom (c • (f j m x).down)
      rw [hf.1, map_smul],
     fun g m x => by
      change c • (f _ m _).down = ((F.map g).app m).hom (c • (f _ m x).down)
      rw [hf.2, map_smul]⟩

variable {F : J ⥤ SimplicialObject (ModuleCat.{w} R)} {n : SimplexCategory}

/-- The family of values of a simplex of `holim`. -/
def toFam (η : cyl.{w} (J := J) n ⟶ lift (underD F)) : famSub F n :=
  ⟨fun j m x => (η.app j).app m x,
   fun j _ _ g x => congrArg ULift.down (ConcreteCategory.congr_hom ((η.app j).naturality g) x),
   fun g m x => congrArg ULift.down
     (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) m) x)⟩

/-- The simplex of `holim` with a given compatible family of values. -/
def ofFam (f : famSub F n) : cyl.{w} (J := J) n ⟶ lift (underD F) where
  app j :=
    { app := fun m => TypeCat.ofHom (f.1 j m)
      naturality := fun _ _ g => by
        ext x
        exact ULift.ext (f.2.1 j g x) }
  naturality _ _ g := by
    ext m x
    exact ULift.ext (f.2.2 g m x)

/-- Simplices of `holim` are the compatible families. -/
def famEquiv : (cyl.{w} (J := J) n ⟶ lift (underD F)) ≃ famSub F n where
  toFun := toFam
  invFun := ofFam
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)

variable (F) in
/-- The simplicial operators, as linear maps. -/
def famRes {m : SimplexCategory} (f : m ⟶ n) : famSub F n →ₗ[R] famSub F m where
  toFun s := toFam (cylMap f ≫ ofFam s)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)

variable (F) in
/-- **The module-valued homotopy limit.** -/
def holimMObj : SimplicialObject (ModuleCat.{max u₁ v₁ w} R) where
  obj k := ModuleCat.of R (famSub F k.unop)
  map g := ModuleCat.ofHom (famRes F g.unop)
  map_id k := by
    ext s : 2
    apply Subtype.ext
    funext j l x
    change s.1 j l (((cylMap (𝟙 k.unop)).app j).app l x) = s.1 j l x
    rw [cylMap_id]
    rfl
  map_comp f g := by
    ext s : 2
    apply Subtype.ext
    funext j l x
    change s.1 j l (((cylMap (g.unop ≫ f.unop)).app j).app l x) =
      s.1 j l (((cylMap f.unop).app j).app l (((cylMap g.unop).app j).app l x))
    rw [cylMap_comp]
    rfl

variable {G : J ⥤ SimplicialObject (ModuleCat.{w} R)}

/-- The map of compatible families induced by `α : F ⟶ G`. -/
def famMap (α : F ⟶ G) (k : SimplexCategory) : famSub F k →ₗ[R] famSub G k where
  toFun s := toFam (ofFam s ≫ Functor.whiskerRight
    (Functor.whiskerRight α ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))
    SSet.uliftFunctor)
  map_add' s t := by
    apply Subtype.ext
    funext j l x
    exact ULift.ext (map_add ((α.app j).app l).hom (s.1 j l x).down (t.1 j l x).down)
  map_smul' c s := by
    apply Subtype.ext
    funext j l x
    exact ULift.ext (map_smul ((α.app j).app l).hom c (s.1 j l x).down)

variable (J R) in
/-- **The module-valued homotopy limit as a functor of the diagram.** -/
def holimM : (J ⥤ SimplicialObject (ModuleCat.{w} R)) ⥤
    SimplicialObject (ModuleCat.{max u₁ v₁ w} R) where
  obj := holimMObj
  map α :=
    { app := fun k => ModuleCat.ofHom (famMap α k.unop)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F) in
/-- **The underlying simplicial set of `holimM F` is `holim` of the underlying diagram.** -/
def holimMIso : (holimM R J).obj F ⋙ forget (ModuleCat.{max u₁ v₁ w} R) ≅ (holim J).obj (underD F) :=
  NatIso.ofComponents (fun k => (famEquiv (F := F) (n := k.unop)).symm.toIso) (fun _ => rfl)

/-- **Naturality of `holimMIso`.** -/
lemma holimMIso_naturality (α : F ⟶ G) :
    Functor.whiskerRight ((holimM R J).map α) (forget (ModuleCat.{max u₁ v₁ w} R)) ≫
        (holimMIso G).hom =
      (holimMIso F).hom ≫
        (holim J).map (Functor.whiskerRight α
          ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R)))) :=
  rfl

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.GammaSpaceHomotopyTheory in
/-- A map of simplicial modules is a weak equivalence of underlying simplicial sets iff it induces
isomorphisms on the homology of the normalized Moore complexes. -/
theorem umap_isWeak_iff_homology {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B) :
    SSetW.IsWeakEquivalence (Umap f) ↔
      ∀ n, IsIso (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{w} R)).map f) n) := by
  refine ⟨fun h n => ?_, isWeakEquivalence_of_isIso_homologyMap f⟩
  have hK : KanW (Umap f) :=
    (SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 h)
  rw [ConcreteCategory.isIso_iff_bijective]
  cases n with
  | zero =>
    exact (bijective_iff_of_conj (piZeroEquiv A) (piZeroEquiv B)
      (piZeroEquiv_naturality A f)).1 hK.1
  | succ n =>
    exact (bijective_iff_of_conj (vertexEquiv A n (zeroV A))
      (vertexEquiv B n ((Umap f).app _ (zeroV A))) (vertexEquiv_naturality n f (zeroV A))).1
        (hK.2 n (zeroV A))

/-- **The homotopy limit of the underlying map is weak iff the module-valued homotopy limit is a
homology isomorphism.** -/
theorem holim_isWeak_iff_homology (α : F ⟶ G) :
    SSetW.IsWeakEquivalence ((holim J).map (Functor.whiskerRight α
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))) ↔
      ∀ n, IsIso (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{max u₁ v₁ w} R)).map ((holimM R J).map α)) n) := by
  rw [← umap_isWeak_iff_homology]
  have sq := holimMIso_naturality α
  have hF := @SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom (holimMIso F))
  have hG := @SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom (holimMIso G))
  constructor
  · intro h
    have h2 : SSetW.IsWeakEquivalence (StableAdams.ArithmeticFractureSquare.SimplicialModel.Umap ((holimM R J).map α) ≫
        (holimMIso G).hom) := by
      rw [sq]; exact hF.comp h
    exact SSetW.IsWeakEquivalence.of_comp_left hG h2
  · intro h
    have h2 : SSetW.IsWeakEquivalence ((holimMIso F).hom ≫ (holim J).map (Functor.whiskerRight α
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))) := by
      rw [← sq]; exact h.comp hG
    exact SSetW.IsWeakEquivalence.of_comp_right hF h2

/-- **Homotopy invariance of the module-valued homotopy limit**: objectwise homology isomorphisms
induce homology isomorphisms of `holimM` (BK XI.5.6 through `holim_isWeak_iff_homology`). -/
theorem holimM_homology_isIso_of_objectwise (α : F ⟶ G)
    (h : ∀ (j : J) (n : ℕ), IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{w} R)).map (α.app j)) n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{max u₁ v₁ w} R)).map ((holimM R J).map α)) n) :=
  (holim_isWeak_iff_homology α).1
    (@HoLim.holim_isWeakEquivalence' J _ (underD F) (underD G) _
      (fun j => StableAdams.ArithmeticFractureSquare.SimplicialModel.kanComplex_U (F.obj j))
      (fun j => StableAdams.ArithmeticFractureSquare.SimplicialModel.kanComplex_U (G.obj j))
      (fun j => (umap_isWeak_iff_homology (α.app j)).2 (h j))) n

end general

end HolimTot

end StableAdams.EtaleHomotopyType

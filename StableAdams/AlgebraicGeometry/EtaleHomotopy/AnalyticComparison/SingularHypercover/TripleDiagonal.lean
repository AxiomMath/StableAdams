module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.LiftOver
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hypercover singular middle object and its strict comparison maps

Let `X : SimplicialObject (Over B)` be a simplicial scheme over a base `B`, with underlying
simplicial scheme `Xs` and locally noetherian terms. Let `An : Over B ⥤ TopCat` be a point-space
functor, for example the analytic point spaces over `B = Spec ℂ`. For a bisimplicial object `D` of
`Over B`, its **triple diagonal** `tripleF.obj D` has `k`-simplices `Sing_k (An D_{k,k})`.

* `Sh An : HRRₚ(Xs) ⥤ SSet`: Friedlander's hypercover middle object. For a pointed rigid
  hypercovering `V`, `Sh(V)_k = Sing_k (An V_{k,k})`, with `V_{k,k} ⟶ X_k ⟶ B`. `Sing` is applied
  to the actual diagonal terms of the hypercovering.
* `τh An : Sh An ⟶ const (singX An)`: the augmentation `V_{k,k} ⟶ X_k`. Here
  `singX An = diag (k ↦ Sing (An X_k))` is the diagonal of the singular bisimplicial set of `X`.
* `Sc An : RCₛ(Xs) ⥤ SSet`: the singular Čech middle object. For a simplicial rigid cover `U`,
  `Sc(U)_k = Sing_k (An C_k(U))`, where `C_k(U)` is the `(k+1)`-fold fibre product of `U_k` over
  `X_k` (Mathlib's Čech nerve), lying over `B` through `X_k`.
* `τc An : Sc An ⟶ const (singX An)`: its augmentation.
* `μ An : Sh An ⟶ cover₀ ⋙ Sc An`: the natural comparison of middle objects. It is induced by the
  scheme map `toCechBisimplicial` (`V_{k,k} ⟶ C_k(V_{k,0})`).
* `μ_τ`: `μ` commutes with the augmentations: `μ ≫ cover₀ ⋙ τc = τh`.

**Component maps.** A natural continuous point map `κ : An ⟶ Over.forget B ⋙ Scheme.forgetToTop`
(to the Zariski space) gives:

* `ρh An κ : Sh An ⟶ hyperType`: a singular simplex goes to the connected component of
  `V_{k,k}` containing its image;
* `ρc An κ : Sc An ⟶ rigidCechType`;
* `μ_ρ`: `μ` commutes with the component maps: `μ ≫ cover₀ ⋙ ρc = ρh ≫ toCech`.

All maps are strict maps of simplicial sets, natural on the index categories. No homotopical
statement about `ρ` or `τ` is made here (Friedlander, Theorem 8.4).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open LiftOver StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{u}} (An : Over B ⥤ TopCat.{u})

/-- **The triple diagonal** `D ↦ (k ↦ Sing_k (An D_{k,k}))`. -/
def tripleF : (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) ⥤ SSet.{u} :=
  bisimplicialDiag ⋙ (Functor.whiskeringRight _ _ _).obj (An ⋙ TopCat.toSSet) ⋙ bisimplicialDiag

variable {Ω : Type u} [Field Ω] {X : SimplicialObject (Over B)}
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- The lifted bisimplicial objects of the pointed rigid hypercoverings. -/
def hypOverF : SimplicialRigidHypercover Ω (Xs X) ⥤ (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) where
  obj S := liftOver (SimplicialRigidHypercover.bisimplicial S) (hypAug S)
  map f := liftOverMap (SimplicialRigidHypercover.bisimplicialMap f) (bisimplicialMap_hypAug f)
  map_id S := by
    ext n m : 3
    exact congrArg (fun t => (t.app n).app m) (SimplicialRigidHypercover.bisimplicialMap_id S)
  map_comp f g := by
    ext n m : 3
    exact congrArg (fun t => (t.app n).app m) (SimplicialRigidHypercover.bisimplicialMap_comp f g)

/-- The lifted bisimplicial Čech objects of the simplicial rigid covers. -/
def cechOverF : SimplicialRigidCover Ω (Xs X) ⥤ (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) where
  obj U := liftOver (U.arrows ⋙ SimplicialObject.cechNerve) (cechAug U)
  map f := liftOverMap (Functor.whiskerRight (SimplicialRigidCover.arrowsMap f)
    SimplicialObject.cechNerve) (arrowsMap_cechAug f)
  map_id U := by
    ext n m : 3
    change (SimplicialObject.cechNerve.map
      (((SimplicialRigidCover.arrowsFunctor (Ω := Ω) (X := Xs X)).map (𝟙 U)).app n)).app m = 𝟙 _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    ext n m : 3
    change (SimplicialObject.cechNerve.map
      (((SimplicialRigidCover.arrowsFunctor (Ω := Ω) (X := Xs X)).map (f ≫ g)).app n)).app m =
      (SimplicialObject.cechNerve.map
        (((SimplicialRigidCover.arrowsFunctor (Ω := Ω) (X := Xs X)).map f).app n)).app m ≫
      (SimplicialObject.cechNerve.map
        (((SimplicialRigidCover.arrowsFunctor (Ω := Ω) (X := Xs X)).map g).app n)).app m
    rw [Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
    rfl

/-- The lifted comparison map of a hypercovering. -/
def toCechOver (S : SimplicialRigidHypercover Ω (Xs X)) :
    hypOverF.obj S ⟶ cechOverF.obj (SimplicialRigidHypercover.cover₀.obj S) :=
  liftOverMap (SimplicialRigidHypercover.toCechBisimplicial S) (toCechBisimplicial_aug S)

lemma toCechOver_naturality {S S' : SimplicialRigidHypercover Ω (Xs X)} (f : S ⟶ S') :
    hypOverF.map f ≫ toCechOver S' =
      toCechOver S ≫ cechOverF.map (SimplicialRigidHypercover.cover₀.map f) := by
  ext n m : 3
  exact congrArg (fun t => (t.app n).app m)
    (SimplicialRigidHypercover.toCechBisimplicial_naturality f)

variable (Ω X)

/-- **Friedlander's hypercover singular middle object** `S_h(V)_k = Sing_k (An V_{k,k})`. -/
def Sh : SimplicialRigidHypercover Ω (Xs X) ⥤ SSet.{u} := hypOverF ⋙ tripleF An

/-- **The singular Čech middle object** `S_c(U)_k = Sing_k (An C_k(U))`. -/
def Sc : SimplicialRigidCover Ω (Xs X) ⥤ SSet.{u} := cechOverF ⋙ tripleF An

/-- The diagonal of the singular bisimplicial set of `X`, `k ↦ Sing_k (An X_k)`. -/
def singX : SSet.{u} := (tripleF An).obj (constO X)

/-- **The analytic augmentation of the hypercover middle object.** -/
def τh : Sh An Ω X ⟶ (Functor.const _).obj (singX An X) where
  app S := (tripleF An).map (augOver _ (hypAug S))
  naturality S S' f := by
    exact ((tripleF An).map_comp _ _).symm.trans
      ((congrArg (tripleF An).map (liftOverMap_augOver _ _ _ (bisimplicialMap_hypAug f))).trans (Category.comp_id _).symm)

/-- **The augmentation of the singular Čech middle object.** -/
def τc : Sc An Ω X ⟶ (Functor.const _).obj (singX An X) where
  app U := (tripleF An).map (augOver _ (cechAug U))
  naturality U U' f := by
    exact ((tripleF An).map_comp _ _).symm.trans
      ((congrArg (tripleF An).map (liftOverMap_augOver _ _ _ (arrowsMap_cechAug f))).trans (Category.comp_id _).symm)

/-- **The comparison of middle objects** `S_h(V) ⟶ S_c(cover₀ V)`. -/
def μ : Sh An Ω X ⟶ SimplicialRigidHypercover.cover₀ ⋙ Sc An Ω X where
  app S := (tripleF An).map (toCechOver S)
  naturality S S' f := by
    dsimp only [Sh, Sc, Functor.comp_map]
    rw [← Functor.map_comp, ← Functor.map_comp, toCechOver_naturality]

/-- **The comparison of middle objects commutes with the augmentations.** -/
theorem μ_τ : μ An Ω X ≫ Functor.whiskerLeft SimplicialRigidHypercover.cover₀ (τc An Ω X) =
    τh An Ω X := by
  ext S : 2
  exact ((tripleF An).map_comp _ _).symm.trans
    (congrArg (tripleF An).map (liftOverMap_augOver _ _ _ (toCechBisimplicial_aug S)))

/-! ### Component maps -/

variable {An}

/-- The connected component of a point of a scheme. -/
abbrev compOf {Y : Scheme.{u}} (y : Y) : pi0.obj Y := ConnectedComponents.mk y

instance (k : ℕ) : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected

/-- The images of a singular simplex lie in one connected component. -/
lemma compOf_eq {T : TopCat.{u}} {Y : Scheme.{u}} (c : C(T, Y)) {k : ℕ}
    (σ : C(stdSimplex ℝ (Fin (k + 1)), T)) (z z' : stdSimplex ℝ (Fin (k + 1))) :
    compOf (c (σ z)) = compOf (c (σ z')) := by
  change (ConnectedComponents.mk _ : _root_.ConnectedComponents Y) = ConnectedComponents.mk _
  rw [ConnectedComponents.coe_eq_coe']
  exact (isPreconnected_univ.image _ ((c.comp σ).continuous.continuousOn)).subset_connectedComponent
    ⟨z', trivial, rfl⟩ ⟨z, trivial, rfl⟩

/-- The component of a singular simplex. -/
def simplexComp {T : TopCat.{u}} {Y : Scheme.{u}} (c : C(T, Y)) (k : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj T).obj k) : pi0.obj Y :=
  compOf (c ((T.toSSetObjEquiv k) σ (Convexity.StdSimplex.single 0)))

lemma simplexComp_eq {T : TopCat.{u}} {Y : Scheme.{u}} (c : C(T, Y)) (k : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj T).obj k) (z : Convexity.StdSimplex ℝ (Fin (k.unop.len + 1))) :
    simplexComp c k σ = compOf (c ((T.toSSetObjEquiv k) σ z)) := by
  change (ConnectedComponents.mk _ : _root_.ConnectedComponents Y) = ConnectedComponents.mk _
  rw [ConnectedComponents.coe_eq_coe']
  exact (isPreconnected_univ.image _
    ((c.comp ((T.toSSetObjEquiv k) σ)).continuous.continuousOn)).subset_connectedComponent
    ⟨z, trivial, rfl⟩ ⟨_, trivial, rfl⟩

variable (κ : An ⟶ Over.forget B ⋙ Scheme.forgetToTop)

/-- The point map of `κ` at `Y`, as a continuous map to the underlying space. -/
abbrev κc (Y : Over B) : C(An.obj Y, Y.left) := (κ.app Y).hom

lemma κc_natural {Y Y' : Over B} (f : Y ⟶ Y') (t : An.obj Y) :
    κc κ Y' (An.map f t) = f.left (κc κ Y t) := by
  have := congrArg (fun g => (g : An.obj Y ⟶ Scheme.forgetToTop.obj Y'.left).hom t) (κ.naturality f)
  exact this

/-- **The component map on a diagonal**, for a bisimplicial object `D` of `Over B`. -/
def compMap (D : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) :
    (tripleF An).obj D ⟶ (bisimplicialDiag.obj D ⋙ Over.forget B) ⋙ pi0 where
  app k := TypeCat.ofHom (simplexComp (κc κ ((bisimplicialDiag.obj D).obj k)) k)
  naturality {k k'} θ := by
    ext σ
    refine (?_ : _ = compOf (κc κ _ (An.map ((bisimplicialDiag.obj D).map θ)
      ((TopCat.toSSetObjEquiv _ k) σ (Convexity.StdSimplex.map θ.unop (Convexity.StdSimplex.single 0)))))).trans ?_
    · rfl
    rw [κc_natural]
    change _ = (pi0.map ((bisimplicialDiag.obj D).map θ).left)
      (simplexComp (κc κ ((bisimplicialDiag.obj D).obj k)) k σ)
    rw [simplexComp_eq (κc κ ((bisimplicialDiag.obj D).obj k)) k σ
      (Convexity.StdSimplex.map θ.unop (Convexity.StdSimplex.single 0))]
    rfl

lemma compMap_natural {D D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B} (g : D ⟶ D') :
    (tripleF An).map g ≫ compMap κ D' =
      compMap κ D ≫ Functor.whiskerRight (Functor.whiskerRight (bisimplicialDiag.map g)
        (Over.forget B)) pi0 := by
  ext k σ
  change compOf (κc κ _ (An.map ((bisimplicialDiag.map g).app k) _)) = _
  rw [κc_natural]
  rfl

/-- **The component map** `ρ : S_h(V) ⟶ π₀(diag V)` to the rigid hypercover type. -/
def ρh : Sh An Ω X ⟶ SimplicialRigidHypercover.hyperType Ω (Xs X) where
  app S := compMap κ (hypOverF.obj S)
  naturality _ _ f := compMap_natural κ (hypOverF.map f)

/-- **The component map** of the singular Čech middle object to the rigid Čech type. -/
def ρc : Sc An Ω X ⟶ SimplicialRigidCover.rigidCechType Ω (Xs X) where
  app U := compMap κ (cechOverF.obj U)
  naturality _ _ f := compMap_natural κ (cechOverF.map f)

/-- **The comparison of middle objects commutes with the component maps.** -/
theorem μ_ρ : μ An Ω X ≫ Functor.whiskerLeft SimplicialRigidHypercover.cover₀ (ρc Ω X κ) =
    ρh Ω X κ ≫ SimplicialRigidHypercover.toCech Ω (Xs X) := by
  ext S : 2
  exact compMap_natural κ _

end AnalyticMiddle

end StableAdams.EtaleHomotopyType

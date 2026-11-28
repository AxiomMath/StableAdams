module

public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.ProCohomology
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Evaluation
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.TripleDiagonal
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.Isomorphism
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Constant
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bisimplicial component map of a simplicial scheme

Let `X` be a simplicial scheme over `Spec ℂ` with locally noetherian terms and `k` a field. On
`HRRₚ(X_•)` the span `π₀(diag V) ←ρ— S_h(V) —τ→ diag Sing(X^{an})` is the diagonal of a map of
bisimplicial sets `ρBis : (m, k) ↦ Sing_k(V_{m,k}^{an}) ⟶ π₀(V_{m,k})`.

* `diagShIso`, `diagPiIso`, **`ρBis_diag`**: the diagonal of `ρBis` is `ρ`.
* `colIso`, **`ρBis_col`**: column `m` of `ρBis` is the restriction of the component map `ρ` of the
  constant simplicial scheme `X_m`, along `HRRₚ(X_•) ⥤ HRRₚ(X_m) ⥤ HRRₚ(cX_m)`.
* `Φ`, **`Φ_cofinal`**: every rigid hypercovering of `cX_m` is refined by the image of one of `X_•`
  under `HRRₚ(X_•) ⥤ HRRₚ(X_m) ⥤ HRRₚ(cX_m)`.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Simplicial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Diag

namespace Assembly

open AnalyticMiddle LiftOver

section general

variable {B : Scheme.{0}} (An : Over B ⥤ TopCat.{0})

/-- `E ↦ diag (Sing (An E_•))` for a simplicial object `E` of `Over B`. -/
abbrev singDiag : (SimplexCategoryᵒᵖ ⥤ Over B) ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj (An ⋙ TopCat.toSSet) ⋙ bisimplicialDiag

variable (B) in
/-- `E ↦ π₀(E_•)`. -/
abbrev piDiag : (SimplexCategoryᵒᵖ ⥤ Over B) ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj (Over.forget B ⋙ pi0)

variable {An} (κ : An ⟶ Over.forget B ⋙ Scheme.forgetToTop)

/-- The component map `diag Sing (An E_•) ⟶ π₀(E_•)`. -/
def compMap' (E : SimplexCategoryᵒᵖ ⥤ Over B) : (singDiag An).obj E ⟶ (piDiag B).obj E where
  app k := TypeCat.ofHom (simplexComp (κc κ (E.obj k)) k)
  naturality {k k'} θ := by
    ext σ
    refine (?_ : _ = compOf (κc κ _ (An.map (E.map θ)
      ((TopCat.toSSetObjEquiv _ k) σ
        (Convexity.StdSimplex.map θ.unop (Convexity.StdSimplex.single 0)))))).trans ?_
    · rfl
    rw [κc_natural]
    change _ = (pi0.map (E.map θ).left) (simplexComp (κc κ (E.obj k)) k σ)
    rw [simplexComp_eq (κc κ (E.obj k)) k σ
      (Convexity.StdSimplex.map θ.unop (Convexity.StdSimplex.single 0))]
    rfl

lemma compMap'_natural {E E' : SimplexCategoryᵒᵖ ⥤ Over B} (g : E ⟶ E') :
    (singDiag An).map g ≫ compMap' κ E' = compMap' κ E ≫ (piDiag B).map g := by
  ext k σ
  change compOf (κc κ _ (An.map (g.app k) _)) = _
  rw [κc_natural]
  rfl

/-- **The component map**, natural in the simplicial object. -/
def compNT : singDiag An ⟶ piDiag B where
  app := compMap' κ
  naturality _ _ g := compMap'_natural κ g

lemma compMap_eq (D : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) :
    compMap κ D = compMap' κ (bisimplicialDiag.obj D) := rfl

variable {Ω : Type} [Field Ω] {X : SimplicialObject (Over B)}
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

variable (An Ω X) in
/-- **The singular bisimplicial set** `(m, k) ↦ Sing_k (An V_{m,k})`. -/
def shBis : SimplicialRigidHypercover Ω (Xs X) ⥤ Bis :=
  hypOverF ⋙ (Functor.whiskeringRight _ _ _).obj (singDiag An)

variable (Ω X) in
/-- **The component bisimplicial set** `(m, k) ↦ π₀(V_{m,k})`. -/
def piBis : SimplicialRigidHypercover Ω (Xs X) ⥤ Bis :=
  hypOverF ⋙ (Functor.whiskeringRight _ _ _).obj (piDiag B)

variable (Ω X) in
/-- **The bisimplicial component map.** -/
def ρBis : shBis An Ω X ⟶ piBis Ω X :=
  Functor.whiskerLeft hypOverF ((Functor.whiskeringRight _ _ _).map (compNT κ))

variable (An Ω X) in
/-- The diagonal of `shBis` is `S_h`. -/
def diagShIso : shBis An Ω X ⋙ Diag.diagF ≅ Sh An Ω X :=
  NatIso.ofComponents (fun V => NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    refine (Category.comp_id _).trans ((?_ : _ = _).trans (Category.id_comp _).symm)
    change ((TopCat.toSSet.map (An.map (((hypOverF.obj V).map θ).app k))).app k ≫
        (TopCat.toSSet.map (An.map (((hypOverF.obj V).obj k').map θ))).app k) ≫
        (TopCat.toSSet.obj (An.obj (((hypOverF.obj V).obj k').obj k'))).map θ =
      (TopCat.toSSet.map (An.map (((hypOverF.obj V).map θ).app k ≫
        ((hypOverF.obj V).obj k').map θ))).app k ≫
        (TopCat.toSSet.obj (An.obj (((hypOverF.obj V).obj k').obj k'))).map θ
    rw [Functor.map_comp, Functor.map_comp, NatTrans.comp_app]))
    (fun {V V'} f => by
      ext k : 2
      rfl)

variable (Ω X) in
/-- The diagonal of `piBis` is the rigid hypercover type. -/
def diagPiIso : piBis Ω X ⋙ Diag.diagF ≅ SimplicialRigidHypercover.hyperType Ω (Xs X) :=
  NatIso.ofComponents (fun V => NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    refine (Category.comp_id _).trans ((?_ : _ = _).trans (Category.id_comp _).symm)
    change pi0.map (((hypOverF.obj V).map θ).app k).left ≫
        pi0.map (((hypOverF.obj V).obj k').map θ).left =
      pi0.map ((((hypOverF.obj V).map θ).app k).left ≫ (((hypOverF.obj V).obj k').map θ).left)
    rw [Functor.map_comp]))
    (fun {V V'} f => by
      ext k : 2
      rfl)

/-- **The diagonal of `ρBis` is `ρ`.** -/
theorem ρBis_diag : Functor.whiskerRight (ρBis κ Ω X) Diag.diagF ≫ (diagPiIso Ω X).hom =
    (diagShIso An Ω X).hom ≫ ρh Ω X κ := by
  ext V k : 3
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Column `m` of `ρBis` is the component map of the `m`-th rows. -/
theorem ρBis_col {k : Type} [Field k] (m n : ℕ) :
    ConstCoh.ProCohIso k (Functor.whiskerRight (ρBis κ Ω X) (Diag.colF m)) n ↔
      ConstCoh.ProCohIso k (Functor.whiskerLeft (hypOverF (Ω := Ω) (X := X) ⋙
        (evaluation SimplexCategoryᵒᵖ (SimplexCategoryᵒᵖ ⥤ Over B)).obj (op ⦋m⦌)) (compNT κ)) n :=
  Iff.rfl

section columns

variable {Ω : Type} [Field Ω] {X : SimplicialObject (Over B)}
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- The constant simplicial object of `Over B` on `Y`. -/
abbrev cO (Y : Over B) : SimplicialObject (Over B) := (SimplicialObject.const (Over B)).obj Y

instance cO_isLocallyNoetherian (m : ℕ) (n : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((Xs (cO (X.obj (op ⦋m⦌)))).obj n) :=
  inferInstanceAs (IsLocallyNoetherian ((Xs X).obj (op ⦋m⦌)))

variable (Ω X) in
/-- `HRRₚ(X_•) ⥤ HRRₚ(X_m) ⥤ HRRₚ(cX_m)`. -/
abbrev Φ (m : ℕ) :
    SimplicialRigidHypercover Ω (Xs X) ⥤ SimplicialRigidHypercover Ω (Xs (cO (X.obj (op ⦋m⦌)))) :=
  SimplicialRigidHypercover.eval Ω (Xs X) ⦋m⦌ ⋙
    SimplicialRigidHypercover.constFunctor Ω (X.obj (op ⦋m⦌)).left

/-- **Every rigid hypercovering of `cX_m` is refined by the image of one of `X_•`.** -/
lemma Φ_cofinal (m : ℕ) (S : SimplicialRigidHypercover Ω (Xs (cO (X.obj (op ⦋m⦌))))) :
    ∃ V, Nonempty ((Φ Ω X m).obj V ⟶ S) := by
  let S' : SimplicialRigidHypercover Ω (cS (X.obj (op ⦋m⦌)).left) := S
  let R : PointedRigidHypercover Ω ((Xs X).obj (op ⦋m⦌)) := ⟨S'.hc ⦋0⦌, S'.pointed ⦋0⦌⟩
  let V : SimplicialRigidHypercover Ω (Xs X) := SimplicialRigidHypercover.extend ⦋m⦌ R
  let c : ∀ n, V.hc ⦋m⦌ ⟶ S'.hc n := fun n =>
    SimplicialRigidHypercover.extendHom ⦋m⦌ R ≫ SimplicialRigidHypercover.compIsoInv S' n
  exact ⟨V, ⟨⟨c⟩⟩⟩

variable (Ω X) in
/-- **Row `m` of the lifted bisimplicial objects is the lifted diagonal of the constant
hypercovering**. -/
def colIso (m : ℕ) :
    hypOverF (Ω := Ω) (X := X) ⋙
        (evaluation SimplexCategoryᵒᵖ (SimplexCategoryᵒᵖ ⥤ Over B)).obj (op ⦋m⦌) ≅
      Φ Ω X m ⋙ hypOverF ⋙ bisimplicialDiag :=
  NatIso.ofComponents (fun V => NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    ext : 1
    change (((V.hc ⦋m⦌).W.map θ).left ≫ 𝟙 _) = 𝟙 _ ≫ (𝟙 _ ≫ ((V.hc ⦋m⦌).W.map θ).left)
    simp))
    (fun {V V'} f => by
      ext k : 2
      change ((f.c ⦋m⦌).f.app k).left ≫ 𝟙 _ = 𝟙 _ ≫ ((f.c ⦋m⦌).f.app k).left
      simp)

end columns

end general

section artin

variable (k : Type) [Field k] (X : SimplicialObject (Over SpecC))
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- The terms of `X_•` are locally noetherian. -/
lemma term_isLocallyNoetherian (m : ℕ) : IsLocallyNoetherian (X.obj (op ⦋m⦌)).left :=
  inferInstanceAs (IsLocallyNoetherian ((Xs X).obj (op ⦋m⦌)))

attribute [local instance] term_isLocallyNoetherian CategoryTheory.HasExt.standard

end artin

end Assembly

end Diag

end StableAdams.EtaleHomotopyType

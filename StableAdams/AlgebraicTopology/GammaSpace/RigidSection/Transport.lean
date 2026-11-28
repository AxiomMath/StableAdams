module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category

@[expose] public section

/-!
# Pointwise evaluation of maps of Γ-spaces

For a map `f : A ⟶ B` of Γ-spaces, `GammaHom.ap f n K` is the underlying function at `(𝐧, K)`. It
commutes with the simplicial operators (`GammaHom.ap_map`) and with the action of pointed maps
(`GammaHom.ap_act`), preserves base points (`GammaHom.ap_point`) and is compatible with composition
and identities. For an isomorphism `e`, the function of `e.inv` undoes that of `e.hom`
(`GammaHom.inv_hom_apply`).
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-! ### Pointwise facts about maps of Γ-spaces -/

namespace GammaHom

variable {A B C : GammaSpace.{u}}

/-- The underlying map at `(𝐧, K)`. -/
abbrev ap (f : A ⟶ B) (n : ℕ) (K : SimplexCategoryᵒᵖ) : (A.obj.obj (FinPt.of n)).obj K → (B.obj.obj (FinPt.of n)).obj K :=
  ((f.hom.app (FinPt.of n)).app K).toFun

theorem ap_map (f : A ⟶ B) (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : (A.obj.obj (FinPt.of n)).obj K) :
    ap f n L (((A.obj.obj (FinPt.of n)).map θ).toFun x) = ((B.obj.obj (FinPt.of n)).map θ).toFun (ap f n K x) :=
  congrFun (congrArg Pointed.Hom.toFun ((f.hom.app (FinPt.of n)).naturality θ)) x

theorem ap_act (f : A ⟶ B) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ)
    (x : (A.obj.obj (FinPt.of m)).obj K) : ap f n K (A.act d K x) = B.act d K (ap f m K x) :=
  congrFun (congrArg Pointed.Hom.toFun (congrArg (fun t => NatTrans.app t K) (f.hom.naturality d))) x

theorem ap_point (f : A ⟶ B) (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    ap f n K ((A.obj.obj (FinPt.of n)).obj K).point = ((B.obj.obj (FinPt.of n)).obj K).point :=
  ((f.hom.app (FinPt.of n)).app K).map_point

theorem ap_comp (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj (FinPt.of n)).obj K) :
    ap (f ≫ g) n K x = ap g n K (ap f n K x) := rfl

theorem ap_id (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj (FinPt.of n)).obj K) : ap (𝟙 A) n K x = x := rfl

theorem inv_hom_apply (e : A ≅ B) (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj (FinPt.of n)).obj K) :
    ap e.inv n K (ap e.hom n K x) = x :=
  congrFun (congrArg (fun f : A ⟶ A => ap f n K) e.hom_inv_id) x

end GammaHom

open GammaHom

variable (G : GradedGamma.{u}) {E' : GammaSpace.{u}} (e : G.E ≅ E')

variable {G} (X : RigS G)

variable {G' : GradedGamma.{u}} {E'' : GammaSpace.{u}} (e' : G'.E ≅ E'') {Y : RigS G'}

variable {Z' : GammaSpace.{u}} (eZ : X.zeroGamma ≅ Z')

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

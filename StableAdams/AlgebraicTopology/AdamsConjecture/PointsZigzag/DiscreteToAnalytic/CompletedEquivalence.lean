module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.DiscreteComparison
public import Aesop.BuiltinRules
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed Γ-spaces with rigid sections of the points of the `(S, N)` system

Bousfield–Kan `𝔽_p`-completion (`completionFunctor₀ p`) applied to the points of the `(S, N)` system
gives the completed Γ-spaces with rigid sections `rigSObjFC p F` (the `F`-points) and `rigSObjAnC p`
(the analytic singular model), at the vertices `eFC`, `eAnC`. `iotaTopST E` is the structurally
natural family of the topological Teichmüller arrow `ι^{top}`, from the `F̄_q`-points to the
analytic model; it is a composite of structurally natural families (`StructTrans.comp`). `rigVtx` is
a vertex of the `F`-points of every rigid nerve.
-/

universe v

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-! ### Operations on structurally natural families -/

section ops

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B)}
  {hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)}
  {hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)} {hpt : P.BasepointFixed}
  {E0 E0' E0'' : C.FullSubcategory ⥤ SSet.{v}}

/-- Composition of structurally natural families. -/
def StructTrans.comp (α : StructTrans C hD hR hpt E0 E0') (β : StructTrans C hD hR hpt E0' E0'') :
    StructTrans C hD hR hpt E0 E0'' where
  appF J := α.appF J ≫ β.appF J
  appR J S := α.appR J S ≫ β.appR J S
  nat_piece f a := by rw [← Category.assoc, α.nat_piece, Category.assoc, β.nat_piece, Category.assoc]
  nat_rig n I _ _ f := by rw [← Category.assoc, α.nat_rig, Category.assoc, β.nat_rig, Category.assoc]
  nat_ins J R := by rw [← Category.assoc, α.nat_ins, Category.assoc, β.nat_ins, Category.assoc]
  nat_fdRig d I U := by rw [← Category.assoc, α.nat_fdRig, Category.assoc, β.nat_fdRig, Category.assoc]

end ops

/-! ### The completed arrow -/

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p

/-- The vertex of the completed points of the terminal nerve. -/
def eFC (F : Type) [Field F] : ((E0F F ⋙ Cp).obj (termC CT hTT)).obj (op (SimplexCategory.mk 0)) :=
  (StableAdams.ArithmeticFractureSquare.Totalization.completionUnit₀ p _).app _ (eF F)

/-- The vertex of the completed analytic singular complex of the terminal nerve. -/
def eAnC : ((E0an ⋙ Cp).obj (termC CT hTT)).obj (op (SimplexCategory.mk 0)) :=
  (StableAdams.ArithmeticFractureSquare.Totalization.completionUnit₀ p _).app _ eAn

/-- **The completed Γ-space with rigid sections of the `F`-points.** -/
abbrev rigSObjFC (F : Type) [Field F] : RigSObj.{0} :=
  ⟨normGraded PZ CT hDT (E0F F ⋙ Cp) hTT (eFC p F),
    normRigS CT hDT (E0F F ⋙ Cp) hTT (eFC p F) hRT (basepointFixed_SN ZB) (constSymm_SN ZB)⟩

/-- **The completed analytic Γ-space with rigid sections.** -/
abbrev rigSObjAnC : RigSObj.{0} :=
  ⟨normGraded PZ CT hDT (E0an ⋙ Cp) hTT (eAnC p),
    normRigS CT hDT (E0an ⋙ Cp) hTT (eAnC p) hRT (basepointFixed_SN ZB) (constSymm_SN ZB)⟩

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- The structurally natural family of `ι^{top}`. -/
def iotaTopST : StructTrans CT hDT hRT (basepointFixed_SN ZB) (E0F (Fqbar q)) E0an :=
  (teichST E).comp (StructTrans.ofNatTrans topNat)

/-! ### A vertex of every rigid nerve -/

/-- The basepoint of the model sphere points. -/
def mxPt (F : Type) [Field F] : (i : ℕ) → (s : SimplexCategoryᵒᵖ) → MX F i s
  | 0, _ => PUnit.unit
  | _ + 1, _ => Sum.inl PUnit.unit

/-- A vertex of the `F`-points of every rigid nerve. -/
def rigVtx (F : Type) [Field F] {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) :
    ((E0F F).obj (rigC PZ CT hRT J S)).obj (op (SimplexCategory.mk 0)) :=
  (rigPtsIso F J S).inv.app (op (SimplexCategory.mk 0)) ((fun _ => mxPt F _ _, 1), Fin.elim0)

variable (hpq : p ≠ q)

include hpq

end StableAdams.ArithmeticFractureSquare.PointNerve

module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.LiftingProperty
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The adjunction `K ⊗ Δ[•] ⊣ Tot`; `Tot` of a Reedy fibration is a Kan fibration

For the compatible-family totalization `StableAdams.ArithmeticFractureSquare.Totalization.Tot` of cosimplicial simplicial
sets, and the Reedy structure `SimplexReedy.reedy` on `Δ`:

* `tensorDeltaFunctor`, `totAdjunction`: the adjunction `K ⊗ Δ[•] ⊣ Tot`, whose hom-equivalence is
  `toTot`;
* `tot_fibration_of_reedyFib`: `Tot` of a Reedy fibration lifts against all horn inclusions, i.e.
  is a Kan fibration (`J.rlp` / `Fibration` in the Kan–Quillen structure).

The Kan claim `tot_kanComplex_of_reedyFib` and the invariance `tot_weakEquivalence_of_reedy` under
objectwise weak equivalences between Reedy fibrant objects are in
`StableAdams/AlgebraicTopology/HomotopyLimit/Tot/LiftingProperty.lean`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCoefficient

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  StableAdams.GammaSpaceHomotopyTheory.Diagonal SSet StableAdams.ArithmeticFractureSquare.Totalization

/-! ### The adjunction `K ⊗ Δ[•] ⊣ Tot` -/

/-- `K ↦ K ⊗ Δ[•]` as a functor `SSet ⥤ CosimplicialObject SSet`. -/
@[simps]
def tensorDeltaFunctor : SSet.{u} ⥤ CosimplicialObject SSet.{u} where
  obj := tensorDelta
  map := tensorDeltaMap
  map_id K := NatTrans.ext (funext fun _ => id_whiskerRight K _)
  map_comp f g := tensorDeltaMap_comp f g

/-- `fromTot ∘ toTot = id`. -/
theorem fromTot_toTot {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}} (φ : tensorDelta K ⟶ Z) :
    fromTot (toTot φ) = φ := by
  ext n k z
  change (φ.app n).app k ((yonedaEquiv.symm z.1).app k (idSimp.{u} k), z.2) = (φ.app n).app k z
  congr 1
  refine Prod.ext ?_ rfl
  change K.map (SSet.stdSimplex.objEquiv.{u} (idSimp.{u} k)).op z.1 = z.1
  simp [idSimp]

/-- The hom-equivalence `(K ⊗ Δ[•] ⟶ Z) ≃ (K ⟶ Tot Z)`. -/
def totHomEquiv (K : SSet.{u}) (Z : CosimplicialObject SSet.{u}) :
    (tensorDelta K ⟶ Z) ≃ (K ⟶ Tot.obj Z) where
  toFun := toTot
  invFun := fromTot
  left_inv := fromTot_toTot
  right_inv := toTot_fromTot

/-- **The adjunction `K ⊗ Δ[•] ⊣ Tot`.** -/
def totAdjunction : tensorDeltaFunctor.{u} ⊣ Tot.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := totHomEquiv
      homEquiv_naturality_left_symm f ψ := fromTot_comp_left f ψ
      homEquiv_naturality_right φ q := (toTot_comp φ q).symm }

@[simp]
lemma totAdjunction_homEquiv (K : SSet.{u}) (Z : CosimplicialObject SSet.{u})
    (φ : tensorDelta K ⟶ Z) : totAdjunction.homEquiv K Z φ = toTot φ := rfl

/-! ### Fibrations -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **`Tot` of a Reedy fibration lifts against every horn inclusion.** -/
theorem tot_hasLiftingProperty_horn_of_reedyFib {Z W : CosimplicialObject SSet.{u}} (q : Z ⟶ W)
    (hq : reedyFib reedy SSet.{u} q) {n : ℕ} (k : Fin (n + 2)) :
    HasLiftingProperty (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (Tot.map q) :=
  hasLiftingProperty_tot _ q (hasLiftingProperty_tensorDelta_horn k q hq)

/-- **`Tot` of a Reedy fibration is a Kan fibration.** -/
theorem tot_fibration_of_reedyFib {Z W : CosimplicialObject SSet.{u}} (q : Z ⟶ W)
    (hq : reedyFib reedy SSet.{u} q) :
    modelCategoryQuillen.J.rlp (Tot.map q) ∧ Fibration (Tot.map q) := by
  have hJ : modelCategoryQuillen.J.rlp (Tot.map q) := by
    intro _ _ i hi
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    exact tot_hasLiftingProperty_horn_of_reedyFib q hq k
  exact ⟨hJ, (modelCategoryQuillen.fibration_iff _).2 hJ⟩

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.Diagonal.reedySSetModelCategory

end StableAdams.ArithmeticFractureSquare.BKCoefficient

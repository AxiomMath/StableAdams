module

public import StableAdams.Topology.Sheaves.DirectImage.StalkwiseVanishing
public import StableAdams.Topology.Sheaves.Leray.ShiftSingular
public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisExactness
public import StableAdams.Topology.Sheaves.Leray.TwoRowSequence
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Leray shift for an arbitrary abelian sheaf

Let `F` be an abelian sheaf on `X` and `f : X ⟶ Y` a continuous map with
`R^{≥2} f_* F = 0` stalkwise (`ExtLocVanish f F (n + 1)` for all `n`). With `P = f_* I^•` the pushed injective
resolution (flasque), `Z¹ = ker(P¹ ⟶ P²)`, `B¹ = coker(f_* F ⟶ P⁰)` and `R¹ = Z¹ / B¹ = R¹ f_* F`:

* **`genShiftEquiv`**: `Ext^{m+1}(ℤ_V, Z¹) ≃+ Ext^{m+2}(ℤ_{f⁻¹V}, F)`;
* `genP`, `genη_d`, `genB`, `genR`, `genBZ`, `genZR`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

open TwoRow

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- The pushed injective resolution `f_* I^•`. -/
abbrev genP : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ :=
  pushCx f (injRes F).cocomplex

lemma genη_d : pushη f (injη F) ≫ (genP.{u} f F).d 0 1 = 0 := pushη_d f (injη F) (injη_d F)

/-- `B¹ = coker(f_* F ⟶ f_* I⁰)`. -/
abbrev genB : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
  TwoRow.bSh.{u, u+1} (genP.{u} f F) (pushη f (injη F))

/-- `R¹ f_* F = Z¹ / B¹`. -/
abbrev genR : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
  TwoRow.rOne.{u, u+1} (genP.{u} f F) (pushη f (injη F)) (genη_d.{u} f F)

/-- `B¹ ⟶ Z¹`. -/
def genBZ : genB f F ⟶ zOne (genP.{u} f F) := TwoRow.bToZ.{u, u+1} (genP.{u} f F) (pushη f (injη F)) (genη_d.{u} f F)

/-- `Z¹ ⟶ R¹`. -/
def genZR : zOne (genP.{u} f F) ⟶ genR f F := cokernel.π (genBZ.{u} f F)

/-- **The Leray shift for an arbitrary abelian sheaf**: if `R^{≥2} f_* F = 0` stalkwise,
`Ext^{m+1}(ℤ_V, ker(f_* I¹ ⟶ f_* I²)) ≃+ Ext^{m+2}(ℤ_{f⁻¹V}, F)`. -/
def genShiftEquiv (hR : ∀ n, ExtLocVanish f F (n + 1)) (V : Opens Y) (m : ℕ) :
    Ext.{u} (freeOpen V) (zOne (genP.{u} f F)) (m + 1) ≃+ Ext.{u} (freeOpen ((Opens.map f).obj V)) F (m + 2) :=
  (flasqueCohEquivExtSucc (shiftCx (genP.{u} f F)) (zOneIncl _) (zOneIncl_d _) (mono_zOneIncl _)
      (zOneIncl_exact _) (shiftCx_exact _ fun n => pushCx_exact_of_extLocVanish f (injη F) (injη_d F) (mono_injη F)
        (injη_exact F) (injRes_exact F) (injRes_flasque F) (n + 1) (hR n))
      (fun p => isFlasque_pushCx f (injRes_flasque F) (p + 1)) V m).symm.trans <|
    (cohEquivSecH _ V (m + 1)).trans <|
      (secHShiftEquiv _ V m).trans <|
        (secHPushEquiv f _ V (m + 2)).trans
          (extSecEquiv (injRes_flasque F) (injη F) (injη_d F) (mono_injη F) (injη_exact F) (injRes_exact F)
            _ (m + 1)).symm

end StableAdams.AlgebraicPermutativeCategories.SheafComparison

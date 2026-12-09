module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.PiZero
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeLocalization
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the degree-zero identifications

* `vertexH0_hom_ext`: maps out of `H₀(X; R)` are determined on the classes of vertices;
* **`homology₀Iso_naturality`**: `H₀(f) ≫ homology₀Iso Y = homology₀Iso X ≫ Sigma.map' (mapπ₀ f) 𝟙`;
* `h0_nat`: the topological version, through `zerothHomotopyEquiv` and arbitrary reindexings of
  components (`h0Iso`); `h0T_eq`: `h0T = h0Iso pi0T`.
-/

open CategoryTheory Limits Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom

section
variable {C : Type*} [Category* C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C]
  (R : C) {X Y : SSet.{0}}

theorem vertexH0_hom_ext {Z : C} {φ ψ : X.homology R 0 ⟶ Z}
    (h : ∀ x : X _⦋0⦌, (X.chainComplex R).liftCycles (k := X.ιChainComplex x) 0 (by simp) (by simp) ≫
      (X.chainComplex R).homologyπ 0 ≫ φ =
      (X.chainComplex R).liftCycles (k := X.ιChainComplex x) 0 (by simp) (by simp) ≫
      (X.chainComplex R).homologyπ 0 ≫ ψ) : φ = ψ := by
  rw [← cancel_epi ((X.chainComplex R).homologyπ 0), ← cancel_epi (inv ((X.chainComplex R).iCycles 0))]
  apply SSet.chainComplex_hom_ext
  intro x
  have e : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (k := X.ιChainComplex x) 0 (by simp) (by simp) := by
    rw [← cancel_mono ((X.chainComplex R).iCycles 0)]
    simp
  simpa only [← Category.assoc, e] using h x

theorem homology₀Iso_naturality (f : X ⟶ Y) :
    SSet.homologyMap f R 0 ≫ (Y.homology₀Iso R).hom =
      (X.homology₀Iso R).hom ≫ Sigma.map' (SSet.mapπ₀ f) (fun _ => 𝟙 R) := by
  apply vertexH0_hom_ext
  intro x
  rw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc, Sigma.ι_comp_map',
    SSet.mapπ₀_mk, Category.id_comp]
  simp only [SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  have e : X.ιChainComplex x ≫ (SSet.chainComplexMap f R).f 0 = Y.ιChainComplex (f.app _ x) := by
    simp
  simp only [e, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom]
end

section
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {I J : Type}

/-- `H₀(Sing A) ≅ ∐_I ℤ` along an identification `π₀(A) ≃ I`. -/
noncomputable def h0Iso (eA : ZerothHomotopy A ≃ I) :
    (TopCat.toSSet.obj (TopCat.of A)).homology (ModuleCat.of ℤ ℤ) 0 ≅ ∐ fun _ : I => ModuleCat.of ℤ ℤ :=
  (TopCat.toSSet.obj (TopCat.of A)).homology₀Iso (ModuleCat.of ℤ ℤ) ≪≫
    Sigma.reindex ((TopCat.zerothHomotopyEquiv (X := TopCat.of A)).symm.trans eA)
      (fun _ : I => ModuleCat.of ℤ ℤ)

theorem h0T_eq : h0T = h0Iso pi0T := rfl

/-- **Naturality of `H₀` on components.** -/
theorem h0_nat (eA : ZerothHomotopy A ≃ I) (eB : ZerothHomotopy B ≃ J) (f : C(A, B)) (g : I → J)
    (hg : ∀ a : A, eB (ZerothHomotopy.mk (f a)) = g (eA (ZerothHomotopy.mk a))) :
    hZ 0 f ≫ (h0Iso eB).hom = (h0Iso eA).hom ≫ Sigma.map' g (fun _ => 𝟙 _) := by
  apply vertexH0_hom_ext
  intro x
  simp only [h0Iso, Iso.trans_hom, hZ]
  rw [← Category.assoc (SSet.homologyMap _ _ 0), homology₀Iso_naturality]
  simp only [Category.assoc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc,
    Sigma.ι_comp_map'_assoc, Category.id_comp, SSet.mapπ₀_mk]
  refine (Sigma.ι_reindex_hom (ε := (TopCat.zerothHomotopyEquiv (X := TopCat.of B)).symm.trans eB)
    (f := fun _ : J => ModuleCat.of ℤ ℤ) _).trans ?_
  have h2 := Sigma.ι_reindex_hom (ε := (TopCat.zerothHomotopyEquiv (X := TopCat.of A)).symm.trans eA)
    (f := fun _ : I => ModuleCat.of ℤ ℤ) (SSet.π₀.mk x)
  rw [← Category.assoc, show Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) (SSet.π₀.mk x) ≫
      (Sigma.reindex ((TopCat.zerothHomotopyEquiv (X := TopCat.of A)).symm.trans eA)
        (fun _ : I => ModuleCat.of ℤ ℤ)).hom = _ from h2, Sigma.ι_comp_map', Category.id_comp]
  congr 1
  simp only [Equiv.trans_apply]
  exact hg _
end

end StableAdams.ConnectiveComplexKTheory.KGeom

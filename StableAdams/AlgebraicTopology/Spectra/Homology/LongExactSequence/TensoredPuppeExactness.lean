module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeSequence
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtCone
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Exactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Proof of `CofiberExactH`; the actual homology long exact sequence, unconditionally

* `susp_square`, **`suspH_natural`**: the actual identification `suspH : [ΣA] ≅ L ⊗ [A]` (right interval suspension,
  `− ⊗ F₀S¹`, `μ⁻¹`, the braiding to the left) is natural;
* `bdry_cofBdry`: `bdry q (cofBdry h) = bdry q (suspH A).hom ∘ [attachedCollapse h]_*`;
* **`cofiberExactH`**: `CofBdry.CofiberExactH` holds — its three clauses are `cofiberExactH_target`, `cofiberExactH_cone` and `cofiberExactH_source`;
* **`les_exact_target'`**, **`les_exact_cone'`**, **`les_exact_source'`**: the exactness of the actual
  homology long exact sequence with the literal `Qf`, `incl` and `hcofBdry`, without hypothesis.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone

theorem susp_square {A A' : CofSp} (f : A.obj ⟶ A'.obj) :
    cofHom (X := SA A) (Y := SA A') (suspMap f) ≫ (cofIso (suspSphIso A')).hom =
      (cofIso (suspSphIso A)).hom ≫ cofHom (X := A) (Y := A') f ▷ Fc 0 (sphK 1 (𝟙_ PointedSSet.{0})) := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  simp only [ObjectProperty.ι_map]
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, whiskerRight_hom,
    cofIso_hom, cofIso_hom, Hom.cofHom_hom, Hom.cofHom_hom, Hom.cofHom_hom, Hom.cofHom_hom]
  unfold suspSphIso
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [reassoc_of% suspTensorIso_natural]
  simp only [Category.assoc]
  exact congrArg (CategoryStruct.comp _) (whisker_exchange _ _).symm

/-- **Naturality of `suspH`.** -/
theorem suspH_natural {A A' : CofSp} (f : A.obj ⟶ A'.obj) :
    cofibrantToMonoidalHo.map (cofHom (X := SA A) (Y := SA A') (suspMap f)) ≫ (suspH A').hom =
      (suspH A).hom ≫ hoD.L ◁ cofibrantToMonoidalHo.map (cofHom (X := A) (Y := A') f) := by
  have sq := congrArg cofibrantToMonoidalHo.map (susp_square f)
  simp only [Functor.map_comp] at sq
  have hμ := Hom.μI_natural (cofHom (X := A) (Y := A') f) (𝟙 (Fc 0 (sphK 1 (𝟙_ PointedSSet.{0}))))
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at hμ
  unfold suspH
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% sq]
  congr 1
  rw [← BraidedCategory.braiding_naturality_left, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq]
  exact ((Iso.eq_inv_comp _).2 hμ.symm).trans (Category.assoc _ _ _).symm

theorem bdry_cofBdry {A B : CofSp} (h : A.obj ⟶ B.obj) (q : ℤ) :
    bdry q (cofBdry h) = fun z => bdry q (suspH A).hom
      (pmap (q + 1) (cofibrantToMonoidalHo.map (cofHom (X := cofC h) (Y := SA A)
        (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h))) z) := by
  funext z
  exact bdry_pre q _ _ z

theorem bdry_suspH_bij (q : ℤ) (A : CofSp) : Function.Bijective (bdry q (suspH A).hom) := by
  have h : bdry q (suspH A).hom = σinv q (ob A) ∘ pmap (q + 1) (suspH A).hom := rfl
  rw [h]
  exact (σinv_bijective q (ob A)).comp (pmap_iso_bijective (q + 1) (suspH A))

theorem bdry_zero (q : ℤ) {Z X : H} (δ : Z ⟶ hoD.L ⊗ X) : bdry q δ 0 = 0 := by
  unfold bdry
  rw [map_zero, σinv_zero]

/-- **The second clause of `CofiberExactH`.** -/
theorem cofiberExactH_cone (A B : CofSp) (h : A.obj ⟶ B.obj) (q : ℤ) :
    Function.Exact (pmap (q + 1) (cofibrantToMonoidalHo.map (baseC h))) (bdry q (cofBdry h)) := by
  rw [bdry_cofBdry]
  refine LesTarget.exact_postcomp (bdry q (suspH A).hom) (bdry_suspH_bij q A).1 (bdry_zero q _) ?_
  refine exact_transfer' (Φ0 (q + 1) B) (Φ0 (q + 1) (cofC h)) (Φ0 (q + 1) (SA A)) (Φ0 _ B).surjective
    (Φ0 _ _).bijective (Φ0 _ _).injective (map_zero _) (fun x => ?_) (fun y => ?_)
    (LesCone.sym_cone A.property B.property h (q + 1))
  · rw [Φ0_natural]
    rfl
  · rw [Φ0_natural]
    rfl

/-- **The third clause of `CofiberExactH`.** -/
theorem cofiberExactH_source (A B : CofSp) (h : A.obj ⟶ B.obj) (q : ℤ) :
    Function.Exact (bdry q (cofBdry h)) (pmap q (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h))) := by
  rw [bdry_cofBdry]
  have e0 : Function.Exact (pmap (q + 1) (cofibrantToMonoidalHo.map (cofHom (X := cofC h) (Y := SA A)
      (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h))))
      (pmap (q + 1) (cofibrantToMonoidalHo.map (cofHom (X := SA A) (Y := SA B) (suspMap h)))) := by
    refine exact_transfer' (Φ0 (q + 1) (cofC h)) (Φ0 (q + 1) (SA A)) (Φ0 (q + 1) (SA B)) (Φ0 _ _).surjective
      (Φ0 _ _).bijective (Φ0 _ _).injective (map_zero _) (fun x => ?_) (fun y => ?_)
      (LesCone.sym_susp A.property B.property h (q + 1))
    · rw [Φ0_natural]
      rfl
    · rw [Φ0_natural]
      rfl
  refine exact_transfer id (bdry q (suspH A).hom) (bdry q (suspH B).hom) Function.surjective_id
    (bdry_suspH_bij q A) (bdry_suspH_bij q B).1 (bdry_zero q _) (fun x => rfl) (fun y => ?_) e0
  rw [← bdry_natural, ← suspH_natural, bdry_pre]

/-- **`CofiberExactH` holds.** -/
theorem cofiberExactH : CofiberExactH := fun A B h q =>
  ⟨LesTarget.cofiberExactH_target A B h q, cofiberExactH_cone A B h q, cofiberExactH_source A B h q⟩

variable (K : SymmetricSpectrum) [MonObj K]

/-- **Exactness at `H_i(QE'; K)`**, unconditionally. -/
theorem les_exact_target' (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (Hom.hmapAdd K i (cofRep.map f)) (Hom.hmapAdd K i (incl f)) :=
  les_exact_target K cofiberExactH i f

/-- **Exactness at `H_{i+1}(C(Qf); K)`**, unconditionally. -/
theorem les_exact_cone' (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (Hom.hmapAdd K (i + 1) (incl f)) (hcofBdry K i f) :=
  les_exact_cone K cofiberExactH i f

/-- **Exactness at `H_i(E; K)`**, unconditionally. -/
theorem les_exact_source' (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Function.Exact (hcofBdry K i f) (Hom.hmapAdd K i f) :=
  les_exact_source K cofiberExactH i f

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

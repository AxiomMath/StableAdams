module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.CellAttachment
public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CWRelativeHomology
public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.SequentialUnion
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Properties
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit `η_X : X → L_S X` is an `R`-homology isomorphism

Coefficients: `R = S⁻¹ℤ` (`LocalizationCalculus.R S`), in universe `u` as `ULift R`
(the convention of `StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison`, where this is used), with
Mathlib's singular homology `singularHomologyFunctor`.

1. Every generator pair `(B_j, A_j)` has vanishing relative `R`-homology: its relative cellular
   complex is acyclic over `R` (`sphere_degree_generator_properties`), relative cellular homology
   is relative singular homology (`SphereDegreeGen.jCellularHomologyIso`), so `j` is an
   `R`-homology isomorphism in `Type` (`isIso_homologyMap_jMap_zero`); the coefficient change
   `R ↦ ULift R` and the universe change `A_j ↦ ULift A_j` preserve this
   (`isIso_homologyMap_jU`), so the lifted pairs have vanishing relative homology.
2. The relative homology of a stage attachment is the direct sum of those of the attached pairs
   (`AttachRelHom.isColimit_attach`), hence zero; the pair sequence makes each stage inclusion
   an `R`-homology isomorphism (`isIso_homologyMap_stageIncl`).
3. Compact simplices factor through stages, so the homology of `L_S X` is the colimit of the
   stage homologies (`SeqUnion.singular_chains_sequential_union`, sequences of attachment steps);
   a colimit of isomorphisms makes `η_X` an isomorphism (`isIso_homology_eta`).
-/

open CategoryTheory Limits Topology AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalization

/-- `R = S⁻¹ℤ` in universe `u`. -/
abbrev RU (S : Submonoid ℤ) : Type u := ULift.{u} (LocalizationCalculus.R S)

/-- The coefficient module `R` in universe `u`. -/
abbrev RUmod (S : Submonoid ℤ) : ModuleCat.{u} (RU.{u} S) := ModuleCat.of (RU.{u} S) (RU.{u} S)

/-! ### The generators are `R`-homology isomorphisms -/

section Generators

variable (S : Submonoid ℤ)

attribute [local instance] SphereDegreeGen.jCW in
/-- **In `Type`, every generator `j : A_j → B_j` is an `R`-homology isomorphism.** -/
theorem isIso_homologyMap_jMap_zero (j : JIdx S) (q : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (J.{u} S j)))
      (ModuleCat.of (LocalizationCalculus.R S) (LocalizationCalculus.R S)) q) := by
  have hz : ∀ m, IsZero ((TauCeti.complexBasePair
      (Set.univ : Set (TopCat.of (jTarget.{u} (j.s : ℤ) j.n j.k)))).singularHomology
        (ModuleCat.of (LocalizationCalculus.R S) (LocalizationCalculus.R S)) m) := fun m =>
    ((SphereDegreeGen.sphere_degree_generator_properties.{u, u, u} S).2.2.1 j m).of_iso
      (SphereDegreeGen.jCellularHomologyIso.{u} (j.s : ℤ) j.n j.k _ m).symm
  rw [TauCeti.complexBasePair_eq_ofInclusion] at hz
  have hincl := isIso_homologyMap_of_isZero _ _ hz q
  have hemb : IsEmbedding (J.{u} S j) :=
    (SphereDegreeGen.generator_cofibration.{u, 0} S j).1.isEmbedding
  let D : Set (TopCat.of (jTarget.{u} (j.s : ℤ) j.n j.k)) :=
    Set.range ⇑(ConcreteCategory.hom (TopCat.ofHom (jMap.{u} (j.s : ℤ) j.n j.k)))
  let ι' : TopCat.of D ⟶ TopCat.of (Set.univ : Set (TopCat.of (jTarget.{u} (j.s : ℤ) j.n j.k))) :=
    TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ D))
  have hι : IsIso (SSet.homologyMap (TopCat.toSSet.map ι')
      (ModuleCat.of (LocalizationCalculus.R S) (LocalizationCalculus.R S)) q) := hincl
  let e₁ : TopCat.of (JIdx.A.{u} j) ≅ TopCat.of D := TopCat.isoOfHomeo hemb.toHomeomorph
  let e₂ : TopCat.of (Set.univ : Set (TopCat.of (jTarget.{u} (j.s : ℤ) j.n j.k))) ≅
      TopCat.of (JIdx.Bj.{u} j) :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ _)
  have h1 : IsIso (SSet.homologyMap (TopCat.toSSet.map (ι' ≫ e₂.hom))
      (ModuleCat.of (LocalizationCalculus.R S) (LocalizationCalculus.R S)) q) :=
    isIso_homologyMap_comp_iso _ ι' e₂ _ rfl q hι
  exact isIso_homologyMap_iso_comp _ _ e₁ _ (by ext x; rfl) q h1

/-- **In `TopCat.{u}`, every lifted generator `ULift j` is an `R`-homology isomorphism.** -/
theorem isIso_homologyMap_jU (j : JIdx S) (q : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (jU.{u} (j.s : ℤ) j.n j.k)) (RUmod.{u} S) q) :=
  isIso_homologyMap_uliftC.{u} (RUmod.{u} S) (TopCat.ofHom (J.{u} S j)) q
    (isIso_homologyMap_uliftCoeff.{u} (LocalizationCalculus.R S) _ q
      (isIso_homologyMap_jMap_zero.{u} S j q))

end Generators

/-! ### Stage attachments -/

section OneStep

variable (S : Submonoid ℤ) {X : Type u} [TopologicalSpace X] (x₀ : X)

theorem isZero_cellPair (c : CellIdx.{u} S x₀) (q : ℕ) :
    IsZero ((AttachRelHom.cellPair (cellCW.{u} S x₀) c).singularHomology (RUmod.{u} S) q) :=
  isZero_of_isIso_homologyMap (AttachRelHom.cellPair (cellCW.{u} S x₀) c) (RUmod.{u} S)
    (fun q => isIso_homologyMap_jU.{u} S c.1 q) q

/-- **The relative homology of the attachment `(T X, X)` vanishes.** -/
theorem isZero_attachPair (q : ℕ) :
    IsZero ((AttachRelHom.attachPair (cellCW.{u} S x₀) (cellAtt.{u} S x₀)).singularHomology
      (RUmod.{u} S) q) := by
  have hc := AttachRelHom.isColimit_attach (cellCW.{u} S x₀) (cellAtt.{u} S x₀) (RUmod.{u} S) q
  rw [IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun ⟨c⟩ => ?_
  exact (isZero_cellPair.{u} S x₀ c q).eq_of_src _ _

/-- `tHomeo⁻¹`, from the ambient space of the attached pair `(CatAttach, X)` to `T(X)`. -/
def tIso : (AttachRelHom.attachPair (cellCW.{u} S x₀) (cellAtt.{u} S x₀)).fst ≅
    TopCat.of (T.{u} S x₀) :=
  TopCat.isoOfHomeo (X := (AttachRelHom.attachPair (cellCW.{u} S x₀) (cellAtt.{u} S x₀)).fst)
    (Y := TopCat.of (T.{u} S x₀)) (tHomeo.{u} S x₀).symm

/-- **`X → T(X)` is an `R`-homology isomorphism.** -/
theorem isIso_homologyMap_tIncl (q : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (tIncl.{u} S x₀))) (RUmod.{u} S)
      q) := by
  have h1 := isIso_homologyMap_of_isZero
    (AttachRelHom.attachPair (cellCW.{u} S x₀) (cellAtt.{u} S x₀)) (RUmod.{u} S)
    (isZero_attachPair.{u} S x₀) q
  have hfac : (AttachRelHom.attachPair (cellCW.{u} S x₀) (cellAtt.{u} S x₀)).map ≫
      (tIso.{u} S x₀).hom = TopCat.ofHom (tIncl.{u} S x₀) := by
    ext x
    exact (tHomeo.{u} S x₀).symm_apply_apply (tIncl.{u} S x₀ x)
  exact isIso_homologyMap_comp_iso (RUmod.{u} S) _ (tIso.{u} S x₀) _ hfac q h1

end OneStep

/-! ### The colimit -/

section Colimit

/-- In a sequence of isomorphisms, the zeroth leg of a colimit cocone is an isomorphism. -/
theorem isIso_ι_zero_of_isIso {D : Type*} [Category D] (G : ℕ ⥤ D)
    (hG : ∀ n, IsIso (G.map (homOfLE (Nat.le_succ n)))) {s : Cocone G} (hs : IsColimit s) :
    IsIso (s.ι.app 0) := by
  have hall : ∀ n, IsIso (G.map (homOfLE (Nat.zero_le n))) := by
    intro n
    induction n with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from rfl, G.map_id]
      infer_instance
    | succ n ih =>
      rw [show homOfLE (Nat.zero_le (n + 1)) = homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n)
        from rfl, G.map_comp]
      have := hG n
      infer_instance
  let t : Cocone G :=
    { pt := G.obj 0
      ι :=
        { app := fun n => inv (G.map (homOfLE (Nat.zero_le n)))
          naturality := fun i j hij => by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← G.map_comp]
            rfl } }
  refine ⟨⟨hs.desc t, ?_, ?_⟩⟩
  · rw [hs.fac t 0]
    change inv (G.map (𝟙 0)) = _
    simp
  · refine hs.hom_ext fun n => ?_
    rw [reassoc_of% (hs.fac t n)]
    erw [Category.comp_id]
    change inv (G.map (homOfLE (Nat.zero_le n))) ≫ s.ι.app 0 = s.ι.app n
    rw [IsIso.inv_comp_eq, s.w]

variable (S : Submonoid ℤ) (X : PtSp.{u})

/-- **Each stage inclusion `X_r → X_{r+1}` is an `R`-homology isomorphism.** -/
theorem isIso_homologyMap_stageIncl (r : ℕ) (q : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (stageIncl.{u} S X r)))
      (RUmod.{u} S) q) :=
  isIso_homologyMap_tIncl.{u} S (stageSp.{u} S X r).base q

/-- **`η_X : X → L_S X` induces isomorphisms on singular homology with coefficients in `R`**, in
every degree, for every pointed `X`. -/
theorem isIso_homology_eta (q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} (RU.{u} S)) q).obj (RUmod.{u} S)).map
      (TopCat.ofHom (eta.{u} S X))) := by
  obtain ⟨hc⟩ := ((SeqUnion.singular_chains_sequential_union.{u} (RU.{u} S)).2.2.1
    (Xr.{u} S X) (stageIncl.{u} S X) (isCatAttachStep_stageIncl.{u} S X)).2 q
  refine isIso_ι_zero_of_isIso _ (fun n => ?_) hc
  change IsIso (HomologicalComplex.homologyMap ((SeqUnion.chainsF (RU.{u} S)).map
    ((SeqUnion.seqFunctor (stageIncl.{u} S X)).map (homOfLE (Nat.le_succ n)))) q)
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact isIso_homologyMap_stageIncl.{u} S X n q

end Colimit

end StableAdams.ArithmeticFractureSquare.StrictLocalization

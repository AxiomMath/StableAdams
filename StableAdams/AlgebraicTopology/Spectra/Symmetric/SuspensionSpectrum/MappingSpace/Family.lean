module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Evaluation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialModel
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Restriction
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.TensorAdjointComposition
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.TensorCoherence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.Vertex
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

private abbrev F := freeSpectrum 0
private abbrev L := Lfree 0
private abbrev P := PtSSet.plus

private def optionComparison : plusO ≅ P ⋙ PointedSSet.fromSimplicialPointed :=
  NatIso.ofComponents (fun K =>
    Under.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      ext x
      cases x <;> rfl)) (by
      ext U x
      rfl)) (fun f => by
    apply Under.UnderMorphism.ext
    ext U x
    cases x <;> rfl)

private def suspensionPlusIso : Gp ≅ P ⋙ PointedSSet.fromSimplicialPointed ⋙ F :=
  Functor.isoWhiskerRight (plusIso ≪≫ optionComparison) F

private theorem suspensionPlusIso_naturality {K K' : SSet.{0}} (j : K ⟶ K') :
    Gp.map j ≫ suspensionPlusIso.hom.app K' =
      suspensionPlusIso.hom.app K ≫ F.map (VEnr.plusPMap j) :=
  suspensionPlusIso.hom.naturality j

private def zeroParameter : (𝟙_ SSet.{0}) ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from _

set_option backward.isDefEq.respectTransparency false in
private theorem plusUnitComparison :
    Functor.LaxMonoidal.ε StableAdams.SectionedFibrationClassification.SymSp.plus ≫
      StableAdams.SectionedFibrationClassification.SymSp.plus.map zeroParameter ≫
      plusIso.hom.app Δ[0] ≫ optionComparison.hom.app Δ[0] = VEnr.u0.hom := by
  have unit : Functor.LaxMonoidal.ε StableAdams.SectionedFibrationClassification.SymSp.plus ≫
      plusIso.hom.app (𝟙_ SSet.{0}) = εOhom := by
    rw [Functor.Monoidal.transport_ε plusIso.symm]
    change (Functor.LaxMonoidal.ε plusO ≫ plusIso.inv.app (𝟙_ SSet.{0})) ≫
      plusIso.hom.app (𝟙_ SSet.{0}) = _
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  rw [← Category.assoc (StableAdams.SectionedFibrationClassification.SymSp.plus.map zeroParameter),
    plusIso.hom.naturality zeroParameter, ← Category.assoc, ← Category.assoc, unit]
  apply Under.UnderMorphism.ext
  ext U x
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex x with h | h
  · rw [h]
    exact (PointedSSet.app_point _ U).trans (PointedSSet.app_point _ U).symm
  · rw [h]
    change (optionComparison.hom.app Δ[0]).right.app U
      ((plusO.map zeroParameter).right.app U (εOhom.right.app U (PointedSSet.tensorUnitSimplex U))) = _
    rw [εOhom_tus]
    exact congrArg some (VEnr.v0_eq U (zeroParameter.app U PUnit.unit))

private theorem suspensionPlusIso_unit :
    (Functor.Monoidal.εIso Gp).hom ≫ Gp.map zeroParameter ≫ suspensionPlusIso.hom.app Δ[0] =
      VEnr.e₀.hom := by
  change (Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε StableAdams.SectionedFibrationClassification.SymSp.plus)) ≫
      F.map (StableAdams.SectionedFibrationClassification.SymSp.plus.map zeroParameter) ≫
        F.map (plusIso.hom.app Δ[0] ≫ optionComparison.hom.app Δ[0]) =
      freeZeroUnitIso.inv ≫ F.map VEnr.u0.hom
  rw [freeZero_ε, Category.assoc, ← F.map_comp, ← F.map_comp, plusUnitComparison]

private theorem braid_parameter {K K' : SSet.{0}} (j : K ⟶ K') (A : PtSSet.{0}) :
    PtSSet.smashMap (𝟙 A) (P.map j) ≫ PtSSet.braidHom A (P.obj K') =
      PtSSet.braidHom A (P.obj K) ≫ PtSSet.smashMap (P.map j) (𝟙 A) :=
  NatTrans.ext (funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl)

private theorem braid_source (K : SSet.{0}) {A A' : PtSSet.{0}} (a : A' ⟶ A) :
    PtSSet.smashMap a (𝟙 (P.obj K)) ≫ PtSSet.braidHom A (P.obj K) =
      PtSSet.braidHom A' (P.obj K) ≫ PtSSet.smashMap (𝟙 (P.obj K)) a :=
  NatTrans.ext (funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl)

private def suspendedTensorFamily {K : SSet.{0}} {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) : (tensU.obj (L.obj A)).obj K ⟶ L.obj B :=
  (L.obj A ◁ suspensionPlusIso.hom.app K) ≫
    (VEnr.kap 0 A K).hom ≫ L.map (PtSSet.braidHom A (P.obj K) ≫ f)

/-- A native pointed family gives a family in the actual symmetric
suspension-spectrum mapping object. -/
def nativeSpectrumFamily {K : SSet.{0}} {A B : PtSSet.{0}} (f : PtSSet.smash (P.obj K) A ⟶ B) :
    K ⟶ SimplicialCategory.sHom (L.obj A) (L.obj B) :=
  adjS.homEquiv (X₂ := K) (suspendedTensorFamily f)

private theorem homEquiv_heq {X X' Y : SymmetricSpectrum} {K : SSet.{0}}
    {m : (tensU.obj X).obj K ⟶ Y} {m' : (tensU.obj X').obj K ⟶ Y} (hm : HEq m m')
    (h : X = X' := by rfl) :
    HEq (adjS.homEquiv (X₁ := X) (X₂ := K) (X₃ := Y) m)
      (adjS.homEquiv (X₁ := X') (X₂ := K) (X₃ := Y) m') := by
  obtain rfl : X = X' := h
  cases hm; rfl

private theorem nativeSpectrumFamily_eq {K : SSet.{0}} {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) :
    nativeSpectrumFamily f = adjS.homEquiv (X₂ := K) (suspendedTensorFamily f) :=
  eq_of_heq ((heq_of_eq (nativeSpectrumFamily.eq_1 f)).trans (homEquiv_heq HEq.rfl))

private theorem homEquiv_whiskerLeft {X Y : SymmetricSpectrum} {K K' : SSet.{0}} (j : K ⟶ K')
    (g : (tensU.obj X).obj K' ⟶ Y) :
    adjS.homEquiv (X₂ := K) ((X ◁ Gp.map j) ≫ g) = j ≫ adjS.homEquiv (X₂ := K') g :=
  adjS.homEquiv_naturality_two j g

private theorem homEquiv_whiskerRight {X X' Y : SymmetricSpectrum} {K : SSet.{0}} (a : X' ⟶ X)
    (g : (tensU.obj X).obj K ⟶ Y) :
    adjS.homEquiv (X₂ := K) ((a ▷ Gp.obj K) ≫ g) =
      adjS.homEquiv (X₂ := K) g ≫
        ((SimplicialCategory.sHomFunctor SymmetricSpectrum).map a.op).app Y :=
  adjS.homEquiv_naturality_one a g

set_option backward.isDefEq.respectTransparency false in
private theorem suspendedTensorFamily_parameter {K K' : SSet.{0}} {A B : PtSSet.{0}} (j : K ⟶ K')
    (f : PtSSet.smash (P.obj K') A ⟶ B) :
    (L.obj A ◁ Gp.map j) ≫ suspendedTensorFamily f =
      suspendedTensorFamily (PtSSet.smashMap (P.map j) (𝟙 A) ≫ f) := by
  have left : (L.obj A ◁ Gp.map j) ≫ (L.obj A ◁ suspensionPlusIso.hom.app K') =
      (L.obj A ◁ suspensionPlusIso.hom.app K) ≫ (L.obj A ◁ F.map (VEnr.plusPMap j)) := by
    rw [← whiskerLeft_comp, suspensionPlusIso_naturality, whiskerLeft_comp]
  have middle : (L.obj A ◁ F.map (VEnr.plusPMap j)) ≫ (VEnr.kap 0 A K').hom =
      (VEnr.kap 0 A K).hom ≫ L.map (PtSSet.smashMap (𝟙 A) (P.map j)) :=
    VEnr.kap_natural_right 0 A j
  have inner : (L.map (PtSSet.smashMap (𝟙 A) (P.map j))) ≫
      L.map (PtSSet.braidHom A (P.obj K') ≫ f) =
      L.map (PtSSet.braidHom A (P.obj K) ≫ PtSSet.smashMap (P.map j) (𝟙 A) ≫ f) :=
    (L.map_comp _ _).symm.trans (congrArg L.map ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (braid_parameter j A)).trans (Category.assoc _ _ _))))
  unfold suspendedTensorFamily
  rw [← Category.assoc, left]
  simp only [Category.assoc]
  apply congrArg ((L.obj A ◁ suspensionPlusIso.hom.app K) ≫ ·)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ L.map (PtSSet.braidHom A (P.obj K') ≫ f)) middle).trans
      ((Category.assoc _ _ _).trans (congrArg ((VEnr.kap 0 A K).hom ≫ ·) inner)))

theorem nativeSpectrumFamily_parameter {K K' : SSet.{0}} {A B : PtSSet.{0}} (j : K ⟶ K')
    (f : PtSSet.smash (P.obj K') A ⟶ B) :
    j ≫ nativeSpectrumFamily f = nativeSpectrumFamily (PtSSet.smashMap (P.map j) (𝟙 A) ≫ f) := by
  rw [nativeSpectrumFamily_eq, nativeSpectrumFamily_eq, ← suspendedTensorFamily_parameter j f]
  exact (homEquiv_whiskerLeft j (suspendedTensorFamily f)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem suspendedTensorFamily_source {K : SSet.{0}} {A A' B : PtSSet.{0}} (a : A' ⟶ A)
    (f : PtSSet.smash (P.obj K) A ⟶ B) :
    (L.map a ▷ Gp.obj K) ≫ suspendedTensorFamily f =
      suspendedTensorFamily (PtSSet.smashMap (𝟙 (P.obj K)) a ≫ f) := by
  have middle : (L.map a ▷ (P ⋙ PointedSSet.fromSimplicialPointed ⋙ F).obj K) ≫
      (VEnr.kap 0 A K).hom = (VEnr.kap 0 A' K).hom ≫ L.map (PtSSet.smashMap a (𝟙 (P.obj K))) :=
    VEnr.kap_natural_left 0 a K
  have inner : (L.map (PtSSet.smashMap a (𝟙 (P.obj K)))) ≫
      L.map (PtSSet.braidHom A (P.obj K) ≫ f) =
      L.map (PtSSet.braidHom A' (P.obj K) ≫ PtSSet.smashMap (𝟙 (P.obj K)) a ≫ f) :=
    (L.map_comp _ _).symm.trans (congrArg L.map ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (braid_source K a)).trans (Category.assoc _ _ _))))
  unfold suspendedTensorFamily
  rw [← Category.assoc, ← whisker_exchange]
  simp only [Category.assoc]
  apply congrArg ((L.obj A' ◁ suspensionPlusIso.hom.app K) ≫ ·)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ L.map (PtSSet.braidHom A (P.obj K) ≫ f)) middle).trans
      ((Category.assoc _ _ _).trans (congrArg ((VEnr.kap 0 A' K).hom ≫ ·) inner)))

/-- Precomposing the pointed inputs transports to precomposition in the
actual spectrum enrichment. -/
theorem nativeSpectrumFamily_source {K : SSet.{0}} {A A' B : PtSSet.{0}} (a : A' ⟶ A)
    (f : PtSSet.smash (P.obj K) A ⟶ B) :
    nativeSpectrumFamily f ≫
        ((SimplicialCategory.sHomFunctor SymmetricSpectrum).map (L.map a).op).app (L.obj B) =
      nativeSpectrumFamily (PtSSet.smashMap (𝟙 (P.obj K)) a ≫ f) := by
  rw [nativeSpectrumFamily_eq, nativeSpectrumFamily_eq, ← suspendedTensorFamily_source a f]
  exact (homEquiv_whiskerRight (L.map a) (suspendedTensorFamily f)).symm

private theorem spectrumTensorAdjoint_comp {K J : SSet.{0}} {A B C : SymmetricSpectrum}
    (a : (tensU.obj A).obj K ⟶ B) (b : (tensU.obj B).obj J ⟶ C) :
    adjS.homEquiv (X₂ := K ⊗ J) ((tensAssoc A K J).hom ≫
      (tensU.map a).app J ≫ b) =
      (adjS.homEquiv (X₂ := K) a ⊗ₘ adjS.homEquiv (X₂ := J) b) ≫
        eComp SSet.{0} A B C := by
  let E (U V : SymmetricSpectrum) (R : SSet.{0}) :
      ((tensU.obj U).obj R ⟶ V) ≃ (R ⟶ sHom U V) :=
    adjS.homEquiv (X₁ := U) (X₂ := R) (X₃ := V)
  have h := StableAdams.SymmetricMonoidalLocalization.CentralDiagrams.tensorAdjointComposition tensU E tensAssoc
    (fun {_ _} V R k f => adjS.homEquiv_naturality_one (X₂ := R) (X₃ := V) k f)
    (fun U {_ _} R k f => adjS.homEquiv_naturality_three (X₁ := U) (X₂ := R) k f)
    symAssoc_compat (E A B K a) (E B C J b)
  rw [(E A B K).symm_apply_apply a, (E B C J).symm_apply_apply b] at h
  exact h

/-- Composition of two native spectral families is the adjoint of their
successive tensor actions. -/
theorem nativeSpectrumFamily_tensorComp {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    adjS.homEquiv (X₂ := K ⊗ J)
      ((tensAssoc (L.obj A) K J).hom ≫
        (tensU.map (suspendedTensorFamily f)).app J ≫ suspendedTensorFamily g) =
      (nativeSpectrumFamily f ⊗ₘ nativeSpectrumFamily g) ≫
        eComp SSet.{0} (L.obj A) (L.obj B) (L.obj C) := by
  rw [nativeSpectrumFamily_eq, nativeSpectrumFamily_eq]
  exact spectrumTensorAdjoint_comp (suspendedTensorFamily f) (suspendedTensorFamily g)

set_option backward.isDefEq.respectTransparency false in
private theorem suspendedTensorFamily_zero {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj (Δ[0] : SSet.{0})) A ⟶ B) :
    (L.obj A ◁ Gp.map zeroParameter) ≫ suspendedTensorFamily f =
      (tensUnit (L.obj A)).hom ≫ L.map (VEnr.tA A ≫ PtSSet.braidHom A (P.obj Δ[0]) ≫ f) := by
  apply (cancel_epi (tensUnit (L.obj A)).inv).mp
  rw [Iso.inv_hom_id_assoc]
  change ((ρ_ (L.obj A)).inv ≫ (L.obj A ◁ (Functor.Monoidal.εIso Gp).hom)) ≫
    (L.obj A ◁ Gp.map zeroParameter) ≫
    (L.obj A ◁ suspensionPlusIso.hom.app Δ[0]) ≫ (VEnr.kap 0 A Δ[0]).hom ≫
    L.map (PtSSet.braidHom A (P.obj Δ[0]) ≫ f) = _
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, suspensionPlusIso_unit]
  have cap : (ρ_ (L.obj A)).inv ≫ (L.obj A ◁ VEnr.e₀.hom) ≫ (VEnr.kap 0 A Δ[0]).hom =
      L.map (VEnr.tA A) := by
    have capUnit : L.map (VEnr.tA A) ≫ (VEnr.kap 0 A Δ[0]).inv =
        (ρ_ (L.obj A)).inv ≫ (L.obj A ◁ VEnr.e₀.hom) := VEnr.kap_unit 0 A
    rw [← Category.assoc, ← capUnit, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg ((ρ_ (L.obj A)).inv ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ L.map (PtSSet.braidHom A (P.obj Δ[0]) ≫ f)) cap).trans
        ((L.map_comp _ _).symm)))

private theorem nativeSpectrumFamily_zero {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj (Δ[0] : SSet.{0})) A ⟶ B) :
    zeroParameter ≫ nativeSpectrumFamily f =
      eHomEquiv SSet.{0} (L.map (VEnr.tA A ≫ PtSSet.braidHom A (P.obj Δ[0]) ≫ f)) := by
  rw [nativeSpectrumFamily_eq]
  exact (homEquiv_whiskerLeft zeroParameter (suspendedTensorFamily f)).symm.trans
    ((congrArg (adjS.homEquiv (X₂ := 𝟙_ SSet.{0})) (suspendedTensorFamily_zero f)).trans
      (symUnit_compat _ _ _))

/-- The actual cotensor evaluation family after applying the native
suspension-spectrum functor. -/
def nativeSpectrumCotensorEvaluation (K : SSet.{0}) (A : PtSSet.{0}) :
    K ⟶ SimplicialCategory.sHom (L.obj (ptCotensor K A)) (L.obj A) :=
  nativeSpectrumFamily (cotensorEvaluationFamily K A)

/-- The vertex of the enriched evaluation family is the actual suspension
spectrum of evaluation at that parameter vertex. -/
theorem nativeSpectrumCotensorEvaluation_vertex {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) (A : PtSSet.{0}) :
    (zeroParameter ≫ SSet.stdSimplex.map v) ≫ nativeSpectrumCotensorEvaluation Δ[n] A =
      eHomEquiv SSet.{0} (L.map (cotensorAtVertex v A)) := by
  have h :
      VEnr.tA (ptCotensor (Δ[n] : SSet.{0}) A) ≫
        PtSSet.braidHom (ptCotensor (Δ[n] : SSet.{0}) A) (P.obj Δ[0]) ≫
        (PtSSet.smashMap (P.map (SSet.stdSimplex.map v)) (𝟙 _) ≫ cotensorEvaluationFamily Δ[n] A) =
      cotensorAtVertex v A := by
    apply NatTrans.ext
    funext U
    exact Pointed.Hom.ext (funext fun _ => rfl)
  exact (Category.assoc _ _ _).trans ((congrArg (zeroParameter ≫ ·)
    (nativeSpectrumFamily_parameter (SSet.stdSimplex.map v) (cotensorEvaluationFamily Δ[n] A))).trans
    ((nativeSpectrumFamily_zero _).trans (congrArg (fun f => eHomEquiv SSet.{0} (L.map f)) h)))

end StableAdams.EvenPicardSpectrum.MayRectification

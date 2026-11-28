module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SaturatedClass
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.OverPullbackPreservesColimits
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite cofibrant base comparison over a sharp map

Let `J` be a finite
category with degrees `deg : J → ℕ` strictly raised by every non-identity arrow, `A, B : J ⥤ SSet`
with monomorphic latching maps (`SimplicialModelFunctionComplex.directReedy`) and `f : A ⟶ B`. A cocone `α : A ⟶ H`,
`β : B ⟶ T` to a fixed sharp map `q : H ⟶ T` with every object square homotopy cartesian
induces a homotopy cartesian square `colim A → H`, `colim B → T`.

* `pbDiag`: the diagram `j ↦ B_j ×_T H` (base change `TwoSidedGrothendieckInvariance.SharpCore.PB q` of `B` over `T`);
* `mono_latchMap_pbDiag`: its latching maps are monomorphisms (pullback of the monomorphic latching
  maps of `B`, slice-colimit distribution);
* `cmpNat : A ⟶ pbDiag`, objectwise weak (sharpness of `q`);
* `simplicial_finite_cofibrant_base_comparison`: the conclusion, via finite-direct mono-colimit
  weak invariance (`SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_of_finiteDirect`) and the identification of
  `colim (B ×_T H)` with `(colim B) ×_T H`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy

attribute [local instance] KanQuillen.modelCategory

variable {J : Type u} [SmallCategory J] {B : J ⥤ SSet.{u}} {H T : SSet.{u}} (q : H ⟶ T)
  (β : B ⟶ (Functor.const J).obj T)

/-- `B` as a diagram over `T`. -/
noncomputable abbrev overDiag : J ⥤ Over T := Over.lift B β

/-- **The pulled-back diagram** `j ↦ B_j ×_T H`. -/
noncomputable abbrev pbDiag : J ⥤ SSet.{u} := overDiag β ⋙ PB q

/-- The colimit cocone of `B` lifted to `Over T`. -/
noncomputable def overCocone : Cocone (overDiag β) where
  pt := Over.mk (colimit.desc B (Cocone.mk T β))
  ι :=
    { app j := Over.homMk (colimit.ι B j) (colimit.ι_desc _ _)
      naturality j j' g := by
        apply Over.OverMorphism.ext
        change B.map g ≫ colimit.ι B j' = colimit.ι B j ≫ 𝟙 _
        rw [colimit.w, Category.comp_id] }

noncomputable def overCoconeIsColimit : IsColimit (overCocone β) :=
  isColimitOfReflects (Over.forget _) (colimit.isColimit B)

/-! ### Latching maps of the pulled-back diagram -/

section Latching

variable {W₁ W₂ : MorphismProperty J} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  (r : ReedyStructure W₁ W₂ ℕ)

lemma latchMap_comp_eq {C D : Type*} [Category C] [Category D]
    [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]
    [HasColimitsOfSize.{u, u} D] [HasLimitsOfSize.{u, u} D] (F : J ⥤ C) (G : C ⥤ D)
    [PreservesColimitsOfSize.{u, u} G] (x : J) :
    latchMap r (F ⋙ G) x = (preservesColimitIso G _).inv ≫ G.map (latchMap r F x) := by
  rw [latchMap, latchMapAt, latchMap, latchMapAt]
  exact (preservesColimitIso_inv_comp_desc (G := G)
    (F := latchDiag r le_rfl ⋙ restr r F (r.deg x)) (latchCoconeAt r F le_rfl)).symm

/-- **The latching maps of `B ×_T H` are monomorphisms.** -/
theorem mono_latchMap_pbDiag (x : J) (hB : Mono (latchMap r B x)) :
    Mono (latchMap r (pbDiag q β) x) := by
  rw [latchMap_comp_eq r (overDiag β) (PB q) x]
  have h1 := latchMap_comp_eq r (overDiag β) (Over.forget T) x
  have hm : Mono ((Over.forget T).map (latchMap r (overDiag β) x)) := by
    have e : (Over.forget T).map (latchMap r (overDiag β) x) =
        (preservesColimitIso (Over.forget T) _).hom ≫ latchMap r (overDiag β ⋙ Over.forget T) x := by
      rw [h1, Iso.hom_inv_id_assoc]
    rw [e]
    have : Mono (latchMap r (overDiag β ⋙ Over.forget T) x) := hB
    exact mono_comp _ _
  have := PB_map_mono' q (latchMap r (overDiag β) x) hm
  exact mono_comp _ _

end Latching

/-! ### The comparison map -/

lemma PB_map_fst {X Y : Over T} (φ : X ⟶ Y) :
    (PB q).map φ ≫ pullback.fst Y.hom q = pullback.fst X.hom q ≫ φ.left :=
  pullback.lift_fst _ _ _

lemma PB_map_snd {X Y : Over T} (φ : X ⟶ Y) :
    (PB q).map φ ≫ pullback.snd Y.hom q = pullback.snd X.hom q :=
  pullback.lift_snd _ _ _

variable {A : J ⥤ SSet.{u}} (f : A ⟶ B) (α : A ⟶ (Functor.const J).obj H)
  (hw : ∀ j, f.app j ≫ β.app j = α.app j ≫ q)

/-- The comparison `A_j ⟶ B_j ×_T H` at one object. -/
noncomputable def cmpApp (j : J) : A.obj j ⟶ pullback ((overDiag β).obj j).hom q :=
  pullback.lift (f := ((overDiag β).obj j).hom) (g := q) (f.app j) (α.app j) (hw j)

lemma cmpApp_fst (j : J) :
    cmpApp q β f α hw j ≫ pullback.fst ((overDiag β).obj j).hom q = f.app j :=
  pullback.lift_fst _ _ _

lemma cmpApp_snd (j : J) :
    cmpApp q β f α hw j ≫ pullback.snd ((overDiag β).obj j).hom q = α.app j :=
  pullback.lift_snd _ _ _

/-- The objectwise comparison `A_j ⟶ B_j ×_T H`. -/
noncomputable def cmpNat : A ⟶ pbDiag q β where
  app j := cmpApp q β f α hw j
  naturality j j' g := by
    apply pullback.hom_ext
    · change (A.map g ≫ cmpApp q β f α hw j') ≫ pullback.fst ((overDiag β).obj j').hom q =
        (cmpApp q β f α hw j ≫ (PB q).map ((overDiag β).map g)) ≫
          pullback.fst ((overDiag β).obj j').hom q
      rw [Category.assoc, Category.assoc, PB_map_fst, cmpApp_fst, ← Category.assoc, cmpApp_fst]
      exact f.naturality g
    · change (A.map g ≫ cmpApp q β f α hw j') ≫ pullback.snd ((overDiag β).obj j').hom q =
        (cmpApp q β f α hw j ≫ (PB q).map ((overDiag β).map g)) ≫
          pullback.snd ((overDiag β).obj j').hom q
      rw [Category.assoc, Category.assoc, PB_map_snd, cmpApp_snd, cmpApp_snd]
      simp

lemma cmpNat_fst (j : J) :
    (cmpNat q β f α hw).app j ≫ pullback.fst ((overDiag β).obj j).hom q = f.app j :=
  pullback.lift_fst _ _ _

lemma cmpNat_snd (j : J) :
    (cmpNat q β f α hw).app j ≫ pullback.snd ((overDiag β).obj j).hom q = α.app j :=
  pullback.lift_snd _ _ _

include hw in
lemma cmpNat_weak (hq : IsSharp q)
    (hsq : ∀ j, IsHomotopyCartesian sSetFact (β.app j) q (f.app j) (α.app j) (hw j)) (j : J) :
    SSetW.IsWeakEquivalence ((cmpNat q β f α hw).app j) := by
  have h := (isHomotopyCartesian_iff_of_isSharp _ _ _ _ _ hq).1 (hsq j)
  change weakEquivalences SSet.{u} (pullback.lift (f := q) (g := ((overDiag β).obj j).hom)
    (α.app j) (f.app j) (hw j).symm) at h
  have e : (cmpNat q β f α hw).app j =
      pullback.lift (f := q) (g := ((overDiag β).obj j).hom) (α.app j) (f.app j) (hw j).symm ≫
        (pullbackSymmetry q ((overDiag β).obj j).hom).hom := by
    apply pullback.hom_ext
    · rw [cmpNat_fst, Category.assoc, pullbackSymmetry_hom_comp_fst]
      exact (pullback.lift_snd _ _ _).symm
    · rw [cmpNat_snd, Category.assoc, pullbackSymmetry_hom_comp_snd]
      exact (pullback.lift_fst _ _ _).symm
  rw [e]
  exact (weakEquivalences SSet.{u}).comp_mem _ _ h ((weakEquivalences SSet.{u}).of_isIso _)

/-- The identification `colim (B ×_T H) ≅ (colim B) ×_T H`. -/
noncomputable def pbColimIso :
    colimit (pbDiag q β) ≅ (PB q).obj (overCocone β).pt :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (isColimitOfPreserves (PB q) (overCoconeIsColimit β))

lemma ι_pbColimIso (j : J) :
    colimit.ι (pbDiag q β) j ≫ (pbColimIso q β).hom = (PB q).map ((overCocone β).ι.app j) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j

include hw in
lemma colim_w : colimMap f ≫ colimit.desc B (Cocone.mk T β) =
    colimit.desc A (Cocone.mk H α) ≫ q := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
  exact hw j

/-- **Finite cofibrant base comparison over a sharp map.** -/
theorem simplicial_finite_cofibrant_base_comparison [FinCategory J] (deg : J → ℕ)
    (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y)
    (hA : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) A x))
    (hB : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) B x)) (hq : IsSharp q)
    (hsq : ∀ j, IsHomotopyCartesian sSetFact (β.app j) q (f.app j) (α.app j) (hw j)) :
    IsHomotopyCartesian sSetFact (colimit.desc B (Cocone.mk T β)) q (colimMap f)
      (colimit.desc A (Cocone.mk H α)) (colim_w q β f α hw) := by
  rw [isHomotopyCartesian_iff_of_isSharp _ _ _ _ _ hq]
  have hc : SSetW.IsWeakEquivalence (colimMap (cmpNat q β f α hw)) :=
    SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_of_finiteDirect deg hdeg _ (cmpNat_weak q β f α hw hq hsq)
      hA (fun x => mono_latchMap_pbDiag q β _ x (hB x))
  change weakEquivalences SSet.{u} (pullback.lift (f := q) (g := (overCocone β).pt.hom)
    (colimit.desc A (Cocone.mk H α)) (colimMap f) (colim_w q β f α hw).symm)
  have e : pullback.lift (f := q) (g := (overCocone β).pt.hom)
      (colimit.desc A (Cocone.mk H α)) (colimMap f) (colim_w q β f α hw).symm =
      colimMap (cmpNat q β f α hw) ≫ (pbColimIso q β).hom ≫
        (pullbackSymmetry (overCocone β).pt.hom q).hom := by
    apply colimit.hom_ext
    intro j
    apply pullback.hom_ext
    · simp only [Category.assoc]
      erw [pullback.lift_fst, colimit.ι_desc, ι_colimMap_assoc, pullbackSymmetry_hom_comp_fst,
        reassoc_of% (ι_pbColimIso q β j), PB_map_snd]
      exact (cmpNat_snd q β f α hw j).symm
    · simp only [Category.assoc]
      erw [pullback.lift_snd, ι_colimMap, ι_colimMap_assoc, pullbackSymmetry_hom_comp_snd,
        reassoc_of% (ι_pbColimIso q β j), PB_map_fst, ← Category.assoc, cmpNat_fst q β f α hw j]
      rfl
  rw [e]
  exact (weakEquivalences SSet.{u}).comp_mem _ _ hc
    ((weakEquivalences SSet.{u}).of_isIso _)

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

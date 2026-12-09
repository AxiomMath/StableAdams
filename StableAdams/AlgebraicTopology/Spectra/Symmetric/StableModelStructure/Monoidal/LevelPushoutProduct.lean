module

public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import StableAdams.CategoryTheory.Monoidal.Mod.InternalHom
public import StableAdams.CategoryTheory.Monoidal.Closed.ParametrizedAdjunction
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.PushoutProduct
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.PushoutProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pushout-product axiom for the smash product of symmetric spectra

For the relative smash product `∧ = ⊗_𝕊` of symmetric spectra and the projective level model:

* `freeFreeIso`: `F_a B ∧ F_b K ≅ F_{a+b}(B ∧ K)`, natural in both variables (`freeFreeIso_natural`).
* `ppFreeFreeIso`: the pushout product `F_a v □ F_b w` is `F_{a+b}(v □ w)`.
* `pp_free_free`: for pointed monomorphisms `v, w` this is a projective cofibration, and a
  `J₀`-cofibration if `v` or `w` is a weak equivalence.
* `pp_llp_of_gen`: reduction of a pushout-product statement to generators on both sides.
* `pp_llp_genI`, `pp_llp_genJ0_left`: the pushout product of projective cofibrations is a
  projective cofibration, and a `J₀`-cofibration if the left factor is one.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.GammaSpaceHomotopyTheory

local notation "𝕊" => SymmetricSequence.sphere

/-- **`F_a B ⊗ F_b K ≅ F_{a+b} (B ∧ K)`** for the relative smash of free spectra. -/
noncomputable def freeFreeIso (a b : ℕ) (B K : PointedSSet.{0}) :
    (freeSpectrum a).obj B ⊗ (freeSpectrum b).obj K ≅ (freeSpectrum (a + b)).obj (B ⊗ K) :=
  relFreeIso 𝕊 ((freeSpectrum a).obj B) ((seqFree b).obj K) ≪≫
    freeRtModIso 𝕊 ((seqFree a).obj B) ((seqFree b).obj K) ≪≫
      (freeModuleFunctor 𝕊).mapIso (freeTensorIso a b B K)

set_option maxHeartbeats 3000000 in
/-- **Naturality of `F_a B ⊗ F_b K ≅ F_{a+b} (B ∧ K)`.** -/
theorem freeFreeIso_natural (a b : ℕ) {B B' K K' : PointedSSet.{0}} (v : B ⟶ B') (j : K ⟶ K') :
    ((freeSpectrum a).map v ⊗ₘ (freeSpectrum b).map j) ≫ (freeFreeIso a b B' K').hom =
      (freeFreeIso a b B K).hom ≫ (freeSpectrum (a + b)).map (v ⊗ₘ j) := by
  have e1 := relFreeHom_natural 𝕊 ((freeSpectrum a).map v) ((seqFree b).map j)
  have e2 := freeRtModIso_natural 𝕊 ((seqFree a).map v) ((seqFree b).map j)
  have e3 := congrArg (freeModuleFunctor 𝕊).map (freeTensorIso_natural (a := a) (b := b) v j)
  simp only [Functor.map_comp] at e3
  change ((freeSpectrum a).map v ⊗ₘ (freeModuleFunctor 𝕊).map ((seqFree b).map j)) ≫
      (relFreeHom 𝕊 ((freeSpectrum a).obj B') ((seqFree b).obj K') ≫
        (freeRtModIso 𝕊 ((seqFree a).obj B') ((seqFree b).obj K')).hom ≫
          (freeModuleFunctor 𝕊).map (freeTensorIso a b B' K').hom) =
    (relFreeHom 𝕊 ((freeSpectrum a).obj B) ((seqFree b).obj K) ≫
        (freeRtModIso 𝕊 ((seqFree a).obj B) ((seqFree b).obj K)).hom ≫
          (freeModuleFunctor 𝕊).map (freeTensorIso a b B K).hom) ≫
      (freeModuleFunctor 𝕊).map ((seqFree (a + b)).map (v ⊗ₘ j))
  let r := relFreeHom 𝕊 ((freeSpectrum a).obj B) ((seqFree b).obj K)
  let t := (freeRtModIso 𝕊 ((seqFree a).obj B) ((seqFree b).obj K)).hom
  let t' := (freeRtModIso 𝕊 ((seqFree a).obj B') ((seqFree b).obj K')).hom
  let u' := (freeModuleFunctor 𝕊).map (freeTensorIso a b B' K').hom
  have h1 := congrArg (fun φ => φ ≫ t' ≫ u') e1
  have h2 := congrArg (fun φ => r ≫ φ ≫ u') e2
  have h3 := congrArg (fun φ => r ≫ t ≫ φ) e3
  exact (Category.assoc _ _ _).symm.trans (h1.trans ((Category.assoc _ _ _).trans
    ((congrArg (r ≫ ·) (Category.assoc _ _ _).symm).trans (h2.trans
      ((congrArg (r ≫ ·) (Category.assoc _ _ _)).trans (h3.trans
        ((congrArg (r ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)))))))

/-- `(B, K) ↦ F_a B ⊗ F_b K`. -/
noncomputable abbrev Tab (a b : ℕ) : PointedSSet.{0} ⥤ PointedSSet.{0} ⥤ SymmetricSpectrum :=
  freeSpectrum a ⋙ ParamAdj.tensL (freeSpectrum b)

/-- `(B, K) ↦ F_{a+b}(B ∧ K)`. -/
noncomputable abbrev Tab' (a b : ℕ) : PointedSSet.{0} ⥤ PointedSSet.{0} ⥤ SymmetricSpectrum :=
  curriedTensor PointedSSet.{0} ⋙
    (Functor.whiskeringRight PointedSSet.{0} PointedSSet.{0} SymmetricSpectrum).obj
      (freeSpectrum (a + b))

/-- The natural `F_a B ⊗ F_b K ≅ F_{a+b} (B ∧ K)` as an isomorphism of bifunctors. -/
noncomputable def TabIso (a b : ℕ) : Tab a b ≅ Tab' a b :=
  NatIso.ofComponents (fun B => NatIso.ofComponents (fun K => freeFreeIso a b B K)
    (fun {K K'} j => by
      have := freeFreeIso_natural a b (𝟙 B) j
      rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
      exact this))
    (fun {B B'} v => by
      ext K : 2
      have := freeFreeIso_natural a b v (𝟙 K)
      rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at this
      exact this)

instance (n : ℕ) : PreservesColimitsOfShape WalkingSpan (freeSpectrum n) :=
  (freeSpectrumAdj n).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- **`F_a v □ F_b j ≅ F_{a+b} (v □_∧ j)`** for the smash of spectra. -/
noncomputable def ppFreeFreeArrowIso (a b : ℕ) {B B' K L : PointedSSet.{0}} (v : B ⟶ B')
    (j : K ⟶ L) :
    CategoryTheory.Arrow.mk (Functor.PushoutObjObj.ofHasPushout (Tab a b) v j).ι ≅
      CategoryTheory.Arrow.mk ((freeSpectrum (a + b)).map (ptPP v j)) :=
  let sq0 := Functor.PushoutObjObj.ofHasPushout (Tab a b) v j
  let sq1 := sq0.ofNatIso (TabIso a b)
  let sq2 := ptoMap (ptPPsq v j) (freeSpectrum (a + b))
  (CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk sq0.ι)
      (g := CategoryTheory.Arrow.mk sq1.ι) (Iso.refl _) (((TabIso a b).app B').app L)
      (Category.id_comp _)).trans
    (ptoArrowIso sq1 sq2)

open MonoidalCategory.Arrow in
/-- The corner of `L₁ ⋙ tensL L₂` is the monoidal pushout product of `L₁ v` and `L₂ w` (generic). -/
noncomputable def compTensLArrowIso {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalClosed C] [HasPushouts C] (L₁ L₂ : D ⥤ C) {B B' K K' : D} (v : B ⟶ B') (w : K ⟶ K') :
    CategoryTheory.Arrow.mk (Functor.PushoutObjObj.ofHasPushout (L₁ ⋙ ParamAdj.tensL L₂) v w).ι ≅
      ((pushoutProduct.obj (CategoryTheory.Arrow.mk (L₁.map v))).obj
        (CategoryTheory.Arrow.mk (L₂.map w))) :=
  Iso.refl _

open MonoidalCategory.Arrow in
/-- The free generator case: `F_a v □ F_b w ≅ F_{a+b}(v □ w)` as monoidal pushout products. -/
noncomputable def ppFreeFreeIso (a b : ℕ) {B B' K L : PointedSSet.{0}} (v : B ⟶ B') (w : K ⟶ L) :
    ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum a).map v))).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum b).map w))) ≅
      CategoryTheory.Arrow.mk ((freeSpectrum (a + b)).map (ptPP v w)) :=
  (compTensLArrowIso (freeSpectrum a) (freeSpectrum b) v w).symm ≪≫ ppFreeFreeArrowIso a b v w

open MonoidalCategory.Arrow in
/-- Free generators: `F_a v □ F_b w` is a projective cofibration for monos `v, w`, and a
`J₀`-cofibration if one of them is weak. -/
theorem pp_free_free (a b : ℕ) {B B' K L : PointedSSet.{0}} (v : B ⟶ B') (w : K ⟶ L)
    (hv : Mono v.right) (hw : Mono w.right) :
    genI.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum a).map v))).obj
        (CategoryTheory.Arrow.mk ((freeSpectrum b).map w))).hom ∧
      (SSetW.IsWeakEquivalence v.right ∨ SSetW.IsWeakEquivalence w.right →
        genJ0.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk ((freeSpectrum a).map v))).obj
          (CategoryTheory.Arrow.mk ((freeSpectrum b).map w))).hom) := by
  have H := ptPP_mono_weak v w hv hw
  have e := ppFreeFreeIso a b v w
  refine ⟨?_, fun hvw => ?_⟩
  · exact (MorphismProperty.arrow_mk_iso_iff (genI.rlp.llp) e).2 (free_cof (a + b) _ H.1)
  · exact (MorphismProperty.arrow_mk_iso_iff (genJ0.rlp.llp) e).2
      (free_trivCof (a + b) _ H.1 (H.2 hvw))

open MonoidalCategory.Arrow MonoidalCategory.Arrow.PushoutProduct in
/-- Reduction of the pushout-product axiom to generators on both sides. -/
theorem pp_llp_of_gen {P₁ P₂ Q : MorphismProperty SymmetricSpectrum} {A B K L : SymmetricSpectrum}
    (f : A ⟶ B) (g : K ⟶ L) (hf : P₁.rlp.llp f) (hg : P₂.rlp.llp g)
    (hgen : ∀ {A' B' K' L' : SymmetricSpectrum} (f' : A' ⟶ B') (g' : K' ⟶ L'), P₁ f' → P₂ g' →
      Q.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f')).obj
        (CategoryTheory.Arrow.mk g')).hom) :
    Q.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj (CategoryTheory.Arrow.mk g)).hom := by
  intro X Y p hp
  refine (hasLiftingProperty_mk_iff' (f := f) (g := g) (h := p)).2 ?_
  refine hf _ (fun _ _ f' hf' => ?_)
  refine (hasLiftingProperty_mk_iff' (f := f') (g := g) (h := p)).1 ?_
  refine (hasLiftingProperty_mk_iff (f := f') (g := g) (h := p)).2 ?_
  refine hg _ (fun _ _ g' hg' => ?_)
  exact (hasLiftingProperty_mk_iff (f := f') (g := g') (h := p)).1 (hgen f' g' hf' hg' _ hp)

open MonoidalCategory.Arrow in
theorem pp_gen_II (p p' : ℕ × ℕ) :
    genI.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk (arrI p))).obj
      (CategoryTheory.Arrow.mk (arrI p'))).hom :=
  (pp_free_free p.1 p'.1 (bdryPlus p.2) (bdryPlus p'.2) (plus_right_mono_weak _).1
    (plus_right_mono_weak _).1).1

open MonoidalCategory.Arrow in
theorem pp_gen_IJ (p : ℕ × ℕ) (q : ℕ × Σ m : ℕ, Fin (m + 2)) :
    genJ0.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk (arrI p))).obj
      (CategoryTheory.Arrow.mk (arrJ0 q))).hom :=
  have h := plus_right_mono_weak (SSet.horn.{0} (q.2.1 + 1) q.2.2).ι
  (pp_free_free p.1 q.1 (bdryPlus p.2) (hornPlus q.2.1 q.2.2) (plus_right_mono_weak _).1 h.1).2
    (Or.inr (h.2 (horn_mono_weak _ _)))

open MonoidalCategory.Arrow in
/-- **Pushout-product axiom (projective)**: the smash pushout product of two projective
cofibrations is a projective cofibration. -/
theorem pp_llp_genI {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L) (hf : genI.rlp.llp f)
    (hg : genI.rlp.llp g) :
    genI.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
      (CategoryTheory.Arrow.mk g)).hom := by
  refine pp_llp_of_gen f g hf hg fun f' g' hf' hg' => ?_
  obtain ⟨p⟩ := hf'
  obtain ⟨p'⟩ := hg'
  exact pp_gen_II p p'

open MonoidalCategory.Arrow in
theorem pp_gen_JI (q : ℕ × Σ m : ℕ, Fin (m + 2)) (p : ℕ × ℕ) :
    genJ0.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk (arrJ0 q))).obj
      (CategoryTheory.Arrow.mk (arrI p))).hom :=
  have h := plus_right_mono_weak (SSet.horn.{0} (q.2.1 + 1) q.2.2).ι
  (pp_free_free q.1 p.1 (hornPlus q.2.1 q.2.2) (bdryPlus p.2) h.1 (plus_right_mono_weak _).1).2
    (Or.inl (h.2 (horn_mono_weak _ _)))

open MonoidalCategory.Arrow in
/-- A `J₀`-cofibration smashed with a projective cofibration is a `J₀`-cofibration. -/
theorem pp_llp_genJ0_left {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L)
    (hf : genJ0.rlp.llp f) (hg : genI.rlp.llp g) :
    genJ0.rlp.llp ((pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj
      (CategoryTheory.Arrow.mk g)).hom := by
  refine pp_llp_of_gen f g hf hg fun f' g' hf' hg' => ?_
  obtain ⟨q⟩ := hf'
  obtain ⟨p⟩ := hg'
  exact pp_gen_JI q p

end StableAdams.ConnectiveComplexKTheory.SymStab

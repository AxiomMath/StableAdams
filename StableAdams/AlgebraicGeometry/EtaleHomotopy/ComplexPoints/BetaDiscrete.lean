module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.Lift
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.BetaTarget
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.DiscretePoints
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Discrete
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.Discrete
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.Pointed
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.TrivialIndexRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `β` on the discrete model of complex points

For the discrete simplicial scheme `P_ℂ = ∐_P Spec ℂ` over `Spec ℂ`:

* `iotaPt P : P ⟶ P(P_ℂ)_disc`, a simplex `s` going to the `ℂ`-point `ι_s` of its summand;
  `constD P = iotaPt P ≫ constSingular`, the constant singular simplices at these points.
* `eq_of_summandIdx_eq`: two points of `∐_T Spec ℂ` in one summand are equal.
* **`singCechAug_disc`**: on every simplicial rigid cover `S` of `P_ℂ`, the augmentation of the
  singular Čech object factors through the component map, the isomorphism
  `rigidCechType ≅ EGal ⊗ P` and the projection to `P`:
  `singCechAug_S = singCechComp_S ≫ (rigidCechType_discrete_iso P S).hom ≫ snd ≫ constD P`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover HoLim

variable (P : SSet.{0})

/-- The `ℂ`-point `ι_s` of the summand of `s`. -/
def iotaPt : P ⟶ ptDiscFunctor.obj (discOver P) where
  app n := TypeCat.ofHom fun s => (⟨Sigma.ι (fun _ : P.obj n => Spec (.of ℂ)) s,
    Sigma.ι_desc _ _⟩ : Pt ((discOver P).obj n).hom)
  naturality {n m} α := by
    ext s
    apply Subtype.ext
    exact (ι_discreteFunctor_map (k := ℂ) (P.map α) s).symm

/-- Constant singular simplices at the points `ι_s`. -/
def constD : P ⟶ (singBisimp ⋙ bisimplicialDiag).obj (discOver P) :=
  iotaPt P ≫ constSingular.app (discOver P)

/-- Two points of a discrete scheme `∐_T Spec ℂ` in one summand are equal. -/
lemma eq_of_summandIdx_eq {T : Type} {z z' : discreteScheme ℂ T}
    (h : summandIdx z = summandIdx z') : z = z' := by
  obtain ⟨a, ha⟩ := mem_range_ι_summandIdx z
  obtain ⟨a', ha'⟩ := mem_range_ι_summandIdx z'
  rw [← ha, ← ha', h, Subsingleton.elim a a']

/-- **`β` on the discrete model, before completion.** -/
theorem singCechAug_disc (S : SimplicialRigidCover ℂ (discOver P ⋙ Over.forget SpecC)) :
    (singCechAug (Xo := discOver P)).app S =
      (singCechComp (Xo := discOver P)).app S ≫ (rigidCechType_discrete_iso (k := ℂ) P S).hom ≫
        SemiCartesianMonoidalCategory.snd _ _ ≫ constD P := by
  ext k σ
  have hE : Etale ((discOver P).obj k).hom := inferInstance
  apply (@AnalyticMiddle.bijective_simplexComp_alg ((discOver P).obj k) hE k).1
  change _root_.ConnectedComponents.mk (ptEval _ (simplexAt _ _)) =
    _root_.ConnectedComponents.mk (ptEval _ (simplexAt _ _))
  congr 1
  apply eq_of_summandIdx_eq
  change _ = summandIdx ((Sigma.ι (fun _ : P.obj k => Spec (.of ℂ)) _) default)
  rw [summandIdx_ι]
  exact (DiscreteRigid.ptIdx_idx_π (S.cover k.unop) (ptEval _ (simplexAt σ _)) 0).symm

/-! ### Through the homotopy limits -/

instance uniquePSDisc : Unique (PS ℂ (discOver P ⋙ Over.forget SpecC)) :=
  uniquePSDiscrete (k := ℂ) (Ω := ℂ) P

variable (C : SSet.{0} ⥤ SSet.{0})

/-- `ét_C(P_ℂ) ≅ C(EGal ⊗ P)`, at the type of the discrete model over `Spec ℂ`. -/
def etDiscIso : etC ℂ C (discOver P ⋙ Over.forget SpecC) ≅
    SSet.uliftFunctor.{1, 0}.obj (C.obj (egal ℂ ℂ ⊗ P)) :=
  etDiscreteIso (k := ℂ) (Ω := ℂ) C P

/-- The constant `β`-diagram of the discrete model. -/
abbrev betaDiagD : PS ℂ (discOver P ⋙ Over.forget SpecC) ⥤ SSet.{0} :=
  (fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj (discOver P))) ⋙ C

/-- **`β` on the discrete model, after coefficients and homotopy limits**:
`α⁻¹ ≫ β_raw = (ét_C(P_ℂ) ≅ C(EGal ⊗ P)) ≫ C(snd ≫ constD) ≫ (holim of the trivial diagram)⁻¹`. -/
theorem alphaDiscIso_inv_betaRaw :
    (alphaDiscIso P C).inv ≫ betaRaw (Ω := ℂ) C (discOver P) =
      (etDiscIso P C).hom ≫
        SSet.uliftFunctor.map (C.map (SemiCartesianMonoidalCategory.snd _ _ ≫ constD P)) ≫
          (holimTrivialIso (betaDiagD P C)).inv := by
  rw [← cancel_epi (alphaDiscIso P C).hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc,
    Iso.eq_comp_inv]
  change betaRaw (Ω := ℂ) C (discOver P) ≫ evalH _ =
    (alphaC ℂ C (discOver P) ≫ evalH _ ≫ SSet.uliftFunctor.map (C.map _)) ≫ _
  rw [betaRaw, evalH_map, alphaC, ← Category.assoc ((holim _).map _), evalH_map, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  dsimp only [Functor.whiskerRight_app, Functor.whiskerLeft_app]
  erw [← C.map_comp, ← C.map_comp]
  exact congrArg C.map (singCechAug_disc P _)

end EtaLift

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover HoLim StableAdams.AlgebraicPermutativeCategories.EtGamma

variable (Xo : SimplicialObject (Over SpecC)) (C : SSet.{0} ⥤ SSet.{0})

/-- The points `ι_s` followed by the tautological map are the points themselves. -/
lemma iotaPt_taut : iotaPt (pts Xo) ≫ ptDiscFunctor.map (tautOver Xo) = 𝟙 (ptDiscFunctor.obj Xo) := by
  ext n s
  apply Subtype.ext
  exact Sigma.ι_desc _ _

/-- Constant simplices at `ι_s`, pushed to `Xo`, are the constant simplices at `s`. -/
lemma constD_taut : constD (pts Xo) ≫ (singBisimp ⋙ bisimplicialDiag).map (tautOver Xo) =
    constSingular.app Xo := by
  rw [constD, Category.assoc, ← constSingular.naturality, ← Category.assoc]
  erw [iotaPt_taut]
  exact Category.id_comp _

variable {Xo} in
/-- The holim of a constant diagram over the trivial model, via the one-point diagram. -/
lemma holimTrivialIso_inv_disc (P : SSet.{0}) :
    (holimTrivialIso (betaDiagD P C)).inv =
      (holimTrivialIso (oneDiagOf C ((singBisimp ⋙ bisimplicialDiag).obj (discOver P)))).inv ≫
        holimRestrict (starPS (Ω := ℂ) (X := discOver P ⋙ Over.forget SpecC))
          (oneDiagOf C ((singBisimp ⋙ bisimplicialDiag).obj (discOver P))) := by
  rw [Iso.eq_inv_comp, Iso.comp_inv_eq]
  have h := evalH_restrict (oneDiagOf C ((singBisimp ⋙ bisimplicialDiag).obj (discOver P)))
    (starPS (Ω := ℂ) (X := discOver P ⋙ Over.forget SpecC))
  have h1 : (oneDiagOf C ((singBisimp ⋙ bisimplicialDiag).obj (discOver P))).map
      (uMap ((starPS (Ω := ℂ) (X := discOver P ⋙ Over.forget SpecC)).obj default)) = 𝟙 _ := by
    change C.map (𝟙 _) = _
    exact C.map_id _
  rw [h1, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- **Restriction along the tautological map.** -/
theorem constD_singTargetMap [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))] :
    SSet.uliftFunctor.map (C.map (constD (pts Xo))) ≫ (holimTrivialIso (betaDiagD (pts Xo) C)).inv ≫
        singTargetMap (Ω := ℂ) (tautOver Xo) C =
      SSet.uliftFunctor.map (C.map (constSingular.app Xo)) ≫ constTarget (Ω := ℂ) C Xo := by
  let K := (singBisimp ⋙ bisimplicialDiag).obj (discOver (pts Xo))
  let F1 := oneDiagOf C K
  let α : F1 ⟶ oneDiag C Xo :=
    Functor.whiskerRight ((Functor.const OnePt).map ((singBisimp ⋙ bisimplicialDiag).map (tautOver Xo))) C
  have hc : holimRestrict (starPS (Ω := ℂ) (X := discOver (pts Xo) ⋙ Over.forget SpecC)) F1 ≫
      holimRestrict (pullS (Ω := ℂ) (fgt (tautOver Xo))) (betaDiagD (pts Xo) C) =
        holimRestrict (starPS (Ω := ℂ) (X := Xo ⋙ Over.forget SpecC)) F1 :=
    (holimRestrict_comp (starPS (Ω := ℂ) (X := discOver (pts Xo) ⋙ Over.forget SpecC))
      (pullS (Ω := ℂ) (fgt (tautOver Xo))) F1).symm
  have hT : (holimTrivialIso F1).inv ≫ (holim OnePt).map α =
      SSet.uliftFunctor.map (α.app default) ≫ (holimTrivialIso (oneDiag C Xo)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact evalH_map α
  have hc' : ∀ {Z} (h : _ ⟶ Z),
      holimRestrict (starPS (Ω := ℂ) (X := discOver (pts Xo) ⋙ Over.forget SpecC)) F1 ≫
        holimRestrict (pullS (Ω := ℂ) (fgt (tautOver Xo))) (betaDiagD (pts Xo) C) ≫ h =
          holimRestrict (starPS (Ω := ℂ) (X := Xo ⋙ Over.forget SpecC)) F1 ≫ h := fun h => by
    rw [← Category.assoc, hc]
  have hT' : ∀ {Z} (h : _ ⟶ Z), (holimTrivialIso F1).inv ≫ (holim OnePt).map α ≫ h =
      SSet.uliftFunctor.map (α.app default) ≫ (holimTrivialIso (oneDiag C Xo)).inv ≫ h := fun h => by
    rw [← Category.assoc, hT, Category.assoc]
  rw [holimTrivialIso_inv_disc, singTargetMap, Category.assoc, hc']
  have hN := holimRestrict_naturality (starPS (Ω := ℂ) (X := Xo ⋙ Over.forget SpecC)) α
  change _ ≫ _ ≫ holimRestrict _ F1 ≫ (holim _).map
    (Functor.whiskerLeft (starPS (Ω := ℂ) (X := Xo ⋙ Over.forget SpecC)) α) = _
  rw [hN, hT', constTarget, ← Category.assoc, ← Functor.map_comp]
  congr 2
  change C.map _ ≫ C.map _ = _
  rw [← C.map_comp]
  exact congrArg C.map (constD_taut Xo)

end EtaLift

end StableAdams.EtaleHomotopyType

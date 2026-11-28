module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.TopologicalGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningRows
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The paper's (topological) fracture square and its `p`-localization

The paper's `κ : 𝓑𝓝^{top}(ℂ, 𝒮^{top}) → 𝓑GL(𝒟)^_p` has a *topological* source. In the row model this is
`κ₂ = kapRow (unitTop p)` with straightened source `hatRow (unitTop p)`, related to the topological normalizer arrow by
`srcRow ≫ κ₂ = τ̃^{top} ≫ η^{top}` (`srcRow_kapRow`).

* **`isCubicalWeakEquivalence_hoPbMap_left`** (generic, no connectivity): a map of cospans which is a weak
  equivalence on the left leg and the identity on the other two induces a weak equivalence of mapping-path homotopy
  pullbacks — fibrewise over the identity of the right corner (`isCubicalWeakEquivalence_of_fiberMap`), the fibres
  being path fibres of the left leg (`pullbackFiberHomeomorph`, `isCubicalWeakEquivalence_mappingPathFiberMap`).
  This applies to the non-simply-connected normalizer sections.
* **`isEquiv_afsSrcTop`**: `afsObj(τ̃^{top} ≫ η^{top}) ⟶ afsObj(κ₂)` (through `srcRow`) is an equivalence, given the
  explicit externals `ZWeak (singularAnalyticRealization 𝟭)` and `hzR` (the `z` of the completed topological row) and a vertex of each
  topological normalizer section.
* **`adams_pLocalizationTop`**: the actual zigzag of equivalences
  `R(afsObj κ₂) ← afsObj κ₂ ← afsObj(τ̃^{top} ≫ η^{top}) → componentwisePLocalization(GL^{top})`, with the rational homology equivalence
  of `τ̃^{top}` and the topological GL inputs.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.ModP.Et
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

section Generic

variable {Y B C Y' : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B)}

/-- **Left-leg invariance of the mapping-path homotopy pullback**, with no connectivity hypotheses. -/
theorem isCubicalWeakEquivalence_hoPbMap_left (a : C(Y, Y')) (b : C(B, B)) (c : C(C, C))
    (hb : b = ContinuousMap.id B) (hc : c = ContinuousMap.id C) (h1 : r'.comp a = b.comp r)
    (h2 : l.comp c = b.comp l) (ha : IsCubicalWeakEquivalence a) :
    IsCubicalWeakEquivalence (hoPbMap a b c h1 h2) := by
  subst hb hc
  have hF : (hoFst r' l).comp (hoPbMap a (ContinuousMap.id B) (ContinuousMap.id C) h1 h2) = hoFst r l := rfl
  refine isCubicalWeakEquivalence_of_fiberMap (isSerreFibration_hoFst r l) (isSerreFibration_hoFst r' l) _ hF
    fun z => ?_
  have e : fiberMap (hoPbMap a (ContinuousMap.id B) (ContinuousMap.id C) h1 h2) hF z =
      (⟨(pullbackFiberHomeomorph l (endpointMap r') z).symm,
          (pullbackFiberHomeomorph l (endpointMap r') z).symm.continuous⟩ :
          C(fiber (endpointMap r') (l z), fiber (hoFst r' l) z)).comp
        ((mappingPathFiberMap a (ContinuousMap.id B) h1 (l z)).comp
          (⟨pullbackFiberHomeomorph l (endpointMap r) z, (pullbackFiberHomeomorph l (endpointMap r) z).continuous⟩ :
            C(fiber (hoFst r l) z, fiber (endpointMap r) (l z)))) :=
    ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (Prod.ext x.2 rfl))
  rw [e]
  exact (isCubicalWeakEquivalence_homeomorph _).comp
    ((isCubicalWeakEquivalence_mappingPathFiberMap a _ h1 ha (isCubicalWeakEquivalence_id B) (l z)).comp
      (isCubicalWeakEquivalence_homeomorph _))

end Generic


/-! ### Fracture squares along a source equivalence -/

section AfsGen

variable {A B A' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B} (a : A ⟶ A') (sq : a ≫ κ' = κ ≫ 𝟙 B)

/-- **A source equivalence induces an equivalence of fracture squares**, with no connectivity hypotheses. -/
theorem isEquiv_afsHom_src (ha : RigSObj.IsEquiv a) (x : ∀ n I S, ((A.X.sec n I).obj S) _⦋0⦌) :
    RigSObj.IsEquiv (afsHom a (𝟙 B) sq) := by
  refine isEquiv_afsHom_of _ _ _ fun n I S => ?_
  have h := (rat_completion_map_isWeakEquivalence _ (x n I S)
    (StableAdams.ArithmeticFractureSquare.BKCompleteness.isRatHomologyEquiv_of_isWeakEquivalence _ (ha n I S))).2
  refine StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
    (isCubicalWeakEquivalence_hoPbMap_left _ _ _ ?_ ?_
      ((ratArrowCospanHom (PsiMap a) (PsiMap (𝟙 B)) (psi_sq sq)).h1_app (RigC.mk ⟨n, I, S⟩))
      ((ratArrowCospanHom (PsiMap a) (PsiMap (𝟙 B)) (psi_sq sq)).h2_app (RigC.mk ⟨n, I, S⟩))
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence h))
  · show (SSet.toTop.map (ratCompletionFunctor.map (𝟙 _))).hom = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  · show (SSet.toTop.map (𝟙 _)).hom = _
    rw [CategoryTheory.Functor.map_id]
    rfl

end AfsGen

variable (p : ℕ) [Fact p.Prime] (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (completionFunctor₀ p)))

theorem srcTop_sq : srcRow (unitTop p) eT eT₁ eR₁ eR ≫ kapRow (unitTop p) eT eR₁ eR eR₃ =
    (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫ tGL (unitTop p) eT₃ eR₃) ≫ 𝟙 _ := by
  rw [Category.comp_id]
  exact srcRow_kapRow (unitTop p) eT eT₁ eT₃ eR₁ eR eR₃

/-- **The source comparison of fracture squares** `afsObj(τ̃^{top} ≫ η^{top}) ⟶ afsObj(κ₂)`. -/
abbrev afsSrcTop : afsObj (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫ tGL (unitTop p) eT₃ eR₃) ⟶
    afsObj (kapRow (unitTop p) eT eR₁ eR eR₃) :=
  afsHom (srcRow (unitTop p) eT eT₁ eR₁ eR) (𝟙 _) (srcTop_sq p eT eT₁ eT₃ eR₁ eR eR₃)

theorem isEquiv_afsSrcTop (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (completionFunctor₀ p)) eR₁ eR))
    (x : ∀ n I S, (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n I).obj S) _⦋0⦌) :
    RigSObj.IsEquiv (afsSrcTop p eT eT₁ eT₃ eR₁ eR eR₃) :=
  isEquiv_afsHom_src _ _ (isEquiv_srcRow (unitTop p) eT eT₁ eR₁ eR hzT hzR) x

/-- **The paper's topological fracture square is equivalent to the componentwise `p`-localization of the topological
GL points**: the actual zigzag `R(afsObj κ₂) ← afsObj κ₂ ← afsObj(τ̃^{top} ≫ η^{top}) → componentwisePLocalization(GL^{top})` of
equivalences of Γ-spaces with rigid sections. -/
theorem adams_pLocalizationTop (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (completionFunctor₀ p)) eR₁ eR))
    (x : ∀ n I S, (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n I).obj S) _⦋0⦌)
    (hRat : ∀ n I S, IsRatHomologyEquiv ((tauTop eT₁ eT₃ n I).app S))
    (hSC : ∀ n I S, SimplyConnectedSpace (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (FinPt.of n))).obj S)))
    (hH : ∀ n I S, ∀ k : ℕ, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (FinPt.of n))).obj S))) k)) :
    RigSObj.IsEquiv (Constr.ηR.app (afsObj (kapRow (unitTop p) eT eR₁ eR eR₃))) ∧
      RigSObj.IsEquiv (afsSrcTop p eT eT₁ eT₃ eR₁ eR eR₃) ∧
      RigSObj.IsEquiv (pLocHomTop p eT₁ eT₃ eR₃) :=
  ⟨Constr.isEquiv_ηR _, isEquiv_afsSrcTop p eT eT₁ eT₃ eR₁ eR eR₃ hzT hzR x,
    isEquiv_pLocHomTop p eT₁ eT₃ eR₃ x hRat hSC hH⟩

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

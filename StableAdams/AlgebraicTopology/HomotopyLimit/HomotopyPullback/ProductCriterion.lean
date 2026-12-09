module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.SingletonFamilyNaturality
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberModelInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure
open StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SingletonFamily
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedFibrationInvariance
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem weak_iff_fibres {E E' B : SSet.{u}}
    (p : E ⟶ B) (q : E' ⟶ B) (a : E ⟶ E') (h : a ≫ q = p)
    (hp : SSet.modelCategoryQuillen.J.rlp p)
    (hq : SSet.modelCategoryQuillen.J.rlp q) :
    SSetW.IsWeakEquivalence a ↔
      ∀ b, IsCubicalWeakEquivalence
        (fiberMap (rz a) (show (rz q).comp (rz a) = rz p by rw [rz_comp, h]) b) := by
  change IsWeakHomotopyEquivalence (rz a) ↔ _
  rw [isWeakHomotopyEquivalence_iff_isCubical]
  exact ⟨fun ha b ↦ isCubicalWeakEquivalence_fiberMap (realized_kan_serre p hp)
    (realized_kan_serre q hq) _ _ ha b,
    isCubicalWeakEquivalence_of_fiberMap (realized_kan_serre p hp)
      (realized_kan_serre q hq) _ _⟩

theorem cartesian_iff_weak_pullback {E B C D Q : SSet.{u}}
    (g : B ⟶ D) (q : C ⟶ D) (p : E ⟶ B) (a : E ⟶ C)
    (w : p ≫ g = a ≫ q) (qb : Q ⟶ B) (qc : Q ⟶ C)
    (sq : IsPullback qb qc g q) (v : E ⟶ Q)
    (vb : v ≫ qb = p) (vc : v ≫ qc = a)
    (hq : SSet.modelCategoryQuillen.J.rlp q) :
    ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact g q p a w ↔ SSetW.IsWeakEquivalence v := by
  rw [PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_factorization g q p a w (𝟙 C) q
    (Category.id_comp _) (SSetW.isWeakEquivalence_id _) hq]
  have he : pullback.lift p (a ≫ 𝟙 C) (by simpa using w) = v ≫ sq.isoPullback.hom := by
    apply pullback.hom_ext <;> simp [vb, vc]
  rw [he]
  have : HomotopicalAlgebra.WeakEquivalence sq.isoPullback.hom := inferInstance
  rw [← StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff, ← StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff]
  exact ⟨fun h ↦ by
    let : HomotopicalAlgebra.WeakEquivalence (v ≫ sq.isoPullback.hom) := h
    exact HomotopicalAlgebra.weakEquivalence_of_postcomp _ sq.isoPullback.hom,
    fun h ↦ by
      let : HomotopicalAlgebra.WeakEquivalence v := h
      infer_instance⟩

variable {n : ℕ} {E C : Fin n → SSet.{u}}
  (p : ∀ i, E i ⟶ C i) (s : ∀ i, C i ⟶ E i) (hs : ∀ i, s i ≫ p i = 𝟙 _)
  (F : Rig n ⥤ SSet.{u}) (a : ∀ i, F.obj (zero n) ⟶ C i)
  (e : ∀ i, F.obj (sing i) ⟶ E i)
  (he : ∀ i, e i ≫ p i = F.map (retr0 (sing i)) ≫ a i)
  (hsec : ∀ i, F.map (incl0 (sing i)) ≫ e i = a i ≫ s i)

theorem original_fibres_iff_comparison_weak
    (hp : ∀ i, SSet.modelCategoryQuillen.J.rlp (p i))
    (hF : ∀ S, SSet.modelCategoryQuillen.J.rlp (F.map (retr0 S))) (S : Rig n) :
    (∀ b, IsCubicalWeakEquivalence ((fibreToFactors p s hs F a e he hsec b).app S).hom) ↔
      SSetW.IsWeakEquivalence ((comparison p s hs F a e he hsec).app S) := by
  change (∀ b, IsCubicalWeakEquivalence ((fibreToFactors p s hs F a e he hsec b).app S).hom) ↔
    SSetW.IsWeakEquivalence (comparisonApp p F a e he S)
  rw [weak_iff_fibres (F.map (retr0 S)) (base p a S) _ (comparison_base p F a e he S)
    (hF S) (projection_kan p a hp S)]
  apply forall_congr'
  intro b
  change IsCubicalWeakEquivalence
    ((⟨fibreHomeo p s hs a b S, (fibreHomeo p s hs a b S).continuous⟩ :
      C(StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre (base p a S) b, Fobj (factors p s hs a b) S)).comp (comparisonFibre p F a e he b S)) ↔ _
  rw [← isWeakHomotopyEquivalence_iff_isCubical,
    IsWeakHomotopyEquivalence.comp_iff_left (IsWeakHomotopyEquivalence.of_homeomorph _),
    isWeakHomotopyEquivalence_iff_isCubical]
  rfl

def productArrow (S : Rig n) : F.obj S ⟶ SSetPi (fun j : Crd S ↦ E j.val) :=
  slift fun j ↦ F.map (retrS S j) ≫ e j.val

include he in
theorem product_square (S : Rig n) :
    F.map (retr0 S) ≫ slift (fun j : Crd S ↦ a j.val) =
      productArrow F e S ≫ spiMap (fun j : Crd S ↦ p j.val) := by
  apply shom_ext
  intro j
  simp only [Category.assoc, slift_π, spiMap_π, productArrow, slift_π_assoc]
  rw [he, ← Category.assoc, ← F.map_comp, retr0_eq]

theorem comparison_weak_iff_product_cartesian
    (hp : ∀ i, SSet.modelCategoryQuillen.J.rlp (p i)) (S : Rig n) :
    SSetW.IsWeakEquivalence ((comparison p s hs F a e he hsec).app S) ↔
      ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact
        (slift (fun j : Crd S ↦ a j.val)) (spiMap (fun j : Crd S ↦ p j.val))
        (F.map (retr0 S)) (productArrow F e S) (product_square p F a e he S) := by
  apply Iff.symm
  apply cartesian_iff_weak_pullback _ _ _ _ _ (base p a S)
    (RelativeProduct.tuple (fun j : Crd S ↦ p j.val) (fun j ↦ a j.val))
    (RelativeProduct.pullback_square _ _).flip ((comparison p s hs F a e he hsec).app S)
  · exact comparison_base p F a e he S
  · apply shom_ext
    intro j
    simp [RelativeProduct.tuple, productArrow, comparison, comparison_coord]
  · exact rlp_spiMap _ _ fun j ↦ hp j.val

end StableAdams.SectionedFibrationInvariance

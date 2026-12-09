module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.SingletonFamily
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.RelativeProductRealization
public import StableAdams.Topology.Category.CGWH.Smash.CWComplex
public import StableAdams.Topology.Category.CGWH.Smash.Iterated.CWComplex
public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology Simplicial StableAdams.SectionedFibrationClassification
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ArithmeticFractureSquare.SlicedFibre
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.SingletonFamily

variable {n : ℕ} {B : SSet.{u}} {E C : Fin n → SSet.{u}}
  (p : ∀ i, E i ⟶ C i) (s : ∀ i, C i ⟶ E i) (hs : ∀ i, s i ≫ p i = 𝟙 _)
  (a : ∀ i, B ⟶ C i) (b : |B|)

def factorPoint (i : Fin n) : PointFibre (p i) (SSet.toTop.map (a i) b) :=
  ⟨SSet.toTop.map (s i) (SSet.toTop.map (a i) b), by
    rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, hs, SSet.toTop.map_id]
    rfl⟩

def factors : CWFactors.{u} n := by
  letI : ∀ i, CWComplex (univ : Set (PointFibre (p i) (SSet.toTop.map (a i) b))) :=
    fun i ↦ Classical.choice (point_fibre_cw (p i) _)
  have h (i : Fin n) :
      (StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh.STree.leaf
        (⟨PointFibre (p i) (SSet.toTop.map (a i) b), factorPoint p s hs a b i⟩ :
          StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh.PSpace.{u})).AllCW :=
    StableAdams.ArithmeticFractureSquare.CWFlatSmash.leaf_allCW _
  choose t K j hj using h
  letI : ∀ i, CWComplex (univ : Set (PointFibre (p i) (SSet.toTop.map (a i) b))) := K
  exact {
    Y := fun i ↦ PointFibre (p i) (SSet.toTop.map (a i) b)
    y₀ := factorPoint p s hs a b
    pt := fun i ↦ StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash.pointSub (factorPoint p s hs a b i) (j i) (hj i)
    hpt := fun _ ↦ rfl }

def fibreHomeo (S : Rig n) :
    PointFibre (base p a S) b ≃ₜ Fobj (factors p s hs a b) S :=
  RelativeProduct.fibreHomeo (fun j : Crd S ↦ p j.val) (fun j ↦ a j.val) b

theorem fibreHomeo_coord (S : Rig n) (x : PointFibre (base p a S) b) (j : Crd S) :
    (StableAdams.ConnectiveComplexKTheory.Principalization.coord (factors p s hs a b) (fibreHomeo p s hs a b S x) j).val =
      SSet.toTop.map (SingletonFamily.coord p a S j) x.val := rfl

variable (F : Rig n ⥤ SSet.{u}) (aF : ∀ i, F.obj (zero n) ⟶ C i)
  (e : ∀ i, F.obj (sing i) ⟶ E i)
  (he : ∀ i, e i ≫ p i = F.map (retr0 (sing i)) ≫ aF i)
  (hsec : ∀ i, F.map (incl0 (sing i)) ≫ e i = aF i ≫ s i)
  (bF : |F.obj (zero n)|)

def comparisonFibre (S : Rig n) :
    C(Fib (F ⋙ SSet.toTop) S bF, PointFibre (base p aF S) bF) :=
  ⟨fun x ↦ ⟨SSet.toTop.map (comparisonApp p F aF e he S) x.val,
    (ConcreteCategory.congr_hom (SSet.toTop.map_comp (comparisonApp p F aF e he S)
      (base p aF S)) x.val).symm.trans
      ((congrArg (fun k ↦ SSet.toTop.map k x.val) (comparison_base p F aF e he S)).trans
        x.property)⟩,
    Continuous.subtype_mk ((SSet.toTop.map (comparisonApp p F aF e he S)).hom.continuous.comp
      continuous_subtype_val) _⟩

theorem original_coordinate (S : Rig n) (x : Fib (F ⋙ SSet.toTop) S bF) (j : Crd S) :
    (StableAdams.ConnectiveComplexKTheory.Principalization.coord (factors p s hs aF bF)
      (fibreHomeo p s hs aF bF S (comparisonFibre p F aF e he bF S x)) j).val =
        SSet.toTop.map (e j.val) (SSet.toTop.map (F.map (retrS S j)) x.val) := by
  change SSet.toTop.map (SingletonFamily.coord p aF S j)
    (SSet.toTop.map (comparisonApp p F aF e he S) x.val) = _
  rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, comparison_coord,
    SSet.toTop.map_comp, ConcreteCategory.comp_apply]

end StableAdams.SectionedSmashFibration.SingletonFamily

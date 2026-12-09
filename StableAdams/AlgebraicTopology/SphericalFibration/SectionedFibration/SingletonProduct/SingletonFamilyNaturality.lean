module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.SingletonFamilyRealization
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberDiagram
import StableAdams.Tactic.Extensions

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

theorem map_coord {S T : Rig n} (f : S ⟶ T) (j : Crd T) :
    (diagram p s hs a).map f ≫ coord p a T j =
      if h : j.val.succ ∈ f.supp then coord p a S ⟨j.val, f.le_src h⟩
      else base p a S ≫ a j.val ≫ s j.val := by
  ext K x
  split_ifs with h
  · exact dite_eq_left h
  · exact dite_eq_right h

theorem real_map_coord {S T : Rig n} (f : S ⟶ T) (j : Crd T)
    (x : SSet.toTop.obj (obj p a S)) :
    SSet.toTop.map (coord p a T j) (SSet.toTop.map ((diagram p s hs a).map f) x) =
      if h : j.val.succ ∈ f.supp then
        SSet.toTop.map (coord p a S ⟨j.val, f.le_src h⟩) x
      else SSet.toTop.map (s j.val) (SSet.toTop.map (a j.val)
        (SSet.toTop.map (base p a S) x)) := by
  have h := congrArg (fun k ↦ SSet.toTop.map k x) (map_coord p s hs a f j)
  split_ifs at h ⊢ with hj
  · exact (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) x).symm.trans h
  · exact (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) x).symm.trans
      (h.trans ((ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) x).trans
        (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) _)))

variable (F : Rig n ⥤ SSet.{u}) (aF : ∀ i, F.obj (zero n) ⟶ C i)
  (e : ∀ i, F.obj (sing i) ⟶ E i)
  (he : ∀ i, e i ≫ p i = F.map (retr0 (sing i)) ≫ aF i)
  (hsec : ∀ i, F.map (incl0 (sing i)) ≫ e i = aF i ≫ s i)
  (bF : |F.obj (zero n)|)

def fibreToFactors :
    fibreDiagram (F ⋙ SSet.toTop) bF ⟶ Ffun (factors p s hs aF bF) where
  app S := TopCat.ofHom
    (((fibreHomeo p s hs aF bF S) : C(_, _)).comp (comparisonFibre p F aF e he bF S))
  naturality {S T} f := by
    apply ConcreteCategory.hom_ext
    intro x
    funext j
    apply Subtype.ext
    change SSet.toTop.map (coord p aF T j)
      (SSet.toTop.map (comparisonApp p F aF e he T) (SSet.toTop.map (F.map f) x.val)) =
        (if h : j.val.succ ∈ f.supp then
          fibreHomeo p s hs aF bF S (comparisonFibre p F aF e he bF S x)
            ⟨j.val, f.le_src h⟩
        else factorPoint p s hs aF bF j.val).val
    have hn := congrArg (fun k ↦ SSet.toTop.map k x.val)
      ((comparison p s hs F aF e he hsec).naturality f)
    simp only [SSet.toTop.map_comp, ConcreteCategory.comp_apply] at hn
    refine (congrArg (SSet.toTop.map (coord p aF T j)) hn).trans ?_
    rw [real_map_coord]
    split_ifs with h
    · rfl
    · exact congrArg (fun z ↦ SSet.toTop.map (s j.val) (SSet.toTop.map (aF j.val) z))
        (comparisonFibre p F aF e he bF S x).property

theorem fibreToFactors_coord (S : Rig n) (x : Fib (F ⋙ SSet.toTop) S bF) (j : Crd S) :
    (StableAdams.ConnectiveComplexKTheory.Principalization.coord (factors p s hs aF bF)
      ((fibreToFactors p s hs F aF e he hsec bF).app S x) j).val =
        SSet.toTop.map (e j.val) (SSet.toTop.map (F.map (retrS S j)) x.val) :=
  original_coordinate p s hs F aF e he bF S x j

variable (U : Rig n) (K : Finset (Finset (Fin (n + 1))))
  (hK : ∀ c ∈ K, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier)

end StableAdams.SectionedSmashFibration.SingletonFamily

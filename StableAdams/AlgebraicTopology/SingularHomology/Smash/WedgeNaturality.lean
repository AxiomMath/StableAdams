module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.WedgeHomology
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Set AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.BinaryCoordinateWedge

variable {A B A' B' : PSpace.{u}} (f : C(A.X, A'.X)) (g : C(B.X, B'.X))
  (hf : f A.pt = A'.pt) (hg : g B.pt = B'.pt)

def productMap : C(KSpace (A.X × B.X), KSpace (A'.X × B'.X)) :=
  ⟨fun p ↦ (f p.1, g p.2), continuous_toKSpace _
    ((f.continuous.comp (continuous_fst.comp (continuous_ofKSpace _))).prodMk
      (g.continuous.comp (continuous_snd.comp (continuous_ofKSpace _))))⟩

def map : C(Wedge A B, Wedge A' B') :=
  ⟨fun p ↦ ⟨productMap f g p.1, p.2.elim
    (fun h ↦ Or.inl (by change f p.1.1 = A'.pt; rw [h, hf]))
    (fun h ↦ Or.inr (by change g p.1.2 = B'.pt; rw [h, hg]))⟩,
    ((productMap f g).continuous.comp continuous_subtype_val).subtype_mk _⟩

def familyMap (i : Index.{u}) : C((family A B i).X, (family A' B' i).X) := by
  rcases i with ⟨i⟩
  cases i
  · exact g
  · exact f

variable [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]
  [UCompactlyGeneratedSpace.{u} A'.X] [UCompactlyGeneratedSpace.{u} B'.X]

theorem axis_naturality (i : Index.{u}) :
    (map f g hf hg).comp (axis A B i) = (axis A' B' i).comp (familyMap f g i) := by
  rcases i with ⟨i⟩
  cases i
  · apply ContinuousMap.ext
    intro x
    exact Subtype.ext (Prod.ext hf rfl)
  · apply ContinuousMap.ext
    intro x
    exact Subtype.ext (Prod.ext rfl hg)

variable [T2Space A.X] [T2Space B.X] [T2Space A'.X] [T2Space B'.X]
  (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X))
  (hA' : IsClosedHEP.{u} ({A'.pt} : Set A'.X)) (hB' : IsClosedHEP.{u} ({B'.pt} : Set B'.X))
  {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete Index.{u}) C] (R : C) (k : ℕ)

theorem positiveHomologyIso_naturality :
    Limits.Sigma.map (fun i ↦ ((singularHomologyFunctor C (k + 1)).obj R).map
      (TopCat.ofHom (familyMap f g i))) ≫ (positiveHomologyIso A' B' hA' hB' R k).hom =
    (positiveHomologyIso A B hA hB R k).hom ≫
      ((singularHomologyFunctor C (k + 1)).obj R).map (TopCat.ofHom (map f g hf hg)) := by
  apply Sigma.hom_ext
  intro i
  erw [Sigma.ι_map_assoc, ι_positiveHomologyIso_hom]
  erw [← Category.assoc, ι_positiveHomologyIso_hom]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact congrArg TopCat.ofHom (axis_naturality f g hf hg i).symm

include hA hB hA' hB' in
theorem isIso_homologyMap_map
    (h : ∀ i, IsIso (((singularHomologyFunctor C (k + 1)).obj R).map
      (TopCat.ofHom (familyMap f g i)))) :
    IsIso (((singularHomologyFunctor C (k + 1)).obj R).map
      (TopCat.ofHom (map f g hf hg))) := by
  letI := h
  have e := positiveHomologyIso_naturality f g hf hg hA hB hA' hB' R k
  have heq : ((singularHomologyFunctor C (k + 1)).obj R).map
      (TopCat.ofHom (map f g hf hg)) =
      (positiveHomologyIso A B hA hB R k).inv ≫
        Limits.Sigma.map (fun i ↦ ((singularHomologyFunctor C (k + 1)).obj R).map
          (TopCat.ofHom (familyMap f g i))) ≫ (positiveHomologyIso A' B' hA' hB' R k).hom := by
    rw [e, Iso.inv_hom_id_assoc]
  rw [heq]
  infer_instance

end StableAdams.ArithmeticFractureSquare.BinaryCoordinateWedge

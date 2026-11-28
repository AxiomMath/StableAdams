module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The actual collapse quotient of a unary row is its original total space. -/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

private theorem eq_zero_of_ssubset_sing {m : ℕ} (i : Fin m) {T : RS m}
    (hT : T.carrier ⊂ (sing i).carrier) : T = zeroRS m := by
  apply RigidSubset.ext
  refine Finset.Subset.antisymm (fun x hx => ?_) (zeroRS_le m T)
  have hx' := hT.le hx
  change x ∈ ({0, i.succ} : Finset (Fin (m + 1))) at hx'
  rcases Finset.mem_insert.mp hx' with h | h
  · subst x
    exact (zeroRS m).base_mem
  · have hi : i.succ ∈ T.carrier := Finset.mem_singleton.mp h ▸ hx
    exfalso
    apply (not_le_of_gt hT)
    intro y hy
    change y ∈ ({0, i.succ} : Finset (Fin (m + 1))) at hy
    rcases Finset.mem_insert.mp hy with hy | hy
    · exact hy.symm ▸ T.base_mem
    · exact (Finset.mem_singleton.mp hy).symm ▸ hi

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) (i : Fin m)

/-- The only pointed proper subrow of the unary row is its zero section. -/
theorem rUnion_sing_eq_range :
    rUnion X d J (sing i) = SSet.Subcomplex.range (rzsec X J (sing i)) := by
  apply le_antisymm _ (le_rUnion_zsec X d J (sing i))
  apply sup_le le_rfl
  apply iSup_le
  rintro ⟨T, hT⟩
  have e := eq_zero_of_ssubset_sing i hT.1
  subst T
  exact le_rfl

/-- The actual unary quotient arrow is an isomorphism. Its composite with
the quotient projection and its restriction to the section are the
identities already given by `rQuotMap_proj` and `rzsec_quotMap`. -/
theorem isIso_rQuotMap_sing : IsIso (rQuotMap X d J (sing i)) := by
  have h : IsIso (rUnionRetr X d J (sing i)) := by
    change IsIso ((rUnion X d J (sing i)).ι ≫ rretr X J (sing i))
    rw [rUnion_sing_eq_range X d J i]
    let s := rzsec X J (sing i)
    let q := (SSet.Subcomplex.range s).ι ≫ rretr X J (sing i)
    have hs : Mono s := mono_of_mono_fac (rzsec_rretr X J (sing i))
    have eqn : SSet.Subcomplex.toRange s ≫ q = 𝟙 _ := by
      change SSet.Subcomplex.toRange s ≫ (SSet.Subcomplex.range s).ι ≫ rretr X J (sing i) = _
      rw [← Category.assoc]
      exact rzsec_rretr X J (sing i)
    have : IsIso (SSet.Subcomplex.toRange s ≫ q) := eqn ▸ inferInstance
    exact IsIso.of_isIso_comp_left (SSet.Subcomplex.toRange s) q
  infer_instance

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Topology.Sheaves.Abelian
public import StableAdams.Topology.Sheaves.Leray.TwoRowSequence
import StableAdams.Topology.Sheaves.Cohomology.LocalLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sections of the degree-one cohomology sheaf `R¹`

For a complex `P^•` of abelian sheaves on a space with an exact
monomorphism `F ⟶ P⁰`, the degree-one cohomology sheaf `R¹ = Z¹ / B¹` (`TwoRow.rOne`) is the sheafification of
the presheaf of degree-one cohomology of sections:

* **`rOne_locally_cocycle`**: every section of `R¹` is, near every point, the class of a `1`-cocycle section of `P¹`;
* **`rOne_class_zero_locally`**: a `1`-cocycle section whose class in `R¹` vanishes is, near every point, a
  coboundary of a section of `P⁰`.

For `P = f_* Q^•` (`lerR`) the cocycle sections over `W` are the `Q¹`-cocycles on `f⁻¹W` (`kernel_section_lift`), i.e. the singular classes of `H¹(f⁻¹W; k)`, so these two statements present
`R¹ f_* k` as the sheafification of `W ↦ H¹(f⁻¹ W; k)` (`dirImPre`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.SheafComparison.TwoRow

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {Y : TopCat.{u}} (P : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ)
  {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} (η : F ⟶ P.X 0) (wη : η ≫ P.d 0 1 = 0)

/-- **Every section of `R¹` is locally the class of a `1`-cocycle.** -/
theorem rOne_locally_cocycle (W : Opens Y) (r : (rOne P η wη).obj.obj (op W)) (y : Y) (hy : y ∈ W) :
    ∃ (W' : Opens Y) (h : W' ≤ W), y ∈ W' ∧ ∃ z : (kernel (P.d 1 2)).obj.obj (op W'),
      (cokernel.π (bToZ P η wη)).hom.app (op W') z = (rOne P η wη).obj.map (homOfLE h).op r :=
  locally_surjective_of_epi (cokernel.π (bToZ P η wη)) W r y hy

/-- **A `1`-cocycle with vanishing class is locally a coboundary.** -/
theorem rOne_class_zero_locally (hex₀ : (ShortComplex.mk η (P.d 0 1) wη).Exact) (W : Opens Y)
    (z : (kernel (P.d 1 2)).obj.obj (op W)) (hz : (cokernel.π (bToZ P η wη)).hom.app (op W) z = 0) (y : Y)
    (hy : y ∈ W) :
    ∃ (W' : Opens Y) (h : W' ≤ W), y ∈ W' ∧ ∃ p : (P.X 0).obj.obj (op W'),
      (P.d 0 1).hom.app (op W') p = (kernel.ι (P.d 1 2)).hom.app (op W') ((kernel (P.d 1 2)).obj.map (homOfLE h).op z) := by
  obtain ⟨W₁, h₁, hy₁, β, hβ⟩ := locally_exact_of_exact.{u} (ses₂.{u, u+1} P η wη) (ses₂_shortExact.{u, u+1} P η wη hex₀).exact W z hz y hy
  obtain ⟨W₂, h₂, hy₂, p, hp⟩ := locally_surjective_of_epi (cokernel.π η) W₁ β y hy₁
  refine ⟨W₂, h₂.trans h₁, hy₂, p, ?_⟩
  have hcomp : cokernel.π η ≫ bToZ P η wη ≫ kernel.ι (P.d 1 2) = P.d 0 1 := by
    rw [bToZ_ι, cokernel.π_desc]
  have e1 := congrArg (fun φ => φ.hom.app (op W₂) p) hcomp
  rw [← e1]
  change (kernel.ι (P.d 1 2)).hom.app (op W₂) ((bToZ P η wη).hom.app (op W₂) ((cokernel.π η).hom.app (op W₂) p)) = _
  rw [hp]
  have n1 : (bToZ P η wη).hom.app (op W₂) ((bSh P η).obj.map (homOfLE h₂).op β) =
      (kernel (P.d 1 2)).obj.map (homOfLE h₂).op ((bToZ P η wη).hom.app (op W₁) β) := by
    change ((bSh P η).obj.map (homOfLE h₂).op ≫ (bToZ P η wη).hom.app (op W₂)) β =
      ((bToZ P η wη).hom.app (op W₁) ≫ (kernel (P.d 1 2)).obj.map (homOfLE h₂).op) β
    rw [NatTrans.naturality]
  have hβ' : (bToZ P η wη).hom.app (op W₁) β = (kernel (P.d 1 2)).obj.map (homOfLE h₁).op z := hβ
  rw [n1, hβ']
  change _ = (kernel.ι (P.d 1 2)).hom.app (op W₂) ((kernel (P.d 1 2)).obj.map ((homOfLE h₁).op ≫ (homOfLE h₂).op) z)
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison

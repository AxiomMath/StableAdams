module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.CoupledReplacement
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacementZeroSection
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Reconstruction
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.EmptyMatching
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.MatchingFibration
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Objectwise
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.MatchingCriterion
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reedy fibrancy of the coupled replacement

* `isIso_matchMap_of_isIso`: on `𝓕(𝐧)`, a diagram all of whose maps are invertible has invertible matching maps
  away from `{0}`; hence `reedyFib_of_isIso_target` (a map into such a diagram is a Reedy fibration when the source
  has Kan matching maps and the `{0}` component is a Kan fibration) and `reedyFib_of_isIso`;
* on `𝓕(𝐧)` at grade `I`, the zero-object diagram `zF ⋙ MS Y'_A` and `Ψ(cst 𝓑'_A)` have identity maps
  (`zF_rig`, `Z_iso`, `W_iso`; maps `{0} → {0}` are unique, `zero_hom_ext`);
* **`RX_reedyFib`**: `S ↦ RX_A(𝐧, I, S)` is Reedy fibrant — the restriction of `RX_A → Ψ(cst 𝓑'_A)` is the base
  change, in the Reedy model structure, of the Reedy fibration `MS Y'_A → zF ⋙ MS Y'_A` (Kan matching maps
  `Match.matchMap_rlp`, Kan restriction `res0_fib`), and `Ψ(cst 𝓑'_A)` is Reedy fibrant.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SectionedFibrationClassification.Reedy StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections SSet

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

variable {n : ℕ}

/-! ### Diagrams whose maps are isomorphisms -/

/-- **Matching maps at `S ≠ {0}` of a diagram all of whose maps are isomorphisms are isomorphisms.** -/
theorem isIso_matchMap_of_isIso (Z : RS n ⥤ SSet.{u}) (hZ : ∀ {S T : RS n} (g : S ⟶ T), IsIso (Z.map g))
    {S : RS n} (hS : S ≠ zeroRS n) : IsIso (matchMap (rsReedy n) Z S) := by
  let b₀ := matchZero hS
  have h0 := hZ b₀.hom
  refine ⟨⟨matchπ (rsReedy n) (restr (rsReedy n) Z ((rsReedy n).deg S)) le_rfl b₀ ≫ inv (Z.map b₀.hom),
    by rw [← Category.assoc, matchMap_matchπ]; exact IsIso.hom_inv_id _, ?_⟩⟩
  refine matching_hom_ext (rsReedy n) _ le_rfl fun b => ?_
  rw [Category.assoc, Category.assoc, matchMap_matchπ, Category.id_comp]
  let f : b ⟶ b₀ := ⟨retr (zeroRS_le n b.tgt), rfl, RigidSubset.hom_ext (by
    change b.hom.supp ∩ (zeroRS n).carrier = (zeroRS n).carrier
    exact Finset.inter_eq_right.2 ((zeroRS_le n b.tgt).trans
      (show b.tgt.carrier ⊆ b.hom.supp from (b.inv : b.hom.supp = b.tgt.carrier) ▸ subset_rfl)))⟩
  have hw : matchπ (rsReedy n) (restr (rsReedy n) Z ((rsReedy n).deg S)) le_rfl b ≫ Z.map f.hom =
      matchπ (rsReedy n) (restr (rsReedy n) Z ((rsReedy n).deg S)) le_rfl b₀ :=
    limit.w (matchDiag (rsReedy n) (le_refl ((rsReedy n).deg S)) ⋙ restr (rsReedy n) Z ((rsReedy n).deg S)) f
  have hb := hZ b.hom
  have hf := hZ f.hom
  have e : Z.map b₀.hom = Z.map b.hom ≫ Z.map f.hom := by rw [← Z.map_comp, f.w]
  rw [← hw]
  simp only [e, IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [IsIso.hom_inv_id, Category.comp_id]

/-- **A map into a diagram with invertible maps is a Reedy fibration** when the source has Kan matching maps and
the component at `{0}` is a Kan fibration. -/
theorem reedyFib_of_isIso_target {X Z : RS n ⥤ SSet.{u}} (f : X ⟶ Z)
    (hZ : ∀ {S T : RS n} (g : S ⟶ T), IsIso (Z.map g))
    (hX : ∀ S, SSet.modelCategoryQuillen.J.rlp (matchMap (rsReedy n) X S))
    (h0 : SSet.modelCategoryQuillen.J.rlp (f.app (zeroRS n))) :
    Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) f := by
  intro S
  rw [← HomotopicalAlgebra.fibration_iff, SSet.modelCategoryQuillen.fibration_iff]
  by_cases hS : S = zeroRS n
  · subst hS
    rw [KanLimU.J_rlp_relMatch_iff_of_isEmpty (r := rsReedy n)]
    exact h0
  · have := isIso_matchMap_of_isIso Z hZ hS
    rw [← KanLim.J_rlp_comp_iso_iff _ (pullback.snd _ _), relMatch_snd]
    exact hX S

/-- **A diagram with invertible maps and Kan value at `{0}` is Reedy fibrant.** -/
theorem reedyFib_of_isIso (W : RS n ⥤ SSet.{u}) (hW : ∀ {S T : RS n} (g : S ⟶ T), IsIso (W.map g))
    [SSet.KanComplex (W.obj (zeroRS n))] :
    Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from W) := by
  refine reedyFib_of_matchMap _ fun S => ?_
  by_cases hS : S = zeroRS n
  · subst hS
    exact (KanLim.kanComplex_iff_of_isTerminal _ (KanLimU.isTerminalMatchF _)).1 inferInstance
  · have := isIso_matchMap_of_isIso W hW hS
    exact MorphismProperty.rlp_of_isIso _ _

/-! ### The restricted replacement is Reedy fibrant -/

/-- Maps `{0} → {0}` of `𝓕(𝐧)` are unique. -/
theorem zero_hom_ext (f g : zeroRS n ⟶ zeroRS n) : f = g := by
  have hf : f.supp = (zeroRS n).carrier :=
    Finset.Subset.antisymm f.le_src (Finset.singleton_subset_iff.2 f.base_mem)
  have hg : g.supp = (zeroRS n).carrier :=
    Finset.Subset.antisymm g.le_src (Finset.singleton_subset_iff.2 g.base_mem)
  exact RigidSubset.hom_ext (hf.trans hg.symm)

variable (A : RigSObj.{u}) (n) (I : Vec n)

theorem zF_rig {S T : RS n} (g : S ⟶ T) : zF.map ((PtDiag.rigF n I).map g) = 𝟙 _ := by
  change rigC I (incl (zeroRS_le n S)) ≫ rigC I g ≫ rigC I (retr (zeroRS_le n T)) = 𝟙 (RigC.mk ⟨n, I, zeroRS n⟩)
  rw [rig_comp, rig_comp, zero_hom_ext (incl (zeroRS_le n S) ≫ g ≫ retr (zeroRS_le n T)) (𝟙 _), rig_id]

theorem Z_iso {S T : RS n} (g : S ⟶ T) : IsIso ((PtDiag.rigF n I ⋙ MSZF.obj A).map g) := by
  have : IsIso (zF.map ((PtDiag.rigF n I).map g)) :=
    @Eq.subst _ (fun z : zF.obj ((PtDiag.rigF n I).obj S) ⟶ zF.obj ((PtDiag.rigF n I).obj T) => IsIso z) _ _
      (zF_rig n I g).symm (IsIso.id _)
  exact Functor.map_isIso (Holim.MS (Y'F.obj A)) (zF.map ((PtDiag.rigF n I).map g))

theorem W_iso {S T : RS n} (g : S ⟶ T) : IsIso ((PtDiag.rigF n I ⋙ BcF.obj A).map g) := by
  exact @Eq.subst _ (fun z : (Psi (cstObj (Bp A))).obj (RigC.mk ⟨n, I, S⟩) ⟶
      (Psi (cstObj (Bp A))).obj (RigC.mk ⟨n, I, T⟩) => IsIso z) _ _ (Psi_cst_rig (Bp A) I g).symm (IsIso.id _)

theorem pb_rig : IsPullback (Functor.whiskerLeft (PtDiag.rigF n I) ((pullback.fst res0F q0F).app A))
    (Functor.whiskerLeft (PtDiag.rigF n I) ((pullback.snd res0F q0F).app A))
    (Functor.whiskerLeft (PtDiag.rigF n I) (res0F.app A)) (Functor.whiskerLeft (PtDiag.rigF n I) (q0F.app A)) :=
  (IsPullback.of_hasPullback res0F q0F).map ((evaluation _ _).obj A ⋙ (Functor.whiskeringLeft _ _ _).obj (PtDiag.rigF n I))

/-- **The coupled replacement restricted to `𝓕(𝐧)` at grade `I` is Reedy fibrant.** -/
theorem RX_reedyFib :
    Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from (PtDiag.rigF n I ⋙ RXF.obj A)) := by
  have hf : Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (Functor.whiskerLeft (PtDiag.rigF n I) (res0F.app A)) :=
    reedyFib_of_isIso_target _ (Z_iso n A I) (fun S => Match.matchMap_rlp I (Y'F.obj A) S)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (res0_fib A _))
  have : SSet.KanComplex ((PtDiag.rigF n I ⋙ BcF.obj A).obj (zeroRS n)) := Bc_kan A _
  have hW := reedyFib_of_isIso (PtDiag.rigF n I ⋙ BcF.obj A) (W_iso n A I)
  have hsnd : (fibrations (ReedyDiagram (rsReedy n) SSet.{u}))
      (Functor.whiskerLeft (PtDiag.rigF n I) ((pullback.snd res0F q0F).app A)) :=
    MorphismProperty.of_isPullback (P := fibrations (ReedyDiagram (rsReedy n) SSet.{u})) (pb_rig n A I) hf
  rw [show terminal.from (PtDiag.rigF n I ⋙ RXF.obj A) =
    Functor.whiskerLeft (PtDiag.rigF n I) ((pullback.snd res0F q0F).app A) ≫ terminal.from _ from terminal.hom_ext _ _]
  exact (fibrations (ReedyDiagram (rsReedy n) SSet.{u})).comp_mem _ _ hsnd hW

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

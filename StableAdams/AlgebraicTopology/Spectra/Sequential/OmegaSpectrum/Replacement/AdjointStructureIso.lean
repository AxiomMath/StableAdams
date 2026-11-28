module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.StructureMap
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.SingularLoopIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The structure isomorphisms `βₙ : Q Eₙ ≅ Ωₛ Q Eₙ₊₁`

The adjoint structure map `Q Eₙ → Ωₛ Q Eₙ₊₁` of the spectrum `Q E` is an isomorphism: it is the
composite of the shift isomorphism `colim_i A_{n,i} ≅ colim_i A_{n,i+1}` (the shift `i ↦ i + 1`
is final), the colimit of the isomorphisms
`A_{n,i+1} = Sing Ω (Ωⁱ |E_{n+1+i}|) ≅ Ωₛ Sing Ωⁱ |E_{n+1+i}| = Ωₛ A_{n+1,i}` (the loop
comparison `ν`), and the isomorphism `colim_i Ωₛ A_{n+1,i} ≅ Ωₛ colim_i A_{n+1,i}` (the circle is
finite).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Spectrum

open PtTop LoopComparison

variable (E : Spectrum.{u})

/-- The shift `i ↦ i + 1` of `ℕ`. -/
abbrev shiftFunctor : ℕ ⥤ ℕ := (show Monotone (· + 1 : ℕ → ℕ) from fun _ _ h => Nat.add_le_add_right h 1).functor

instance shiftFunctor_final : shiftFunctor.Final := by
  rw [Monotone.final_functor_iff]
  exact fun j => ⟨j, by omega⟩

lemma shift_map_succ (n i : ℕ) :
    (shiftFunctor ⋙ E.qDiagram n).map (homOfLE (Nat.le_add_right i 1)) = E.qTrans n (i + 1) := by
  change (E.qDiagram n).map (homOfLE (Nat.add_le_add_right (Nat.le_add_right i 1) 1)) = _
  rw [show (homOfLE (Nat.add_le_add_right (Nat.le_add_right i 1) 1) : i + 1 ⟶ i + 1 + 1) =
    homOfLE (Nat.le_add_right (i + 1) 1) from Subsingleton.elim _ _]
  exact E.qDiagram_map_succ n (i + 1)

/-- The isomorphism `A_{n,i+1} ≅ Ωₛ A_{n+1,i}`. -/
noncomputable def betaTermHom (n i : ℕ) :
    E.qTerm n (i + 1) ⟶ PtSSet.mapObj ptCircle (E.qTerm (n + 1) i) :=
  E.bLoop (n + i + 1) i ≫ PtSSet.mapObjMap (E.castB (by omega : n + i + 1 = n + 1 + i) i)

lemma isIso_mapObjMap_castB {j j' : ℕ} (h : j = j') (i : ℕ) :
    IsIso (PtSSet.mapObjMap (A := ptCircle) (E.castB h i)) := by
  subst h
  change IsIso ((PtSSet.mapFunctor ptCircle).map (E.castB rfl i))
  simp only [castB, eqToHom_refl, CategoryTheory.Functor.map_id]
  infer_instance

lemma isIso_bLoop (j i : ℕ) : IsIso (E.bLoop j i) :=
  IsIso.comp_isIso' inferInstance (isIso_nu _)

instance (n i : ℕ) : IsIso (E.betaTermHom n i) :=
  IsIso.comp_isIso' (E.isIso_bLoop _ _) (E.isIso_mapObjMap_castB (by omega : n + i + 1 = n + 1 + i) i)

lemma betaTermHom_naturality (n i : ℕ) :
    E.qTrans n (i + 1) ≫ E.betaTermHom n (i + 1) =
      E.betaTermHom n i ≫ PtSSet.mapObjMap (E.qTrans (n + 1) i) := by
  have sq := E.bTrans_bLoop (n + i + 1) i
  have c := E.castB_bTrans (by omega : n + i + 1 = n + 1 + i) i
  unfold betaTermHom
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ PtSSet.mapObjMap (E.castB (by omega :
    n + (i + 1) + 1 = n + 1 + (i + 1)) (i + 1))) sq) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (E.bLoop (n + i + 1) i ≫ ·) ?_
  exact congrArg PtSSet.mapObjMap c.symm

/-- The natural transformation `A_{n,•+1} ⟶ Ωₛ A_{n+1,•}`. -/
noncomputable def betaNat (n : ℕ) :
    shiftFunctor ⋙ E.qDiagram n ⟶ E.qDiagram (n + 1) ⋙ PtSSet.mapFunctor ptCircle :=
  NatTrans.ofSequence (E.betaTermHom n) (fun i => by
    refine Eq.trans (congrArg (· ≫ E.betaTermHom n (i + 1)) (E.shift_map_succ n i)) ?_
    refine Eq.trans (E.betaTermHom_naturality n i) ?_
    exact congrArg (E.betaTermHom n i ≫ ·)
      (congrArg PtSSet.mapObjMap (E.qDiagram_map_succ (n + 1) i).symm))

instance (n : ℕ) : IsIso (E.betaNat n) := by
  have : ∀ i, IsIso ((E.betaNat n).app i) := fun i => inferInstanceAs (IsIso (E.betaTermHom n i))
  exact NatIso.isIso_of_isIso_app _

lemma qStructAdj_eq (n : ℕ) :
    E.qStructAdj n = inv (colimit.pre (E.qDiagram n) shiftFunctor) ≫
      colimMap (E.betaNat n) ≫ colimit.post (E.qDiagram (n + 1)) (PtSSet.mapFunctor ptCircle) := by
  apply colimit.hom_ext
  intro i
  have h1 : colimit.ι (E.qDiagram n) i ≫ inv (colimit.pre (E.qDiagram n) shiftFunctor) =
      (E.qDiagram n).map (homOfLE (Nat.le_add_right i 1)) ≫
        colimit.ι (shiftFunctor ⋙ E.qDiagram n) i := by
    rw [IsIso.comp_inv_eq, Category.assoc, colimit.ι_pre]
    exact (colimit.w (E.qDiagram n) _).symm
  have h2 : colimit.ι (E.qDiagram n) i ≫ inv (colimit.pre (E.qDiagram n) shiftFunctor) ≫
      colimMap (E.betaNat n) ≫ colimit.post (E.qDiagram (n + 1)) (PtSSet.mapFunctor ptCircle) =
      (E.qDiagram n).map (homOfLE (Nat.le_add_right i 1)) ≫ (E.betaNat n).app i ≫
        (PtSSet.mapFunctor ptCircle).map (colimit.ι (E.qDiagram (n + 1)) i) := by
    rw [← Category.assoc, h1]
    simp only [Category.assoc, ι_colimMap_assoc, colimit.ι_post]
  refine Eq.trans (E.ι_qStructAdj n i) (Eq.trans ?_ h2.symm)
  refine Eq.trans ?_ (congrArg (· ≫ (E.betaNat n).app i ≫
    (PtSSet.mapFunctor ptCircle).map (colimit.ι (E.qDiagram (n + 1)) i))
      (E.qDiagram_map_succ n i).symm)
  change E.bTrans (n + i) i ≫ E.bLoop (n + i + 1) i ≫
      PtSSet.mapObjMap (E.castB _ i) ≫ PtSSet.mapObjMap (colimit.ι (E.qDiagram (n + 1)) i) =
    E.bTrans (n + i) i ≫ (E.bLoop (n + i + 1) i ≫ PtSSet.mapObjMap (E.castB _ i)) ≫
      PtSSet.mapObjMap (colimit.ι (E.qDiagram (n + 1)) i)
  rw [Category.assoc]

/-- **The structure isomorphisms**: `Q Eₙ → Ωₛ Q Eₙ₊₁` is an isomorphism. -/
instance isIso_qStructAdj (n : ℕ) : IsIso (E.qStructAdj n) := by
  rw [qStructAdj_eq]
  have := isIso_colimit_post_mapFunctor (E.qDiagram (n + 1))
  have h0 : IsIso (colimit.pre (E.qDiagram n) shiftFunctor) :=
    Functor.Final.colimit_pre_isIso (F := shiftFunctor) (G := E.qDiagram n)
  exact IsIso.comp_isIso' (@IsIso.inv_isIso _ _ _ _ _ h0) (IsIso.comp_isIso' inferInstance this)

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory

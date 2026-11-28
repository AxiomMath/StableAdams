module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.NerveDiagram
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal

@[expose] public section

/-!
# The singular diagram of the forward rigid sections

This file supplies the
concrete maps used by the generic Γ-space-with-rigid-sections interface, for the forward rigid sections `𝓜_I^S(A)` of continuous
fixed-smash action data. Here `sdiag Z = diag (Z ⋙ Sing)` is the singular diagonal of a simplicial space.

* `rigidSingDiagram P I : 𝓕(A) ⥤ SSet`, `S ↦ diag Sing N 𝓜_I^S(A)`. A morphism with support `U` acts
  by the reset `r_U`.
* `rigidEmb S : rigidSingDiagram S ⟶ fullSing`, the inclusion into the singular diagonal of the full
  forward May category, and `rigidProj S`, the lowering. `rigidEmb_proj` gives `ι ≫ r = 1`, so
  `rigidEmb` is a split monomorphism (`mono_rigidEmb`).
* `rigidEmb_natural`: for `f : S ⟶ T` with support `U`, `F(f) ≫ ι_T = ι_S ≫ sdiag(r_U)`; raising
  (`direct`) morphisms commute with the embeddings (`rigidEmb_incl`).
* `isIso_rigidEmb_top`: full support `S = A` is all of `fullSing`.
* pointed maps `d : A → B`: `reindex_rigidEmb` (lifts through the embeddings) and the lowering
  square `reindex_lower_sing`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.KBar
  StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

/-- The singular diagonal `Z ↦ diag (Z ⋙ Sing)` of simplicial spaces. -/
def sdiag : (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ diag

section Generic

variable {X Y Y' Z : KArrowCat.{u}}

theorem sdiag_comp_eq (Φ : KArrowFunctor X Y) (Ψ : KArrowFunctor Y Z) (Φ' : KArrowFunctor X Y')
    (Ψ' : KArrowFunctor Y' Z) (h : compK Φ Ψ = compK Φ' Ψ') :
    sdiag.map Φ.nerveMap ≫ sdiag.map Ψ.nerveMap = sdiag.map Φ'.nerveMap ≫ sdiag.map Ψ'.nerveMap := by
  rw [← sdiag.map_comp, ← sdiag.map_comp, ← nerveMap_compK, ← nerveMap_compK, h]

theorem sdiag_comp_eq_one (Φ : KArrowFunctor X Y) (Ψ : KArrowFunctor Y Z) (Φ' : KArrowFunctor X Z)
    (h : compK Φ Ψ = Φ') : sdiag.map Φ.nerveMap ≫ sdiag.map Ψ.nerveMap = sdiag.map Φ'.nerveMap := by
  rw [← sdiag.map_comp, ← nerveMap_compK, h]

theorem sdiag_comp_id (Φ : KArrowFunctor X Y) (Ψ : KArrowFunctor Y X) (h : compK Φ Ψ = idF X) :
    sdiag.map Φ.nerveMap ≫ sdiag.map Ψ.nerveMap = 𝟙 _ := by
  rw [← sdiag.map_comp, ← nerveMap_compK, h, nerveMap_idF, sdiag.map_id]

end Generic

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {I : NatGrade A a₀}

variable (P I) in
/-- **The rigid singular-diagonal diagram** `S ↦ diag Sing N 𝓜_I^S(A)` on `𝓕(A)`. -/
def rigidSingDiagram : RigidSubset A a₀ ⥤ SSet.{u} := rigidNerveDiagram P I ⋙ sdiag

variable (P I) in
/-- The singular diagonal of the full forward May category. -/
def fullSing : SSet.{u} := sdiag.obj (fwdK P I).internalNerve

variable (P I) in
/-- The embedding of a rigid section. -/
def rigidEmb (S : RigidSubset A a₀) : (rigidSingDiagram P I).obj S ⟶ fullSing P I :=
  sdiag.map (inclFwd P I S).nerveMap

variable (P I) in
/-- The lowering projection onto a rigid section. -/
def rigidProj (S : RigidSubset A a₀) : fullSing P I ⟶ (rigidSingDiagram P I).obj S :=
  sdiag.map (lowerFwd P I S).nerveMap

/-- **`ι_S ≫ r_S = 1`.** -/
theorem rigidEmb_proj (S : RigidSubset A a₀) : rigidEmb P I S ≫ rigidProj P I S = 𝟙 _ :=
  sdiag_comp_id _ _ (compK_incl_lower S)

instance mono_rigidEmb (S : RigidSubset A a₀) : Mono (rigidEmb P I S) :=
  ⟨fun g h e => by simpa [Category.assoc, rigidEmb_proj] using congrArg (· ≫ rigidProj P I S) e⟩

/-- **The rigid maps along the embeddings**: `F(f) ≫ ι_T = ι_S ≫ sdiag(r_U)`. -/
theorem rigidEmb_natural {S T : RigidSubset A a₀} (f : S ⟶ T) :
    (rigidSingDiagram P I).map f ≫ rigidEmb P I T =
      rigidEmb P I S ≫ sdiag.map (resetFwdK P I (suppRS f)).nerveMap := by
  have e : compK (rigMap P I f) (inclFwd P I T) = compK (inclFwd P I S) (resetFwdK P I (suppRS f)) :=
    kfext (fun _ => rfl) fun _ => rfl
  exact sdiag_comp_eq _ _ _ _ e

/-- Raising commutes with the embeddings. -/
theorem rigidEmb_incl {S T : RigidSubset A a₀} (h : S.carrier ⊆ T.carrier) :
    (rigidSingDiagram P I).map (RigidSubset.incl h) ≫ rigidEmb P I T = rigidEmb P I S := by
  rw [rigidEmb_natural]
  have e : compK (inclFwd P I S) (resetFwdK P I (suppRS (RigidSubset.incl h))) = inclFwd P I S :=
    kfext (fun a => a.2) fun f => resetMor_of_fixed S f.1 f.2.1 f.2.2
  exact sdiag_comp_eq_one _ _ _ e

/-- **Full support**: the rigid section at `S = A` is the whole singular diagonal. -/
theorem isIso_rigidEmb_top : IsIso (rigidEmb P I (rTop : RigidSubset A a₀)) := by
  refine ⟨⟨rigidProj P I rTop, rigidEmb_proj rTop, ?_⟩⟩
  have e : compK (lowerFwd P I rTop) (inclFwd P I rTop) = idF _ :=
    kfext (fun a => resetFwd_rTop a) fun f => resetMor_of_fixed _ f (resetFwd_rTop _) (resetFwd_rTop _)
  exact sdiag_comp_id _ _ e

/-! ### Pointed maps -/

section Reindex

variable {B : Type} [DecidableEq B] [Fintype B] (d : A → B) (b₀ : B)

/-- **Pointed-map lifts through the embeddings**: `d^*` restricted to `S` then `ι` is `ι` then `d^*`. -/
theorem reindex_rigidEmb (S : RigidSubset A a₀) :
    sdiag.map (reindexFwdK P I d b₀ S).nerveMap ≫ rigidEmb P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S) =
      rigidEmb P I S ≫ sdiag.map (reindexK (P := P) d b₀ rfl).nerveMap := by
  exact sdiag_comp_eq _ _ _ _ (kfext (fun _ => rfl) fun _ => rfl)

/-- **Lowering square** for pointed maps (reset naturality `reindexOb_resetFwd`). -/
theorem reindex_lower_sing (S : RigidSubset A a₀) :
    rigidProj P I S ≫ sdiag.map (reindexFwdK P I d b₀ S).nerveMap =
      sdiag.map (reindexK (P := P) d b₀ rfl).nerveMap ≫
        rigidProj P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S) := by
  exact sdiag_comp_eq _ _ _ _ (compK_reindex_lower d b₀ S)

end Reindex

end StableAdams.ConnectiveComplexKTheory.ForwardMay

module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapActionNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.CoordinateFunctorComp
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Functoriality of the fixed-grading May maps in the pointed map
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {m n p : ℕ}

/-! ### Images of gradings -/

lemma pre_eq_biUnion (d : PtMap m n) (S : Finset (Fin n)) : d.pre S = S.biUnion fun v => d.pre {v} := by
  ext t; simp

lemma muI_pre (I : Fin m → ℕ) (d : PtMap m n) (S : Finset (Fin n)) :
    muI I (d.pre S) = ∑ v ∈ S, muI I (d.pre {v}) := by
  unfold muI
  rw [pre_eq_biUnion, Finset.sum_biUnion]
  intro v _ w _ hvw
  exact d.pre_disjoint (Finset.disjoint_singleton.2 hvw)

lemma imgGrading_comp (I : Fin m → ℕ) (d : PtMap m n) (e : PtMap n p) :
    imgGrading I (d.comp e) = imgGrading (imgGrading I d) e := by
  funext u
  show muI I ((d.comp e).pre {u}) = muI (imgGrading I d) (e.pre {u})
  rw [PtMap.pre_comp, muI_pre]
  rfl

lemma imgGrading_id (I : Fin m → ℕ) : imgGrading I (PtMap.id m) = I := by
  funext u
  show muI I ((PtMap.id m).pre {u}) = I u
  rw [PtMap.pre_id]
  simp [muI]

/-! ### Transport along equalities of gradings -/

lemma fixedObEquiv_symm_eqToHom {J J' : Fin n → ℕ} (h : J = J') (o : T ⟶ P.OI J s) :
    ((fixedObEquiv P s T J').symm (o ≫ eqToHom (congrArg (fun J => P.OI J s) h))).1 =
      ((fixedObEquiv P s T J).symm o).1 := by
  subst h; simp

lemma fixedMorEquiv_symm_eqToHom {J J' : Fin n → ℕ} (h : J = J') (q : T ⟶ P.OI J s ⊗ P.KI J) :
    ((fixedMorEquiv P s T J').symm (q ≫ eqToHom (congrArg (fun J => P.OI J s ⊗ P.KI J) h))).1 =
      ((fixedMorEquiv P s T J).symm q).1 := by
  subst h; simp

lemma eqToHom_OIK_snd {J J' : Fin n → ℕ} (h : J = J') :
    eqToHom (congrArg (fun J => P.OI J s ⊗ P.KI J) h) ≫ snd _ _ = snd _ _ ≫ eqToHom (congrArg P.KI h) := by
  subst h; simp

/-! ### Functoriality of `F_d` and `Φ_d` -/

variable (I : Fin m → ℕ) (d : PtMap m n) (e : PtMap n p)

theorem Fd_comp :
    Fd P s I d ≫ Fd P s (imgGrading I d) e =
      Fd P s I (d.comp e) ≫ eqToHom (congrArg (fun J => P.OI J s) (imgGrading_comp I d e)) := by
  apply (fixedObEquiv P s _ _).symm.injective
  apply Subtype.ext
  rw [fixedObEquiv_symm_eqToHom (imgGrading_comp I d e), ← gammaFixedOb_symm, ← Category.id_comp (Fd P s I d),
    ← gammaFixedOb_symm,
    ← Category.id_comp (Fd P s I (d.comp e)), ← gammaFixedOb_symm]
  exact (MayOb.reindex_comp _ _ _).symm

theorem Fd_id : Fd P s I (PtMap.id m) = eqToHom (congrArg (fun J => P.OI J s) (imgGrading_id I).symm) := by
  apply (fixedObEquiv P s _ _).symm.injective
  apply Subtype.ext
  rw [← Category.id_comp (eqToHom _), fixedObEquiv_symm_eqToHom (imgGrading_id I).symm,
    ← Category.id_comp (Fd P s I _), ← gammaFixedOb_symm]
  exact MayOb.reindex_id _

theorem Φd_comp :
    Φd P s I d ≫ Φd P s (imgGrading I d) e =
      Φd P s I (d.comp e) ≫ eqToHom (congrArg (fun J => P.OI J s ⊗ P.KI J) (imgGrading_comp I d e)) := by
  apply (fixedMorEquiv P s _ _).symm.injective
  apply Subtype.ext
  rw [fixedMorEquiv_symm_eqToHom (imgGrading_comp I d e), ← gammaFixedMor_symm, ← Category.id_comp (Φd P s I d),
    ← gammaFixedMor_symm,
    ← Category.id_comp (Φd P s I (d.comp e)), ← gammaFixedMor_symm]
  exact (MayMor.reindex_comp' _ _ _).symm

theorem Φd_id :
    Φd P s I (PtMap.id m) = eqToHom (congrArg (fun J => P.OI J s ⊗ P.KI J) (imgGrading_id I).symm) := by
  apply (fixedMorEquiv P s _ _).symm.injective
  apply Subtype.ext
  rw [← Category.id_comp (eqToHom _), fixedMorEquiv_symm_eqToHom (imgGrading_id I).symm,
    ← Category.id_comp (Φd P s I _), ← gammaFixedMor_symm]
  exact MayMor.reindex_id' _

lemma lift_fst_Hd : lift (fst _ _ ≫ Fd P s I d) (Hd P s I d) = Φd P s I d := by
  have := lift_Φd (P := P) (s := s) (I := I) d (fst _ _) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at this
  exact this.symm

lemma Hd_comp :
    lift (fst _ _ ≫ Fd P s I d) (Hd P s I d) ≫ Hd P s (imgGrading I d) e =
      Hd P s I (d.comp e) ≫ eqToHom (congrArg P.KI (imgGrading_comp I d e)) := by
  rw [lift_fst_Hd, Hd, Hd, ← Category.assoc, Φd_comp, Category.assoc, eqToHom_OIK_snd (imgGrading_comp I d e),
    ← Category.assoc]

lemma Hd_id : Hd P s I (PtMap.id m) = snd _ _ ≫ eqToHom (congrArg P.KI (imgGrading_id I).symm) := by
  rw [Hd, Φd_id, eqToHom_OIK_snd (imgGrading_id I).symm]

/-! ### The diagonal action nerves -/

variable (P) in
/-- The diagonal of the represented action nerve of `K_J` on `O_J`. -/
noncomputable abbrev diagN (J : Fin n → ℕ) : SimplexCategoryᵒᵖ ⥤ Over B :=
  bisimplicialDiag.obj (actionBisimplicial (actSimp P J Finset.univ))

lemma simpCoord_ext {X : SimplicialObject (Over B)} {G : Over B} [GrpObj G] {A : SimplicialRightAct X G}
    {J : Fin n → ℕ} {Ψ Ψ' : SimplicialCoordFunctor A (actSimp P J Finset.univ)}
    (hF : ∀ s, (Ψ'.Φ s).F = (Ψ.Φ s).F) (hL : ∀ s, (Ψ'.Φ s).L = (Ψ.Φ s).L) : Ψ' = Ψ := by
  cases Ψ; cases Ψ'
  congr
  funext s
  exact InternalCoordFunctor.ext' (hF s) (hL s)

set_option maxHeartbeats 2000000 in
/-- Transport of a simplicial coordinate functor along an equality of target gradings. -/
lemma diagHom_cast {X : SimplicialObject (Over B)} {G : Over B} [GrpObj G] {A : SimplicialRightAct X G}
    {J J' : Fin n → ℕ} (h : J = J') (Ψ : SimplicialCoordFunctor A (actSimp P J Finset.univ))
    (Ψ' : SimplicialCoordFunctor A (actSimp P J' Finset.univ))
    (hF : ∀ s, (Ψ'.Φ s).F = (Ψ.Φ s).F ≫ eqToHom (congrArg (fun J => P.OI J s) h))
    (hL : ∀ s, (Ψ'.Φ s).L = (Ψ.Φ s).L ≫ eqToHom (congrArg P.KI h)) :
    Ψ'.diagHom = Ψ.diagHom ≫ eqToHom (congrArg (diagN P) h) := by
  subst h
  have : Ψ' = Ψ := simpCoord_ext (fun s => (hF s).trans (Category.comp_id _))
    (fun s => (hL s).trans (Category.comp_id _))
  subst this
  exact (Category.comp_id _).symm

set_option maxHeartbeats 2000000 in
/-- The May maps on diagonal action nerves are
functorial in the pointed map, up to the transport of gradings. -/
theorem diagHom_comp :
    (fdSimpCoord P I d).diagHom ≫ (fdSimpCoord P (imgGrading I d) e).diagHom =
      (fdSimpCoord P I (d.comp e)).diagHom ≫ eqToHom (congrArg (diagN P) (imgGrading_comp I d e)) := by
  rw [← SimplicialCoordFunctor.diagHom_comp]
  exact diagHom_cast (imgGrading_comp I d e) _ _ (fun s => Fd_comp I d e) (fun s => Hd_comp I d e)

set_option maxHeartbeats 2000000 in
/-- The May maps of the identity pointed map act as the identity on diagonal action nerves. -/
theorem diagHom_id :
    (fdSimpCoord P I (PtMap.id m)).diagHom = eqToHom (congrArg (diagN P) (imgGrading_id I).symm) := by
  have := diagHom_cast (imgGrading_id I).symm (SimplicialCoordFunctor.id (actSimp P I Finset.univ))
    (fdSimpCoord P I (PtMap.id m)) (fun s => by
      exact (Fd_id I).trans (Category.id_comp _).symm) (fun s => Hd_id I)
  rw [this, SimplicialCoordFunctor.diagHom_id, Category.id_comp]

set_option maxHeartbeats 2000000 in
variable (P) in
/-- The May map on diagonal action nerves, `Δ ∘ N 𝒜_I ⟶ Δ ∘ N 𝒜_{d_* I}`. -/
noncomputable def diagMap : diagN P I ⟶ diagN P (imgGrading I d) := (fdSimpCoord P I d).diagHom

set_option maxHeartbeats 2000000 in
theorem diagMap_comp :
    diagMap P I d ≫ diagMap P (imgGrading I d) e =
      diagMap P I (d.comp e) ≫ eqToHom (congrArg (diagN P) (imgGrading_comp I d e)) :=
  diagHom_comp I d e

set_option maxHeartbeats 2000000 in
theorem diagMap_id : diagMap P I (PtMap.id m) = eqToHom (congrArg (diagN P) (imgGrading_id I).symm) :=
  diagHom_id I

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories

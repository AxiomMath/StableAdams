/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
public import Mathlib.Tactic.Lemma
public import StableAdams.Topology.Sheaves.DirectImage.InverseImageStalk
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stalks of a morphism into a pushforward and of its adjoint

Let `i : Z ⟶ X`, and let `φ : F ⟶ i_* G` be a morphism of sheaves, with adjoint `φ^♭ : i^* F ⟶ G`
under `oAdj i`.

* `pushStalk_germ_gen`: the germ formula. `stalkPushforward` after the stalk of `φ` at `i z` sends
  the germ of a section `s` over `V` to the germ at `z` of `φ(s)` over `i⁻¹ V`;
* **`pullStalk_bijective_iff_gen`**: the stalk of `φ^♭` at `z` is bijective iff
  `stalkPushforward ∘ stalk(φ)` is.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial
 StableAdams.EtaleHomotopyType.FiniteAnalytic
 AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {Z X : TopCat.{0}} (i : Z ⟶ X) {F : OSh X} {G : OSh Z} (φ : F ⟶ (oPush i).obj G)

/-- The germ formula for a morphism into a pushforward. -/
lemma pushStalk_germ_gen (z : Z) (V : Opens X) (hV : i z ∈ V) (s : F.obj.obj (op V)) :
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i G.obj z
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i z)).map φ.hom (TopCat.Presheaf.germ F.obj V (i z) hV s)) =
      TopCat.Presheaf.germ G.obj ((Opens.map i).obj V) z hV (φ.hom.app (op V) s) := by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ V (i z) hV φ.hom
  have h2 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} i G.obj V z hV
  have L : TopCat.Presheaf.germ F.obj V (i z) hV ≫ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i z)).map φ.hom ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i G.obj z) =
      φ.hom.app (op V) ≫ TopCat.Presheaf.germ G.obj ((Opens.map i).obj V) z hV :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
  exact congrArg (fun ψ => (ConcreteCategory.hom ψ) s) L

/-- **Stalk bijectivity of the adjoint** is that of `stalkPushforward ∘ stalk(φ)`. -/
theorem pullStalk_bijective_iff_gen (z : Z) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map
        (((oAdj i).homEquiv F G).symm φ).hom) ↔
      Function.Bijective (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i G.obj z ∘
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i z)).map φ.hom) := by
  have hu : Function.Bijective (uStalkTop i F z) := ConcreteCategory.bijective_of_isIso _
  have hadj : (oAdj i).unit.app F ≫ (oPush i).map (((oAdj i).homEquiv F G).symm φ) = φ :=
    (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i z)).map φ.hom ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i G.obj z =
      uStalkTop i F z ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map
        (((oAdj i).homEquiv F G).symm φ).hom := by
    refine TopCat.Presheaf.stalk_hom_ext _ fun V hV => ?_
    have h1 := TopCat.Presheaf.stalkFunctor_map_germ V (i z) hV φ.hom
    have h2 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} i G.obj V z hV
    have L : TopCat.Presheaf.germ F.obj V (i z) hV ≫ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i z)).map φ.hom ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i G.obj z) =
        φ.hom.app (op V) ≫ TopCat.Presheaf.germ G.obj ((Opens.map i).obj V) z hV :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
    have h3 := germ_uStalkTop i F z V hV
    have h4 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map i).obj V) z hV
      (((oAdj i).homEquiv F G).symm φ).hom
    have h5 : φ.hom.app (op V) = ((oAdj i).unit.app F).hom.app (op V) ≫
        (((oAdj i).homEquiv F G).symm φ).hom.app (op ((Opens.map i).obj V)) :=
      (congrArg (fun t => t.hom.app (op V)) hadj).symm
    have R : TopCat.Presheaf.germ F.obj V (i z) hV ≫ (uStalkTop i F z ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (((oAdj i).homEquiv F G).symm φ).hom) =
        φ.hom.app (op V) ≫ TopCat.Presheaf.germ G.obj ((Opens.map i).obj V) z hV :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h4).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h5.symm)))))
    exact L.trans R.symm
  have hsq : TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i G.obj z ∘
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i z)).map φ.hom =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (((oAdj i).homEquiv F G).symm φ).hom ∘
        uStalkTop i F z := by
    funext t
    exact congrArg (fun ψ => (ConcreteCategory.hom ψ) t) hcomp
  rw [hsq]
  exact (Function.Bijective.of_comp_iff _ hu).symm

end generic

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

variable {k G' δ}

variable (k G' δ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

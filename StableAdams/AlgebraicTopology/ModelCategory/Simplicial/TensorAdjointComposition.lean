module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.CoherentTensor

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HomotopicalAlgebra SimplicialCategory

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralDiagrams

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

universe v u

variable {M : Type u} [Category.{v} M] [SimplicialCategory M]

/-- The adjoint of successive tensor actions is enriched composition. -/
theorem tensorAdjointComposition
    (T : M ⥤ SSet.{v} ⥤ M)
    (E : ∀ (A B : M) (K : SSet.{v}), ((T.obj A).obj K ⟶ B) ≃ (K ⟶ sHom A B))
    (compare : ∀ (A : M) (K J : SSet.{v}),
      (T.obj A).obj (K ⊗ J) ≅ (T.obj ((T.obj A).obj K)).obj J)
    (source : ∀ {A A' : M} (B : M) (K : SSet.{v}) (a : A ⟶ A')
      (f : (T.obj A').obj K ⟶ B),
      E A B K ((T.map a).app K ≫ f) =
        E A' B K f ≫ ((sHomFunctor M).map a.op).app B)
    (target : ∀ (A : M) {B B' : M} (K : SSet.{v}) (b : B ⟶ B')
      (f : (T.obj A).obj K ⟶ B),
      E A B' K (f ≫ b) = E A B K f ≫ ((sHomFunctor M).obj (op A)).map b)
    (coherent : ∀ (A B : M) (K J : SSet.{v})
      (f : (T.obj ((T.obj A).obj K)).obj J ⟶ B),
      E A B (K ⊗ J) ((compare A K J).hom ≫ f) =
        (K ◁ E ((T.obj A).obj K) B J f) ≫
          (E A ((T.obj A).obj K) K (𝟙 _) ▷ _) ≫ eComp SSet.{v} A _ B)
    {A B C : M} {P Q : SSet.{v}}
    (α : P ⟶ sHom A B) (β : Q ⟶ sHom B C) :
    E A C (P ⊗ Q) ((compare A P Q).hom ≫
      (T.map ((E A B P).symm α)).app Q ≫ (E B C Q).symm β) =
      (α ⊗ₘ β) ≫ eComp SSet.{v} A B C := by
  let A' := (T.obj A).obj P
  let f : A' ⟶ B := (E A B P).symm α
  let g : (T.obj B).obj Q ⟶ C := (E B C Q).symm β
  change E A C (P ⊗ Q) ((compare A P Q).hom ≫ (T.map f).app Q ≫ g) = _
  rw [coherent, source]
  have hβ : E B C Q g = β := (E B C Q).apply_symm_apply β
  rw [hβ]
  have hα : E A A' P (𝟙 A') ≫ eHomWhiskerLeft SSet.{v} A f = α := by
    change E A A' P (𝟙 A') ≫ ((sHomFunctor M).obj (op A)).map f = α
    rw [← target, Category.id_comp]
    exact (E A B P).apply_symm_apply α
  ext U ⟨p, q⟩
  let a := (E A A' P (𝟙 A')).app U p
  let t := (eHomEquiv SSet.{v} f).app U PUnit.unit
  let b := β.app U q
  change (eComp SSet.{v} A A' C).app U
    (a, (eComp SSet.{v} A' B C).app U (t, b)) =
      (eComp SSet.{v} A B C).app U (α.app U p, b)
  have hm := congrArg (fun k ↦ k.app U ((a, t), b)) (e_assoc' SSet.{v} A A' B C)
  have hf : (eComp SSet.{v} A A' B).app U (a, t) = α.app U p :=
    congrArg (fun k ↦ k.app U p) hα
  exact hm.trans (congrArg (fun z ↦ (eComp SSet.{v} A B C).app U (z, b)) hf)

variable [ModelCategory M] (D' : SimplicialModelData' M)

local notation "D" => D'.toSimplicialModelData

end StableAdams.SymmetricMonoidalLocalization.CentralDiagrams

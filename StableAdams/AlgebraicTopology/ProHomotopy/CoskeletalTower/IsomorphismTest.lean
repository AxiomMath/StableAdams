module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.TruncatedHomotopy
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coskeletal ♮-test for pro-objects of the homotopy category

**Pro-Yoneda criterion** (`Pro.isIso_of_pre_bijective`). A pro-morphism `φ : P ⟶ Q` is an
isomorphism as soon as precomposition `Germ Q c → Germ P c` is bijective for every object `c`
of the diagrams of `P` and `Q`. (Surjectivity at the `P i` constructs the inverse, and
injectivity at the `Q j` gives one of the two identities.)

**Definition** (`Pro.CoskWeq`). A pro-morphism `φ` of pro-objects of `Ho` *passes the coskeletal
♮-test* if for every `n` and every `n`-truncated simplicial set `V` whose coskeleton
`cosk n V` is a Kan complex, `φ` induces a bijection of germs of maps into `cosk n V`. The
quantifiers are levelwise: for each `n` separately. No refinement common to all `n` and no
inverse coherent in `n` is part of the definition.

This is the coskeletal form of the Artin–Mazur ♮-condition (an isomorphism, for each `n`, of the
levelwise Postnikov sections in `Pro(Ho)`; by the pro-Yoneda criterion that is a germ test
against `n`-types). Two comparisons are **not** proved here:
* that the Kan coskeleta `cosk (n+1) V` are, up to isomorphism in `Ho`, exactly the `n`-types
  (this needs the simplicial homotopy groups of coskeleta);
* the pointed form (pro-`H_*`) used by Friedlander. The test here is unpointed.
`CoskWeq` is therefore not identified with Friedlander's "weak equivalence in pro-`H_*`", and is
not an isomorphism in `Pro(Ho)`.

Isomorphisms pass the test (`CoskWeq.of_isIso`), and the maps passing it are closed under
composition (`CoskWeq.comp`).
-/

noncomputable section

universe u w₁ w₂

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace Pro

variable {C : Type*} [Category C]

/-- **The pro-Yoneda criterion.** Germ bijections at the objects of both diagrams make a
pro-morphism an isomorphism. -/
theorem isIso_of_pre_bijective {P Q : Obj.{w₁, w₂} C} (φ : P ⟶ Q)
    (hP : ∀ i, Function.Bijective (Hom.pre φ (c := P.F.obj i)))
    (hQ : ∀ j, Function.Injective (Hom.pre φ (c := Q.F.obj j))) : IsIso φ := by
  choose ψa hψa using fun i => (hP i).2 (Germ.mk i (𝟙 _))
  let ψ : Hom Q P :=
    { app := ψa
      compat := fun {i i'} b => by
        apply (hP i').1
        rw [Hom.pre_post, hψa, hψa, Germ.post_mk, Category.id_comp,
          Germ.mk_restrict b (𝟙 _), Category.comp_id] }
  have h₁ : φ ≫ (ψ : Q ⟶ P) = 𝟙 P := Hom.ext (funext fun i => hψa i)
  refine ⟨ψ, h₁, Hom.ext (funext fun j => ?_)⟩
  apply hQ j
  change Hom.pre φ (Hom.pre ψ (Hom.app φ j)) = Hom.pre φ (Germ.mk j (𝟙 _))
  rw [← Hom.pre_comp, Hom.pre_mk, Germ.post_id]
  change Hom.pre (φ ≫ (ψ : Q ⟶ P)) (Hom.app φ j) = _
  rw [h₁]
  exact Hom.pre_id _

/-- **The coskeletal ♮-test** for a morphism of pro-objects of `Ho`: for every `n` separately and
every `n`-truncated `V` with Kan coskeleton, bijectivity of germs into `cosk n V`. -/
def CoskWeq {P Q : Obj.{w₁, w₂} Ho.{u}} (φ : P ⟶ Q) : Prop :=
  ∀ (n : ℕ) (V : SSet.Truncated.{u} n), KanComplex ((CoskTest.coskT n).obj V) →
    Function.Bijective (Hom.pre φ (c := toHo.obj ((CoskTest.coskT n).obj V)))

lemma CoskWeq.of_isIso {P Q : Obj.{w₁, w₂} Ho.{u}} (φ : P ⟶ Q) [IsIso φ] : CoskWeq φ :=
  fun _ _ _ => Hom.pre_bijective_of_isIso φ _

lemma CoskWeq.comp {P Q R : Obj.{w₁, w₂} Ho.{u}} {φ : P ⟶ Q} {ψ : Q ⟶ R} (hφ : CoskWeq φ)
    (hψ : CoskWeq ψ) : CoskWeq (φ ≫ ψ) := fun n V hV => by
  have e : Hom.pre (φ ≫ ψ) (c := toHo.obj ((CoskTest.coskT n).obj V)) =
      Hom.pre φ ∘ Hom.pre ψ := funext fun g => Hom.pre_comp φ ψ g
  rw [e]
  exact (hφ n V hV).comp (hψ n V hV)

end Pro

variable {Ω : Type u} [Field Ω] (X : AlgebraicGeometry.Scheme.{u})

end StableAdams.EtaleHomotopyType

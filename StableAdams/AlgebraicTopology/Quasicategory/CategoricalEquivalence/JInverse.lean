module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# `J`-inverse maps induce equivalences of full functor `∞`-categories

Let `f : X → Y`, `g : Y → X` with `J`-homotopies `A : fg ≃ 1_Y` and `B : gf ≃ 1_X`. For every
quasicategory `D`, the transported families `Ã(Φ, t)(y) = Φ(A(y, t))` are actual maps
`D^Y × J → D^Y` with endpoints `g^* f^*` and the identity (and similarly on `D^X`), so `f^*` and `g^*`
are inverse up to `J`-homotopy in the full functor quasicategories. The witnesses commute with
postcomposition `D → D'`; being maps of simplicial sets they commute with all parameter operators.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace JInv

universe u

open SSet FunComplex QCat ProductCone

/-- Precomposition `f^* : D^Y → D^X`. -/
abbrev pre (D : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) : Fun Y D ⟶ Fun X D := restr (X := D) f

/-- Postcomposition `D^K → D'^K`. -/
def post {D D' : SSet.{u}} (φ : D ⟶ D') (K : SSet.{u}) : Fun K D ⟶ Fun K D' where
  app U := ↾fun h => h ≫ φ
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun h => by
    change ((K ◁ stdSimplex.map θ.unop) ≫ h) ≫ φ = (K ◁ stdSimplex.map θ.unop) ≫ (h ≫ φ)
    exact Category.assoc _ _ _

variable {K : SSet.{u}} (D : SSet.{u})

/-- The map `K × Δ[U] → K × J`, `(y, s) ↦ (y, j(s))`, for a simplex `j` of `J`. -/
noncomputable abbrev jPair {U : SimplexCategoryᵒᵖ} (j : J.{u}.obj U) : K ⊗ stdSimplex.obj U.unop ⟶ K ⊗ J.{u} :=
  lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm j)

/-- **The transported family** `Ã : D^K × J → D^K`, `Ã(Φ, t)(y) = Φ(H(y, t))`. -/
noncomputable def tr (H : K ⊗ J.{u} ⟶ K) : Fun K D ⊗ J.{u} ⟶ Fun K D where
  app U := ↾fun z => lift (jPair z.2 ≫ H) (snd _ _) ≫ z.1
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => by
    obtain ⟨Φ, j⟩ := z
    let Φ' : K ⊗ stdSimplex.obj U.unop ⟶ D := Φ
    change lift (jPair (J.{u}.map θ.unop.op j) ≫ H) (snd _ _) ≫ (K ◁ stdSimplex.map θ.unop) ≫ Φ' =
      (K ◁ stdSimplex.map θ.unop) ≫ lift (jPair j ≫ H) (snd _ _) ≫ Φ'
    rw [← Category.assoc, ← Category.assoc]
    congr 1

lemma tr_app {U : SimplexCategoryᵒᵖ} (H : K ⊗ J.{u} ⟶ K) (z : (Fun K D ⊗ J.{u} : SSet.{u}).obj U) :
    (tr D H).app U z = lift (jPair z.2 ≫ H) (snd _ _) ≫ z.1 := rfl

/-- The constant simplex at a vertex of `J` gives the constant pair map. -/
lemma jPair_const {U : SimplexCategoryᵒᵖ} (Φ : (Fun K D).obj U) (i : Fin 2) :
    jPair (K := K) ((SSet.const (jVertex.{u} i) : Fun K D ⟶ J).app U Φ) =
      fst _ _ ≫ lift (𝟙 K) (SSet.const (jVertex i)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [jPair]
  · simp only [jPair, lift_snd, Category.assoc, lift_snd]
    refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun ⟨y, s⟩ => ?_)
    change J.{u}.map (stdSimplex.objEquiv s).op (J.{u}.map _ (jVertex i)) = J.{u}.map _ (jVertex i)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun φ => J.{u}.map φ (jVertex i)) (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- **The endpoints of the transported family.** -/
lemma tr_endpoint (H : K ⊗ J.{u} ⟶ K) (i : Fin 2) {a : K ⟶ K} (h : lift (𝟙 K) (SSet.const (jVertex i)) ≫ H = a) :
    lift (𝟙 (Fun K D)) (SSet.const (jVertex i)) ≫ tr D H = restr (X := D) a :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    change lift (jPair ((SSet.const (jVertex.{u} i) : Fun K D ⟶ J).app U Φ) ≫ H) (snd _ _) ≫ Φ = (a ▷ _) ≫ Φ
    rw [jPair_const, Category.assoc, h]
    congr 1)

/-- **The transported `J`-homotopy** `D^K × J → D^K` from `a^*` to `b^*`. -/
noncomputable def trHomotopy {a b : K ⟶ K} (A : JHomotopy a b) : JHomotopy (restr (X := D) a) (restr (X := D) b) where
  H := tr D A.H
  h₀ := tr_endpoint D A.H 0 A.h₀
  h₁ := tr_endpoint D A.H 1 A.h₁

/-- The transported family commutes with postcomposition. -/
lemma tr_post {D' : SSet.{u}} (φ : D ⟶ D') (H : K ⊗ J.{u} ⟶ K) :
    (post φ K ▷ J.{u}) ≫ tr D' H = tr D H ≫ post φ K :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => by
    change lift (jPair z.2 ≫ H) (snd _ _) ≫ (z.1 ≫ φ) = (lift (jPair z.2 ≫ H) (snd _ _) ≫ z.1) ≫ φ
    exact (Category.assoc _ _ _).symm)

variable {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X)

lemma restr_comp (a : X ⟶ Y) (b : Y ⟶ X) : restr (X := D) (b ≫ a) = pre D a ≫ pre D b :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    let Φ' : Y ⊗ stdSimplex.obj U.unop ⟶ D := Φ
    change ((b ≫ a) ▷ _) ≫ Φ' = (b ▷ _) ≫ (a ▷ _) ≫ Φ'
    rw [comp_whiskerRight, Category.assoc])

lemma restr_id' : restr (X := D) (𝟙 Y) = 𝟙 (Fun Y D) :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    let Φ' : Y ⊗ stdSimplex.obj U.unop ⟶ D := Φ
    change (𝟙 Y ▷ _) ≫ Φ' = Φ'
    rw [id_whiskerRight, Category.id_comp])

/-- **`J`-inverse maps are inverse on all full functor `∞`-categories**: for every quasicategory `D`,
`f^* : D^Y → D^X` has inverse `g^*` up to the actual transported `J`-homotopies
`g^* f^* ≃ 1` and `f^* g^* ≃ 1`, and these witnesses commute with postcomposition `D → D'`. -/
theorem jInverse_precomp (A : JHomotopy (g ≫ f) (𝟙 Y)) (B : JHomotopy (f ≫ g) (𝟙 X)) [D.Quasicategory] :
    (Fun Y D).Quasicategory ∧ (Fun X D).Quasicategory ∧
      Nonempty (JHomotopy (pre D f ≫ pre D g) (𝟙 (Fun Y D))) ∧
      Nonempty (JHomotopy (pre D g ≫ pre D f) (𝟙 (Fun X D))) ∧
      ∀ {D' : SSet.{u}} (φ : D ⟶ D'), (post φ Y ▷ J.{u}) ≫ tr D' A.H = tr D A.H ≫ post φ Y ∧
        (post φ X ▷ J.{u}) ≫ tr D' B.H = tr D B.H ≫ post φ X := by
  refine ⟨inferInstance, inferInstance, ⟨?_⟩, ⟨?_⟩, fun φ => ⟨tr_post D φ A.H, tr_post D φ B.H⟩⟩
  · have T := trHomotopy D A
    rw [restr_comp, restr_id'] at T
    exact T
  · have T := trHomotopy D B
    rw [restr_comp, restr_id'] at T
    exact T

/-- **Categorical equivalence**, tested on all full functor `∞`-categories: for every quasicategory
`D`, precomposition `f^*` has an inverse up to `J`-homotopy. -/
def IsCatEquivJ (f : X ⟶ Y) : Prop :=
  ∀ (D : SSet.{u}) [D.Quasicategory], ∃ g' : Fun X D ⟶ Fun Y D,
    Nonempty (JHomotopy (pre D f ≫ g') (𝟙 _)) ∧ Nonempty (JHomotopy (g' ≫ pre D f) (𝟙 _))

/-- **`J`-inverse maps are categorical equivalences.** -/
theorem isCatEquivJ_of_jInverse (A : JHomotopy (g ≫ f) (𝟙 Y)) (B : JHomotopy (f ≫ g) (𝟙 X)) : IsCatEquivJ f :=
  fun D _ => ⟨pre D g, (jInverse_precomp D f g A B).2.2.1, (jInverse_precomp D f g A B).2.2.2.1⟩

end JInv

end StableAdams.SectionedFibrationClassification

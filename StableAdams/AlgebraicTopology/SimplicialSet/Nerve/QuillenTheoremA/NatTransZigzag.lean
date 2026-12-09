module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Natural transformations give simplicial homotopies of nerves
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe v u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet StableAdams.GammaSpaceHomotopyTheory

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

/-- The natural transformation `η` as a functor `C ⥤ (Fin 2 ⥤ D)`, `x ↦ (η_x : F x ⟶ G x)`. -/
@[simps]
def natTransArrows (η : F ⟶ G) : C ⥤ ComposableArrows D 1 where
  obj x := ComposableArrows.mk₁ (η.app x)
  map f := ComposableArrows.homMk₁ (F.map f) (G.map f) (by simp)
  map_id x := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The functor `C × [1] ⥤ D` determined by `η`. -/
def natTransFunctor (η : F ⟶ G) : C × Fin 2 ⥤ D :=
  Functor.uncurry.obj (natTransArrows η)

/-- **The nerve homotopy** `N C × Δ[1] ⟶ N D` of a natural transformation `η : F ⟶ G`: a pair
`(a, ε)` of an `n`-simplex `a` of `N C` and a monotone flag `ε : [n] ⟶ [1]` goes to the
composite `[n] ⥤ C × [1] ⥤ D` of `(a, ε)` with `natTransFunctor η`. -/
def NerveHomotopy (η : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun z => Functor.prod' z.1 (stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙
    natTransFunctor η
  naturality _ _ _ := rfl

/-- The `0`-endpoint of `NerveHomotopy η` is `N F`. -/
theorem ι₀_nerveHomotopy (η : F ⟶ G) : ι₀ ≫ NerveHomotopy η = nerveMap F := by
  ext n x : 4
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j g => ?_)
  change ((natTransArrows η).map (x.map g)).app (0 : Fin 2) ≫
    (ComposableArrows.mk₁ (η.app (x.obj j))).map (𝟙 (0 : Fin 2)) =
      eqToHom rfl ≫ F.map (x.map g) ≫ eqToHom rfl
  simp
  exact Category.comp_id _

/-- The `1`-endpoint of `NerveHomotopy η` is `N G`. -/
theorem ι₁_nerveHomotopy (η : F ⟶ G) : ι₁ ≫ NerveHomotopy η = nerveMap G := by
  ext n x : 4
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j g => ?_)
  change ((natTransArrows η).map (x.map g)).app (1 : Fin 2) ≫
    (ComposableArrows.mk₁ (η.app (x.obj j))).map (𝟙 (1 : Fin 2)) =
      eqToHom rfl ≫ G.map (x.map g) ≫ eqToHom rfl
  simp
  exact Category.comp_id _

theorem cylHomotopic_nerveMap (η : F ⟶ G) :
    CylHomotopic (nerve C) (nerve D) (nerveMap F) (nerveMap G) :=
  ⟨NerveHomotopy η, ι₀_nerveHomotopy η, ι₁_nerveHomotopy η⟩

/-- `N F` is a weak equivalence iff `N G` is, for any natural transformation `F ⟶ G`. -/
theorem isWeakEquivalence_nerveMap_iff (η : F ⟶ G) :
    SSetW.IsWeakEquivalence (nerveMap F) ↔ SSetW.IsWeakEquivalence (nerveMap G) :=
  (cylHomotopic_nerveMap η).isWeakEquivalence_iff

/-! ### Zigzags of natural transformations -/

/-- One natural transformation `F ⟶ G` exists. -/
def NatTransRel (C D : Type u) [Category.{v} C] [Category.{v} D] (F G : C ⥤ D) : Prop :=
  Nonempty (F ⟶ G)

/-- `F` and `G` are connected by a finite zigzag of natural transformations. -/
def NatTransZigzag (C D : Type u) [Category.{v} C] [Category.{v} D] : (C ⥤ D) → (C ⥤ D) → Prop :=
  Relation.EqvGen (NatTransRel C D)

theorem NatTransZigzag.zigzagHomotopic {F G : C ⥤ D} (h : NatTransZigzag C D F G) :
    ZigzagHomotopic (nerve C) (nerve D) (nerveMap F) (nerveMap G) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (cylHomotopic_nerveMap h.some)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem NatTransZigzag.isWeakEquivalence_iff {F G : C ⥤ D} (h : NatTransZigzag C D F G) :
    SSetW.IsWeakEquivalence (nerveMap F) ↔ SSetW.IsWeakEquivalence (nerveMap G) :=
  h.zigzagHomotopic.isWeakEquivalence_iff

/-! ### Contractible nerves -/

/-- The unique map `N C ⟶ Δ[0]`. -/
abbrev nerveToPoint (C : Type u) [Category.{v} C] : nerve C ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from (nerve C)

/-- The vertex `c` of `N C`, as a map `Δ[0] ⟶ N C`. -/
def nervePoint (c : C) : (Δ[0] : SSet.{max u v}) ⟶ nerve C where
  app _ := ↾fun _ => (Functor.const _).obj c
  naturality _ _ _ := rfl

lemma nerveMap_id : nerveMap (𝟭 C) = 𝟙 (nerve C) := rfl

lemma nerveMap_const (c : C) :
    nerveMap ((Functor.const C).obj c) = nerveToPoint C ≫ nervePoint c := rfl

lemma nervePoint_nerveToPoint (c : C) : nervePoint c ≫ nerveToPoint C = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- If `𝟭 C` and the constant functor at `c` are connected by a finite zigzag of natural
transformations, then `N C ⟶ Δ[0]` is a weak equivalence. -/
theorem isWeakEquivalence_nerveToPoint_of_zigzag (c : C)
    (h : NatTransZigzag C C (𝟭 C) ((Functor.const C).obj c)) :
    SSetW.IsWeakEquivalence (nerveToPoint C) := by
  have hc : SSetW.IsWeakEquivalence (nerveToPoint C ≫ nervePoint c) := by
    rw [← nerveMap_const, ← h.isWeakEquivalence_iff, nerveMap_id]
    exact SSetW.isWeakEquivalence_id _
  have hr : RetractArrow (nerveToPoint C) (nerveToPoint C ≫ nervePoint c) :=
    { i := Arrow.homMk' (𝟙 _) (nervePoint c) (by simp)
      r := Arrow.homMk' (𝟙 _) (nerveToPoint C) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      retract := Arrow.hom_ext _ _ (by simp) (by simp [nervePoint_nerveToPoint c]) }
  exact MorphismProperty.of_retract (P := SSetW.weakEquivalences) hr hc

/-- An initial object gives a transformation `const i ⟶ 𝟭 C`. -/
def fromInitialNatTrans {i : C} (hi : IsInitial i) : (Functor.const C).obj i ⟶ 𝟭 C where
  app x := hi.to x
  naturality _ _ _ := hi.hom_ext _ _

theorem natTransZigzag_of_isInitial {i : C} (hi : IsInitial i) :
    NatTransZigzag C C (𝟭 C) ((Functor.const C).obj i) :=
  .symm _ _ (.rel _ _ ⟨fromInitialNatTrans hi⟩)

theorem isWeakEquivalence_nerveToPoint_of_isInitial {i : C} (hi : IsInitial i) :
    SSetW.IsWeakEquivalence (nerveToPoint C) :=
  isWeakEquivalence_nerveToPoint_of_zigzag i (natTransZigzag_of_isInitial hi)

/-! ### Package -/

end SimplicialModel

end StableAdams.ArithmeticFractureSquare

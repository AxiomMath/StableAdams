module

public import StableAdams.AlgebraicTopology.Completion.UniverseLift.AffineMonad
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The literal completion and the canonical completion agree across universes

For `U = SSet.uliftFunctor`:

* `cylU`: `Δ[r] ⊗ Δ[n] ≅ U (Δ[r] ⊗ Δ[n])` across universes (definitional on simplices), natural in both variables;
* **`totU Z : U (Tot Z) ⟶ Tot (Z ⋙ SSet.uliftFunctor.{v, u})`**, natural (`totU_natural`), compatible with every `totLift`
  (`totLift_totU`), and an isomorphism (`isIso_totU`, inverse through the full faithfulness of `U`);
* **the bridge** `compBridge p X : U (X^_p₀) ⟶ (U X)^_p` from the literal `𝔽_p = ZMod p` completion in universe `0`
  (`completion₀`, used by the paper's Γ-space models) to the canonical completion with coefficients `Fp = ULift (ZMod p)`
  in universe `1` (`completion`, used by the canonical arithmetic cospan), composed of `totU` and `Tot` of the
  resolution isomorphism `resUlift`;
* it **carries the literal unit to the canonical unit** (`compBridge_unit`), is natural (`compBridge_natural`), is an
  isomorphism (`isIso_compBridge`).
-/

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

universe v u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

/-- `Δ[r] ⊗ Δ[n]` across universes. -/
def cylU (r n : SimplexCategory) : (cyl.{max u v}.obj r).obj n ⟶ SSet.uliftFunctor.{v, u}.obj ((cyl.{u}.obj r).obj n) where
  app _ := TypeCat.ofHom fun x => ⟨(⟨x.1.down⟩, ⟨x.2.down⟩)⟩
  naturality _ _ _ := rfl

/-- The inverse of `cylU`. -/
def cylD (r n : SimplexCategory) : SSet.uliftFunctor.{v, u}.obj ((cyl.{u}.obj r).obj n) ⟶ (cyl.{max u v}.obj r).obj n where
  app _ := TypeCat.ofHom fun x => (⟨x.down.1.down⟩, ⟨x.down.2.down⟩)
  naturality _ _ _ := rfl

theorem cylU_cylD (r n : SimplexCategory) : cylU.{v, u} r n ≫ cylD r n = 𝟙 _ := rfl

theorem cylD_cylU (r n : SimplexCategory) : cylD.{v, u} r n ≫ cylU r n = 𝟙 _ := rfl

theorem cylU_natural_n (r : SimplexCategory) {n m : SimplexCategory} (α : n ⟶ m) :
    (cyl.{max u v}.obj r).map α ≫ cylU.{v, u} r m = cylU r n ≫ SSet.uliftFunctor.{v, u}.map ((cyl.{u}.obj r).map α) := rfl

theorem cylU_natural_r {r r' : SimplexCategory} (f : r ⟶ r') (n : SimplexCategory) :
    (cyl.{max u v}.map f).app n ≫ cylU.{v, u} r' n = cylU r n ≫ SSet.uliftFunctor.{v, u}.map ((cyl.{u}.map f).app n) := rfl

/-- The `r`-simplex of `Tot (Z ⋙ SSet.uliftFunctor.{v, u})` of an `r`-simplex of `Tot Z`. -/
def totUFun (Z : CosimplicialObject SSet.{u}) (r : SimplexCategory) (z : cyl.{u}.obj r ⟶ Z) :
    cyl.{max u v}.obj r ⟶ Z ⋙ SSet.uliftFunctor.{v, u} where
  app n := cylU r n ≫ SSet.uliftFunctor.{v, u}.map (z.app n)
  naturality n m α := by
    rw [← Category.assoc, cylU_natural_n, Category.assoc, ← SSet.uliftFunctor.{v, u}.map_comp, z.naturality, SSet.uliftFunctor.{v, u}.map_comp,
      Category.assoc]
    rfl

/-- **`U (Tot Z) ⟶ Tot (Z ⋙ SSet.uliftFunctor.{v, u})`.** -/
def totU (Z : CosimplicialObject SSet.{u}) : SSet.uliftFunctor.{v, u}.obj (Tot.obj Z) ⟶ Tot.obj (Z ⋙ SSet.uliftFunctor.{v, u}) where
  app r := TypeCat.ofHom fun z => totUFun Z r.unop z.down
  naturality r r' f := by
    ext z
    refine NatTrans.ext (funext fun n => ?_)
    change cylU r'.unop n ≫ SSet.uliftFunctor.{v, u}.map ((cyl.{u}.map f.unop).app n ≫ z.down.app n) =
      (cyl.{max u v}.map f.unop).app n ≫ cylU.{v, u} r.unop n ≫ SSet.uliftFunctor.{v, u}.map (z.down.app n)
    rw [SSet.uliftFunctor.{v, u}.map_comp, ← Category.assoc, ← cylU_natural_r, Category.assoc]

theorem totU_app_app (Z : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ) (z : (SSet.uliftFunctor.{v, u}.obj (Tot.obj Z)).obj r)
    (n : SimplexCategory) :
    (((totU.{v, u} Z).app r z : cyl.obj r.unop ⟶ Z ⋙ SSet.uliftFunctor.{v, u})).app n = cylU.{v, u} r.unop n ≫ SSet.uliftFunctor.{v, u}.map (z.down.app n) := rfl

/-- **Naturality of `totU`.** -/
theorem totU_natural {Z W : CosimplicialObject SSet.{u}} (g : Z ⟶ W) :
    SSet.uliftFunctor.{v, u}.map (Tot.map g) ≫ totU W = totU Z ≫ Tot.map (Functor.whiskerRight g SSet.uliftFunctor.{v, u}) := by
  ext r z
  refine NatTrans.ext (funext fun n => ?_)
  change cylU.{v, u} r.unop n ≫ SSet.uliftFunctor.{v, u}.map (z.down.app n ≫ g.app n) = (cylU.{v, u} r.unop n ≫ SSet.uliftFunctor.{v, u}.map (z.down.app n)) ≫ SSet.uliftFunctor.{v, u}.map (g.app n)
  rw [SSet.uliftFunctor.{v, u}.map_comp, Category.assoc]

/-- **Compatibility with `totLift`.** -/
theorem totLift_totU {X : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (ε : (CosimplicialObject.const SSet.{u}).obj X ⟶ Z) :
    SSet.uliftFunctor.{v, u}.map (totLift ε) ≫ totU Z =
      totLift (X := SSet.uliftFunctor.{v, u}.obj X) (Z := Z ⋙ SSet.uliftFunctor.{v, u})
        { app := fun n => SSet.uliftFunctor.{v, u}.map (ε.app n)
          naturality := fun n m α => by
            change 𝟙 _ ≫ SSet.uliftFunctor.{v, u}.map (ε.app m) = SSet.uliftFunctor.{v, u}.map (ε.app n) ≫ SSet.uliftFunctor.{v, u}.map (Z.map α)
            rw [← SSet.uliftFunctor.{v, u}.map_comp, ← ε.naturality α]
            change 𝟙 _ ≫ _ = SSet.uliftFunctor.{v, u}.map (𝟙 _ ≫ _)
            rw [Category.id_comp, Category.id_comp] } := by
  ext r x : 4
  exact NatTrans.ext (funext fun n => rfl)

/-- The full faithfulness of `U`. -/
abbrev uFF : SSet.uliftFunctor.{v, u}.FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful CategoryTheory.uliftFunctor.{v, u}).whiskeringRight _

/-- The inverse of `totU` on simplices. -/
def totDFun (Z : CosimplicialObject SSet.{u}) (r : SimplexCategory) (z : cyl.{max u v}.obj r ⟶ Z ⋙ SSet.uliftFunctor.{v, u}) :
    cyl.{u}.obj r ⟶ Z where
  app n := uFF.preimage (cylD r n ≫ z.app n)
  naturality n m α := uFF.map_injective (by
    rw [SSet.uliftFunctor.{v, u}.map_comp, SSet.uliftFunctor.{v, u}.map_comp, Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
    change SSet.uliftFunctor.{v, u}.map ((cyl.{u}.obj r).map α) ≫ cylD r m ≫ z.app m = (cylD r n ≫ z.app n) ≫ (Z ⋙ SSet.uliftFunctor.{v, u}).map α
    rw [Category.assoc, ← z.naturality α]
    rfl)

theorem totU_bijective (Z : CosimplicialObject SSet.{u}) (r : SimplexCategoryᵒᵖ) :
    Function.Bijective ((totU.{v, u} Z).app r) := by
  refine ⟨fun z₁ z₂ h => ?_, fun z' => ⟨⟨totDFun Z r.unop z'⟩, ?_⟩⟩
  · have h' : ∀ n, cylU.{v, u} r.unop n ≫ SSet.uliftFunctor.{v, u}.map (z₁.down.app n) = cylU.{v, u} r.unop n ≫ SSet.uliftFunctor.{v, u}.map (z₂.down.app n) := fun n =>
      congrArg (fun w : cyl.obj r.unop ⟶ Z ⋙ SSet.uliftFunctor.{v, u} => w.app n) h
    refine ULift.ext (NatTrans.ext (funext fun n => uFF.map_injective ?_))
    have := congrArg (fun φ => cylD.{v, u} r.unop n ≫ φ) (h' n)
    simpa only [← Category.assoc, cylD_cylU, Category.id_comp] using this
  · refine NatTrans.ext (funext fun n => ?_)
    change cylU.{v, u} r.unop n ≫ SSet.uliftFunctor.{v, u}.map (uFF.preimage (cylD.{v, u} r.unop n ≫ z'.app n)) = z'.app n
    rw [Functor.FullyFaithful.map_preimage, ← Category.assoc, cylU_cylD, Category.id_comp]

/-- **`totU` is an isomorphism.** -/
theorem isIso_totU (Z : CosimplicialObject SSet.{u}) : IsIso (totU.{v, u} Z) := by
  have : ∀ r, IsIso ((totU.{v, u} Z).app r) := fun r => (isIso_iff_bijective _).2 (totU_bijective Z r)
  exact NatIso.isIso_of_isIso_app _

/-! ### The bridge between the literal and the canonical completion -/

variable (p : ℕ) [Fact p.Prime]

/-- **The bridge** `U (X^_p₀) ⟶ (U X)^_p`. -/
def compBridge (X : SSet.{0}) :
    SSet.uliftFunctor.{1, 0}.obj (completion₀ p X) ⟶ completion.{1} p (SSet.uliftFunctor.{1, 0}.obj X) :=
  totU.{1, 0} (resolution (simplicialMonad (ZMod p)) X) ≫ Tot.map (resUlift.{1} (R := ZMod p) X)

/-- **The bridge carries the literal unit to the canonical unit.** -/
theorem compBridge_unit (X : SSet.{0}) :
    SSet.uliftFunctor.{1, 0}.map (completionUnit₀ p X) ≫ compBridge p X =
      completionUnit.{1} p (SSet.uliftFunctor.{1, 0}.obj X) := by
  show SSet.uliftFunctor.{1, 0}.map (totLift (augmentedResolution (simplicialMonad (ZMod p)) X).hom) ≫
      (totU.{1, 0} (resolution (simplicialMonad (ZMod p)) X) ≫ Tot.map (resUlift.{1} (R := ZMod p) X)) =
    totLift (augmentedResolution (simplicialMonad (ULift.{1} (ZMod p))) (SSet.uliftFunctor.{1, 0}.obj X)).hom
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Tot.map (resUlift.{1} (R := ZMod p) X))
      (totLift_totU.{1, 0} (augmentedResolution (simplicialMonad (ZMod p)) X).hom)).trans
      ((totLift_comp _ _).trans (congrArg totLift
        (NatTrans.ext (funext fun x => coaug_resUlift.{1} (R := ZMod p) X x)))))

/-- **Naturality of the bridge.** -/
theorem compBridge_natural {X Y : SSet.{0}} (φ : X ⟶ Y) :
    SSet.uliftFunctor.{1, 0}.map (Tot.map (resolutionMap (simplicialMonad (ZMod p)) φ)) ≫ compBridge p Y =
      compBridge p X ≫ (completionFunctor.{1} p).map (SSet.uliftFunctor.{1, 0}.map φ) := by
  show SSet.uliftFunctor.{1, 0}.map (Tot.map (resolutionMap _ φ)) ≫ (totU _ ≫ Tot.map _) =
    (totU _ ≫ Tot.map _) ≫ Tot.map (resolutionMap (simplicialMonad (ULift.{1} (ZMod p))) _)
  rw [← Category.assoc, totU_natural, Category.assoc, Category.assoc, ← Tot.map_comp, ← Tot.map_comp,
    resUlift_natural]

/-- **The bridge is an isomorphism.** -/
theorem isIso_compBridge (X : SSet.{0}) : IsIso (compBridge p X) := by
  have h1 := isIso_totU.{1, 0} (resolution (simplicialMonad (ZMod p)) X)
  have h2 : IsIso (Tot.map (resUlift.{1} (R := ZMod p) X)) := by
    have := isIso_resUlift.{1} (R := ZMod p) X
    infer_instance
  exact IsIso.comp_isIso' h1 h2

end StableAdams.ArithmeticFractureSquare.ModP.Et

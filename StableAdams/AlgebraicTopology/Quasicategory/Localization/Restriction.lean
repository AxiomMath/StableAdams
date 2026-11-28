module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapNaturality
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The marked core `core(E^{NA}_W)` and the original restriction `p_{A,E}`

For a relative category `(A, W)` and a quasicategory `E`:

* `markN W ⊆ (N A)₁`: the edges of `N A` whose arrow lies in `W` (no saturation);
* **`coreW W E = E^{NA}_W ∩ core(E^{NA})`** — the core of the full marked subquasicategory
  (`markedFun` is full, so its core is this intersection);
* **`pW W E : 𝓕(L(A, W), E) ⟶ core(E^{NA}_W)`**, the original restriction `ℓ_A^*` on cores (every
  functor out of `L(A, W)` inverts `W`: `ell_marked`; maps of quasicategories preserve cores);
* **`RestrictionCoreTrivFib W E`**: `p_{A,E}` has the right
  lifting property against every monomorphism (a trivial Kan fibration). It is *not* proved here;
* `range_le_core`: a map into a quasicategory which sends every edge to an equivalence edge lands
  in the core.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

section Target

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A)

/-- The marked edges of `N A`: strings `a₀ → a₁` whose arrow lies in `W`. -/
def markN : Set ((nerve A) _⦋1⦌) := {x | W (x : ComposableArrows A 1).hom}

variable (E : SSet.{max u v}) [E.Quasicategory]

/-- **`core(E^{NA}_W)`**: the simplices of `E^{NA}` all of whose vertices invert `W` and all of whose
edges are equivalences. -/
def coreW : (Fun (nerve A) E).Subcomplex := markedFun (nerve A) (markN W) E ⊓ core (Fun (nerve A) E)

variable [W.IsMultiplicative]

/-- `ℓ_A` sends every marked edge to an equivalence edge. -/
lemma ell_marked : ∀ w ∈ markN W, IsEquivEdge (SSet.Edge.mk' ((ell W).app _ w)) := by
  intro w hw
  have h := LocalizationSourceMap.ell_isEquivEdge (W := W) (w : ComposableArrows A 1).hom hw
  refine (isEquivEdge_congr _ _ ?_).1 h
  change (ell W).app (op ⦋1⦌) (ComposableArrows.mk₁ (w : ComposableArrows A 1).hom) =
    (ell W).app (op ⦋1⦌) w
  congr 1
  exact ComposableArrows.mk₁_hom (w : ComposableArrows A 1)

/-- **The original restriction on cores** `p_{A,E} : 𝓕(L(A, W), E) ⟶ core(E^{NA}_W)`. -/
def pW : (FCore (LL W) E : SSet.{max u v}) ⟶ (coreW W E : SSet.{max u v}) :=
  Subcomplex.lift ((core (Fun (LL W) E)).ι ≫ JInv.pre E (ell W)) (by
    rintro U _ ⟨σ, rfl⟩
    exact ⟨((CTest.resW (ell W) (markN W) (ell_marked W) E).app U σ.1).2,
      ((coreMap (JInv.pre E (ell W))).app U σ).2⟩)

@[reassoc (attr := simp)]
lemma pW_ι : pW W E ≫ (coreW W E).ι = (core (Fun (LL W) E)).ι ≫ JInv.pre E (ell W) := rfl

/-- The original
restriction `p_{A,E} : 𝓕(L(A, W), E) ⟶ core(E^{NA}_W)` lifts against every monomorphism. -/
def RestrictionCoreTrivFib : Prop := (monomorphisms SSet.{max u v}).rlp (pW W E)

end Target

/-! ### Maps landing in cores -/

lemma range_le_core {X E : SSet.{u}} [E.Quasicategory] (f : X ⟶ E)
    (h : ∀ e : X _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (f.app _ e))) : Subcomplex.range f ≤ core E := by
  rintro U _ ⟨σ, rfl⟩ α
  change IsEquivEdge (SSet.Edge.mk' (E.map α.op (f.app U σ)))
  rw [← NatTrans.naturality_apply]
  exact h _

universe w in
lemma toV_onEdge {K D : SSet.{w}} [D.Quasicategory] (q : K ⟶ D) (w : K _⦋1⦌) :
    onEdge K D (CTest.toV q) w = q.app _ w := by
  rw [CTest.onEdge_eq]
  change (lift (𝟙 K) (RelNerve.toPt K) ≫ fst K Δ[0] ≫ q).app _ w = _
  rw [lift_fst_assoc, Category.id_comp]

end StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction

module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.StageCriterion
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed affine resolution stages as augmentation-kernel modules, naturally

Let `R` be a commutative ring and `A = simplicialMonad R`. For a simplicial set `S` with a
simplicial basepoint `b`, `eK R S b` identifies the augmentation-kernel simplicial module
`KMod R S` (sums `0`) with the affine stage `A S` (sums `1`), by `k ↦ k + [b]`.

* **`eK_natural`**: `eK` is natural along maps preserving the basepoints.
* **`bp_natural`**: the iterated basepoints `η^a(x₀)` of `A^a X` are preserved by `A^a f` for a
  pointed `f`.
* `CoherentPoint F`: a vertex of every `F i`, preserved by every `F g`, i.e. a diagram point, as
  opposed to an arbitrary family of objectwise vertices.
* `kStageDiag F s : I ⥤ SimplicialObject (ModuleCat R)`, `i ↦ KMod R (A^s (F i))`, and
  **`stageIso F b s`**: its underlying diagram is the cosimplicial stage `s` of `F ⋙ R_A`,
  naturally in `i`.
* **`stageIso_naturality`**: for a pointed `α : F ⟶ G`, the stage map of `R_A(α)` corresponds to
  `KMap (A^s α)`.

Taking `R = ZMod p` gives the stages of `Rp p` (`stageIso_Rp`).
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Limits Opposite Simplicial Finsupp

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.ReducedFree

variable (R : Type u) [CommRing R]

/-- **Naturality of the translation `eK`** along basepoint-preserving maps. -/
lemma eK_natural {S S' : SSet.{u}} (g : S ⟶ S') (b : ∀ p, S.obj p) (b' : ∀ p, S'.obj p)
    (hb : ∀ {p p'} (θ : p ⟶ p'), S.map θ (b p) = b p')
    (hb' : ∀ {p p'} (θ : p ⟶ p'), S'.map θ (b' p) = b' p')
    (hg : ∀ p, g.app p (b p) = b' p) :
    Functor.whiskerRight (KMap (R := R) g) (forget (ModuleCat.{u} R)) ≫ (eK R S' b' hb').hom =
      (eK R S b hb).hom ≫ (simplicialMonad R).map g := by
  ext p k
  apply Subtype.ext
  change mapDomain (g.app p) k.1 + single (b' p) 1 = mapDomain (g.app p) (k.1 + single (b p) 1)
  rw [mapDomain_add, mapDomain_single, hg]

/-- `KMap` preserves identities. -/
lemma KMap_id (S : SSet.{u}) : KMap (R := R) (𝟙 S) = 𝟙 (KMod R S) := by
  ext p v : 3
  apply Subtype.ext
  change mapDomain (fun x => x) v.1 = v.1
  exact mapDomain_id

/-- `KMap` preserves composition. -/
lemma KMap_comp {S S' S'' : SSet.{u}} (g : S ⟶ S') (g' : S' ⟶ S'') :
    KMap (R := R) (g ≫ g') = KMap (R := R) g ≫ KMap (R := R) g' := by
  ext p v : 3
  apply Subtype.ext
  change mapDomain (g'.app p ∘ g.app p) v.1 = mapDomain (g'.app p) (mapDomain (g.app p) v.1)
  exact mapDomain_comp

/-- **The iterated basepoints are preserved by pointed maps.** -/
lemma bp_natural {X Y : SSet.{u}} (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) (f : X ⟶ Y) (hf : f.app _ x₀ = y₀)
    (a : ℕ) (p : SimplexCategoryᵒᵖ) :
    (pwMap (simplicialMonad R) a f).app p (bp R X x₀ a p) = bp R Y y₀ a p := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (wordMap_natural (simplicialMonad R) X f (b := a) Fin.elim0 (monotone_elim0 _)) p) (x0p X x₀ p)
  change (pwMap (simplicialMonad R) a f).app p
    ((wordMap (simplicialMonad R) X 0 a Fin.elim0 (monotone_elim0 _)).app p (x0p X x₀ p)) = _
  refine h.trans ?_
  change (wordMap (simplicialMonad R) Y 0 a Fin.elim0 (monotone_elim0 _)).app p (f.app p (x0p X x₀ p)) = _
  congr 1
  change f.app p (X.map _ x₀) = Y.map _ y₀
  rw [← hf]
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.isTerminalZero.from (unop p)).op) x₀

variable {I : Type u₁} [Category.{v₁} I]

/-- **A coherent point** of a diagram of simplicial sets: a vertex of every value, preserved by every
arrow of the diagram. -/
structure CoherentPoint (F : I ⥤ SSet.{u}) where
  /-- The vertex of `F i`. -/
  pt : ∀ i, (F.obj i) _⦋0⦌
  /-- Coherence along the arrows. -/
  nat : ∀ {i i' : I} (g : i ⟶ i'), (F.map g).app _ (pt i) = pt i'

variable {R}

/-- The augmentation-kernel module diagram of the stage `s`, `i ↦ KMod R (A^s (F i))`. -/
def kStageDiag (F : I ⥤ SSet.{u}) (s : ℕ) : I ⥤ SimplicialObject (ModuleCat.{u} R) where
  obj i := KMod R (pw (simplicialMonad R) s (F.obj i))
  map g := KMap (pwMap (simplicialMonad R) s (F.map g))
  map_id i := by rw [CategoryTheory.Functor.map_id, pwMap_id, KMap_id]
  map_comp g g' := by rw [CategoryTheory.Functor.map_comp, pwMap_comp, KMap_comp]

/-- The stage map of `α` on augmentation kernels. -/
def kStageMap {F G : I ⥤ SSet.{u}} (α : F ⟶ G) (s : ℕ) : kStageDiag (R := R) F s ⟶ kStageDiag G s where
  app i := KMap (pwMap (simplicialMonad R) s (α.app i))
  naturality i i' g := by
    change KMap (pwMap _ s (F.map g)) ≫ KMap (pwMap _ s (α.app i')) =
      KMap (pwMap _ s (α.app i)) ≫ KMap (pwMap _ s (G.map g))
    rw [← KMap_comp, ← KMap_comp, ← pwMap_comp, ← pwMap_comp, α.naturality]

variable (R)

/-- **The cosimplicial stage `s` of the affine resolution of a coherently pointed diagram is the
underlying diagram of augmentation-kernel modules.** -/
def stageIso (F : I ⥤ SSet.{u}) (b : CoherentPoint F) (s : ℕ) :
    kStageDiag (R := R) F s ⋙ (Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{u} R)) ≅
      (F ⋙ resolutionFunctor (simplicialMonad R)).flip.obj ⦋s⦌ :=
  NatIso.ofComponents
    (fun i => eK R (pw (simplicialMonad R) s (F.obj i)) (bp R (F.obj i) (b.pt i) s)
      (bp_map R (F.obj i) (b.pt i) s))
    (fun {i i'} g => eK_natural R _ _ _ _ _ (fun p => bp_natural R (b.pt i) (b.pt i') (F.map g)
      (b.nat g) s p))

/-- **Compatibility with a pointed map of diagrams.** -/
lemma stageIso_naturality {F G : I ⥤ SSet.{u}} (bF : CoherentPoint F) (bG : CoherentPoint G)
    (α : F ⟶ G) (hα : ∀ i, (α.app i).app _ (bF.pt i) = bG.pt i) (s : ℕ) :
    Functor.whiskerRight (kStageMap (R := R) α s)
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{u} R))) ≫ (stageIso R G bG s).hom =
      (stageIso R F bF s).hom ≫
        ((flipFunctor _ _ _).map (Functor.whiskerRight α (resolutionFunctor (simplicialMonad R)))).app ⦋s⦌ := by
  ext i : 2
  exact eK_natural R _ _ _ (bp_map R (F.obj i) (bF.pt i) s) (bp_map R (G.obj i) (bG.pt i) s)
    (fun p => bp_natural R (bF.pt i) (bG.pt i) (α.app i) (hα i) s p)

/-- **The stages of `Rp p`** (`R = ZMod p`). -/
abbrev stageIso_Rp (p : ℕ) (F : I ⥤ SSet.{0}) (b : CoherentPoint F) (s : ℕ) :
    kStageDiag (R := ZMod p) F s ⋙ (Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{0} (ZMod p))) ≅
      (F ⋙ Rp p).flip.obj ⦋s⦌ :=
  stageIso (ZMod p) F b s

end HolimTot

end StableAdams.EtaleHomotopyType

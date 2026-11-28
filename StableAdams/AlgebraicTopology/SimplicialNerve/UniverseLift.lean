module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.HammockEnrichment
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coherent nerve of the universe lift is the coherent nerve

For a Mathlib simplicial category `C : Type (max u v)`, `[Category.{v} C]`, the retained universe
lift `ULiftEnr C` (homs `ULift`ed to `SSet.{max u v}`) has coherent nerve
`hcNerve (ULiftEnr C)`, built from the thickenings of `ULift.{max u v} (Fin (n + 1))`, while
Mathlib's `SimplicialNerve C` uses the thickenings of `ULift.{v} (Fin (n + 1))`. Both are
simplicial sets in `SSet.{max u v}`. This file constructs the actual isomorphism

  `ulNerveIso C : hcNerve (ULiftEnr C) ≅ SimplicialNerve C`,

which on an `n`-simplex `G` keeps the objects and reads each hom map through the image of paths
under `ULift.{max u v} (Fin (n + 1)) ≃o ULift.{v} (Fin (n + 1))` and `ULift.down`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory EnrichedCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveUniverseLift

open SimplicialThickening StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

/-! ### Images of paths -/

section Cross

variable {J : Type*} [LinearOrder J] {K : Type*} [LinearOrder K] (e : J ≃o K)

/-- The image of a path under an order isomorphism. -/
def crossObj {i j : J} (p : Path i j) : Path (e i) (e j) where
  I := e '' p.I
  left := ⟨i, p.left, rfl⟩
  right := ⟨j, p.right, rfl⟩
  left_le := by
    rintro _ ⟨k, hk, rfl⟩
    exact e.monotone (p.left_le k hk)
  le_right := by
    rintro _ ⟨k, hk, rfl⟩
    exact e.monotone (p.le_right k hk)

/-- The image functor on path categories. -/
def crossF (i j : J) : Path i j ⥤ Path (e i) (e j) where
  obj := crossObj e
  map f := ⟨⟨⟨Set.image_mono f.1.1.1⟩⟩⟩

lemma path_thin {i j : J} {p q : Path i j} (f g : p ⟶ q) : f = g := by
  rcases f with ⟨⟨⟨_⟩⟩⟩
  rcases g with ⟨⟨⟨_⟩⟩⟩
  rfl

/-- Chains in a path category are determined by their sets. -/
lemma pathCA_ext {i j : J} {m : ℕ} {X Y : ComposableArrows (Path i j) m}
    (h : ∀ k, (X.obj k).I = (Y.obj k).I) : X = Y :=
  CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext (h k)) fun _ _ _ => path_thin _ _

lemma cross_id {m : ℕ} (i : SimplicialThickening J) :
    ((Functor.const (Fin (m + 1))).obj (𝟙 i) ⋙ crossF e i.as i.as :
      ComposableArrows (SimplicialThickening.Path (e i.as) (e i.as)) m) =
      (Functor.const (Fin (m + 1))).obj (𝟙 (⟨e i.as⟩ : SimplicialThickening K)) :=
  pathCA_ext fun _ => by
    change e '' {i.as} = {e i.as}
    exact Set.image_singleton

lemma cross_comp {m : ℕ} (i j k : SimplicialThickening J)
    (σ : ComposableArrows (i ⟶ j) m) (τ : ComposableArrows (j ⟶ k) m) :
    ((σ.prod' τ ⋙ compFunctor i j k) ⋙ crossF e i.as k.as :
      ComposableArrows (SimplicialThickening.Path (e i.as) (e k.as)) m) =
      ((σ ⋙ crossF e i.as j.as).prod' (τ ⋙ crossF e j.as k.as) ⋙
        compFunctor (⟨e i.as⟩ : SimplicialThickening K) ⟨e j.as⟩ ⟨e k.as⟩) :=
  pathCA_ext fun _ => Set.image_union _ _ _

end Cross

/-! ### The comparison of thickenings -/

section Thick

/-- `ULift.{max u v} (Fin (n + 1)) ≃o ULift.{v} (Fin (n + 1))`. -/
def eU (n : ℕ) : ULift.{max u v} (Fin (n + 1)) ≃o ULift.{v} (Fin (n + 1)) where
  toFun i := ⟨i.down⟩
  invFun k := ⟨k.down⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

set_option linter.checkUnivs false in
/-- The thickening of `ULift.{max u v} (Fin (n + 1))`. -/
abbrev TW (n : ℕ) : Type (max u v) := SimplicialThickening (ULift.{max u v} (Fin (n + 1)))

/-- The thickening of `ULift.{v} (Fin (n + 1))`. -/
abbrev TV (n : ℕ) : Type v := SimplicialThickening (ULift.{v} (Fin (n + 1)))

variable {C : Type (max u v)} [Category.{v} C] [SimplicialCategory C] {n : ℕ}

/-- The hom maps of the lift of a simplex of `SimplicialNerve C`. -/
def liftMap (F : EnrichedFunctor SSet.{v} (TV.{v} n) C) (i j : TW.{v, u} n) :
    (EnrichedCategory.Hom (V := SSet.{max u v}) i j) ⟶
      EnrichedCategory.Hom (V := SSet.{max u v}) (C := ULiftEnr C)
        (F.obj ⟨eU.{v, u} n i.as⟩) (F.obj ⟨eU.{v, u} n j.as⟩) where
  app m := ↾fun σ => ULift.up ((F.map ⟨eU n i.as⟩ ⟨eU n j.as⟩).app m
    ((σ : ComposableArrows (SimplicialThickening.Path i.as j.as) m.unop.len) ⋙ crossF (eU.{v, u} n) i.as j.as))
  naturality m m' θ := by
    ext σ
    exact congrArg ULift.up (ConcreteCategory.congr_hom ((F.map _ _).naturality θ)
      ((σ : ComposableArrows (SimplicialThickening.Path i.as j.as) m.unop.len) ⋙ crossF (eU.{v, u} n) i.as j.as))

/-- **The lift of a simplex of `SimplicialNerve C`** to a simplex of `hcNerve (ULiftEnr C)`. -/
def liftF (F : EnrichedFunctor SSet.{v} (TV.{v} n) C) :
    EnrichedFunctor SSet.{max u v} (TW.{v, u} n) (ULiftEnr C) where
  obj i := F.obj ⟨eU n i.as⟩
  map := liftMap F
  map_id i := by
    ext m x
    change ULift.up ((F.map _ _).app m ((Functor.const _).obj (𝟙 i) ⋙ crossF (eU n) i.as i.as)) =
      ULift.up ((eId SSet.{v} (F.obj ⟨eU n i.as⟩)).app m PUnit.unit)
    rw [cross_id (eU.{v, u} n)]
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) m) PUnit.unit)
  map_comp i j k := by
    ext m ⟨σ, τ⟩
    change ULift.up ((F.map _ _).app m ((σ.prod' τ ⋙ compFunctor i j k) ⋙ crossF (eU n) i.as k.as)) =
      ULift.up ((eComp SSet.{v} (F.obj ⟨eU n i.as⟩) (F.obj ⟨eU n j.as⟩) (F.obj ⟨eU n k.as⟩)).app m
        ((F.map _ _).app m (σ ⋙ crossF (eU n) i.as j.as), (F.map _ _).app m (τ ⋙ crossF (eU n) j.as k.as)))
    refine (congrArg (fun X => ULift.up ((F.map _ _).app m X))
      (cross_comp (eU.{v, u} n) (m := m.unop.len) i j k σ τ)).trans ?_
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.map_comp (⟨eU n i.as⟩ : TV.{v} n) ⟨eU n j.as⟩ ⟨eU n k.as⟩) m)
      (((σ ⋙ crossF (eU n) i.as j.as), (τ ⋙ crossF (eU n) j.as k.as)) :
        ((EnrichedCategory.Hom (V := SSet.{v}) (⟨eU n i.as⟩ : TV.{v} n) ⟨eU n j.as⟩) ⊗
          EnrichedCategory.Hom (V := SSet.{v}) (⟨eU n j.as⟩ : TV.{v} n) ⟨eU n k.as⟩).obj m))

/-- The hom maps of the lowering of a simplex of `hcNerve (ULiftEnr C)`. -/
def lowerMap (G : EnrichedFunctor SSet.{max u v} (TW.{v, u} n) (ULiftEnr C)) (i j : TV.{v} n) :
    (EnrichedCategory.Hom (V := SSet.{v}) i j) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (show C from G.obj ⟨(eU.{v, u} n).symm i.as⟩)
        (show C from G.obj ⟨(eU.{v, u} n).symm j.as⟩) where
  app m := ↾fun σ => ((G.map ⟨(eU n).symm i.as⟩ ⟨(eU n).symm j.as⟩).app m
    ((σ : ComposableArrows (SimplicialThickening.Path i.as j.as) m.unop.len) ⋙
      crossF (eU.{v, u} n).symm i.as j.as)).down
  naturality m m' θ := by
    ext σ
    exact congrArg ULift.down (ConcreteCategory.congr_hom ((G.map _ _).naturality θ)
      ((σ : ComposableArrows (SimplicialThickening.Path i.as j.as) m.unop.len) ⋙
        crossF (eU.{v, u} n).symm i.as j.as))

/-- **The lowering of a simplex of `hcNerve (ULiftEnr C)`** to a simplex of `SimplicialNerve C`. -/
def lowerF (G : EnrichedFunctor SSet.{max u v} (TW.{v, u} n) (ULiftEnr C)) :
    EnrichedFunctor SSet.{v} (TV.{v} n) C where
  obj i := G.obj ⟨(eU n).symm i.as⟩
  map := lowerMap G
  map_id i := by
    ext m x
    change ((G.map _ _).app m ((Functor.const _).obj (𝟙 i) ⋙ crossF (eU n).symm i.as i.as)).down =
      (eId SSet.{v} (show C from G.obj ⟨(eU n).symm i.as⟩)).app m PUnit.unit
    rw [cross_id (eU.{v, u} n).symm]
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id _) m) PUnit.unit)
  map_comp i j k := by
    ext m ⟨σ, τ⟩
    change ((G.map _ _).app m ((σ.prod' τ ⋙ compFunctor i j k) ⋙ crossF (eU n).symm i.as k.as)).down =
      (eComp SSet.{v} (show C from G.obj ⟨(eU n).symm i.as⟩) (show C from G.obj ⟨(eU n).symm j.as⟩)
        (show C from G.obj ⟨(eU n).symm k.as⟩)).app m
        (((G.map _ _).app m (σ ⋙ crossF (eU n).symm i.as j.as)).down,
          ((G.map _ _).app m (τ ⋙ crossF (eU n).symm j.as k.as)).down)
    refine (congrArg (fun X => ((G.map _ _).app m X).down)
      (cross_comp (eU.{v, u} n).symm (m := m.unop.len) i j k σ τ)).trans ?_
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (G.map_comp (⟨(eU n).symm i.as⟩ : TW.{v, u} n) ⟨(eU n).symm j.as⟩ ⟨(eU n).symm k.as⟩) m)
      (((σ ⋙ crossF (eU n).symm i.as j.as), (τ ⋙ crossF (eU n).symm j.as k.as)) :
        ((EnrichedCategory.Hom (V := SSet.{max u v}) (⟨(eU n).symm i.as⟩ : TW.{v, u} n)
          ⟨(eU n).symm j.as⟩) ⊗ EnrichedCategory.Hom (V := SSet.{max u v})
            (⟨(eU n).symm j.as⟩ : TW.{v, u} n) ⟨(eU n).symm k.as⟩).obj m))

lemma cross_symm_cross {i j : ULift.{v} (Fin (n + 1))} {m : ℕ}
    (σ : ComposableArrows (SimplicialThickening.Path i j) m) :
    (σ ⋙ crossF (eU.{v, u} n).symm i j) ⋙ crossF (eU.{v, u} n) _ _ = σ :=
  pathCA_ext fun _ => by
    change (eU n) '' ((eU n).symm '' _) = _
    rw [Set.image_image]
    exact Set.image_id' _

lemma cross_cross_symm {i j : ULift.{max u v} (Fin (n + 1))} {m : ℕ}
    (σ : ComposableArrows (SimplicialThickening.Path i j) m) :
    (σ ⋙ crossF (eU.{v, u} n) i j) ⋙ crossF (eU.{v, u} n).symm _ _ = σ :=
  pathCA_ext fun _ => by
    change (eU n).symm '' ((eU n) '' _) = _
    rw [Set.image_image]
    exact Set.image_id' _

theorem lowerF_liftF (F : EnrichedFunctor SSet.{v} (TV.{v} n) C) : lowerF (liftF.{v, u} F) = F := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun i j => ?_
  change lowerMap (liftF.{v, u} F) i j ≫ 𝟙 _ = F.map i j
  rw [Category.comp_id]
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  change (F.map _ _).app m (((σ : ComposableArrows (SimplicialThickening.Path i.as j.as) m.unop.len) ⋙
    crossF (eU.{v, u} n).symm i.as j.as) ⋙ crossF (eU n) _ _) = (F.map i j).app m σ
  exact congrArg (fun X => (F.map i j).app m X) (cross_symm_cross.{v, u} (n := n)
    (σ : ComposableArrows (SimplicialThickening.Path i.as j.as) m.unop.len))

theorem liftF_lowerF (G : EnrichedFunctor SSet.{max u v} (TW.{v, u} n) (ULiftEnr C)) :
    liftF.{v, u} (lowerF G) = G := by
  obtain ⟨Go, Gm, Gi, Gc⟩ := G
  have hm : (liftF.{v, u} (lowerF ⟨Go, Gm, Gi, Gc⟩)).map = Gm := by
    funext i j
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    change ULift.up ((Gm _ _).app m (((σ : ComposableArrows (SimplicialThickening.Path i.as j.as)
      m.unop.len) ⋙ crossF (eU.{v, u} n) i.as j.as) ⋙ crossF (eU n).symm _ _)).down = (Gm i j).app m σ
    exact congrArg (fun X => ULift.up ((Gm i j).app m X).down) (cross_cross_symm.{v, u} (n := n)
      (σ : ComposableArrows (SimplicialThickening.Path i.as j.as) m.unop.len))
  change EnrichedFunctor.mk Go (liftF.{v, u} (lowerF ⟨Go, Gm, Gi, Gc⟩)).map _ _ = _
  congr

theorem liftF_natural {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1))
    (F : EnrichedFunctor SSet.{v} (TV.{v} n) C) :
    liftF.{v, u} ((SimplicialThickening.functor g.uliftMap).comp SSet.{v} F) =
      (SimplicialThickening.functor g.uliftMap).comp SSet.{max u v} (liftF.{v, u} F) := by
  refine EnrichedFunctor.ext SSet.{max u v} (fun _ => rfl) fun i j => ?_
  change liftMap _ i j ≫ 𝟙 _ = _
  rw [Category.comp_id]
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  change ULift.up ((F.map _ _).app m (((σ : ComposableArrows (SimplicialThickening.Path i.as j.as)
      m.unop.len) ⋙ crossF (eU.{v, u} n') i.as j.as) ⋙ SimplicialThickening.functorMap g.uliftMap _ _)) =
    ULift.up ((F.map _ _).app m (((σ : ComposableArrows (SimplicialThickening.Path i.as j.as)
      m.unop.len) ⋙ SimplicialThickening.functorMap g.uliftMap i j) ⋙ crossF (eU.{v, u} n) _ _))
  congr 3
  refine pathCA_ext fun _ => ?_
  change g.uliftMap '' ((eU n') '' _) = (eU n) '' (g.uliftMap '' _)
  rw [Set.image_image, Set.image_image]
  rfl

end Thick

/-! ### The isomorphism of coherent nerves -/

variable (C : Type (max u v)) [Category.{v} C] [SimplicialCategory C]

/-- **`SimplicialNerve C ≅ hcNerve (ULiftEnr C)`.** -/
def ulNerveIsoInv : SimplicialNerve C ≅ StableAdams.SectionedFibrationClassification.Binerve.hcNerve.{max u v, max u v} (ULiftEnr C) :=
  NatIso.ofComponents (fun N => Equiv.toIso
    { toFun := fun F => liftF.{v, u} (n := N.unop.len) F
      invFun := fun G => lowerF G
      left_inv := fun F => lowerF_liftF F
      right_inv := fun G => liftF_lowerF G })
    fun {N N'} f => by
      ext F
      exact liftF_natural f.unop.toOrderHom F

/-- **The coherent nerve of the universe lift is the coherent nerve**:
`hcNerve (ULiftEnr C) ≅ SimplicialNerve C`. -/
def ulNerveIso : StableAdams.SectionedFibrationClassification.Binerve.hcNerve.{max u v, max u v} (ULiftEnr C) ≅ SimplicialNerve C :=
  (ulNerveIsoInv C).symm

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveUniverseLift

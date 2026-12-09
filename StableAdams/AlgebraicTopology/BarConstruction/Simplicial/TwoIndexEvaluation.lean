module

public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.IndexEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two-index evaluation of the simplicial-index bar, any universe

For a bisimplicial set
`L : BisSet.{u}` in an arbitrary universe:
`B2 L = 𝖻((Δᵒᵖ)², L)`, `pairIso L : M L ≅ B2 L`, the weak maps `evOuter`, `evInner`, and the
natural weak map `ev2 L : B2 L ⟶ diag L` (`ev2_app`, `ev2_weak`, `ev2_naturality`).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.TwoIndexU

open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.IndexBarU
open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.BarU (barMap real_weak)
open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar (β res β_res)

/-- The one-index bar as a functor. -/
def Bfun : SSet.{u} ⥤ SSet.{u} where
  obj K := B K
  map φ := Bmap φ
  map_id K := by ext p z; rfl
  map_comp φ ψ := by ext p z; rfl

/-- The one-index evaluation as a natural transformation. -/
def evNat : Bfun ⟶ 𝟭 SSet.{u} where
  app K := ev K
  naturality _ _ φ := ev_naturality φ

variable (L : Bisimplicial.BisSet.{u})

/-- `𝖻((Δᵒᵖ)², L)`. -/
abbrev B2 : SSet.{u} := BarU.real (BarU.discrete (Functor.uncurry.obj L))

/-- The iterated one-index bar `𝖻(Δᵒᵖ, n ↦ 𝖻(Δᵒᵖ, L_{n,•}))`. -/
abbrev M : SSet.{u} := BarU.real (L ⋙ Bfun)

/-- `𝖻(Δᵒᵖ, L)` with `L` as an `SSet`-valued diagram. -/
abbrev BL : SSet.{u} := BarU.real L

/-- **Chains of the product are pairs of chains**: `M L ⟶ B2 L`. -/
def pairMap : M L ⟶ B2 L where
  app p := TypeCat.ofHom fun z => ⟨z.1.prod' z.2.1, z.2.2⟩
  naturality p p' θ := by
    ext z
    rfl

/-- The inverse of `pairMap`. -/
def unpairMap : B2 L ⟶ M L where
  app p := TypeCat.ofHom fun z => ⟨z.1 ⋙ CategoryTheory.Prod.fst _ _,
    ⟨z.1 ⋙ CategoryTheory.Prod.snd _ _, z.2⟩⟩
  naturality p p' θ := by
    ext z
    rfl

/-- **`M L ≅ B2 L`.** -/
def pairIso : M L ≅ B2 L where
  hom := pairMap L
  inv := unpairMap L
  hom_inv_id := by ext p z; rfl
  inv_hom_id := by ext p z; rfl

/-- The evaluation in the second index, objectwise in the first. -/
def evOuter : M L ⟶ BL L := Bisimplicial.diag.map (barMap (Functor.whiskerLeft L evNat))

theorem evOuter_weak : SSetW.IsWeakEquivalence (evOuter L) :=
  real_weak _ fun n => ev_weak (L.obj n)

lemma head_β {p p' : ℕ} (θ : SimplexCategory.mk p' ⟶ SimplexCategory.mk p)
    (σ : ComposableArrows SimplexCategoryᵒᵖ p) :
    L.map (BarU.head σ θ) ≫ L.map (β (res θ σ)).op = L.map (β σ).op ≫ L.map θ.op := by
  have h : BarU.head σ θ ≫ (β (res θ σ)).op = (β σ).op ≫ θ.op :=
    Quiver.Hom.unop_inj (β_res θ σ)
  exact ((L.map_comp _ _).symm.trans (congrArg L.map h)).trans (L.map_comp _ _)

/-- The evaluation in the first index with the second fixed, as a map of bisimplicial sets
`𝖡(Δᵒᵖ, L) ⟶ L`. -/
def evBar : BarU.bar L ⟶ L where
  app n :=
    { app := fun m => TypeCat.ofHom fun z => (L.map (β z.1).op).app m z.2
      naturality := fun m m' φ => by
        ext z
        exact NatTrans.naturality_apply (L.map (β z.1).op) φ z.2 }
  naturality n n' θ := by
    ext m z
    change (L.map (β (res θ.unop z.1)).op).app m ((L.map (BarU.head z.1 θ.unop)).app m z.2) =
      (L.map θ).app m ((L.map (β z.1).op).app m z.2)
    exact congrArg (fun φ => φ.app m z.2) (head_β L θ.unop z.1)

/-- The evaluation `𝖻(Δᵒᵖ, L) ⟶ diag L`. -/
def evInner : BL L ⟶ Bisimplicial.diag.obj L := Bisimplicial.diag.map (evBar L)

theorem evInner_weak : SSetW.IsWeakEquivalence (evInner L) := by
  refine Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun m => ?_
  exact ev_weak (L.flip.obj m)

/-- **The two-index evaluation** `𝖻((Δᵒᵖ)², L) ⟶ diag L`. -/
def ev2 : B2 L ⟶ Bisimplicial.diag.obj L := (pairIso L).inv ≫ evOuter L ≫ evInner L

/-- On a chain `ρ` of `(Δᵒᵖ)²` with `x ∈ L(ρ₀)`, `ev2` is `L(β(ρ₁), β(ρ₂)) x`. -/
lemma ev2_app {p : SimplexCategoryᵒᵖ} (z : (B2 L).obj p) :
    (ev2 L).app p z = (L.map (β (z.1 ⋙ CategoryTheory.Prod.fst _ _)).op).app p
      ((L.obj (z.1.obj 0).1).map (β (z.1 ⋙ CategoryTheory.Prod.snd _ _)).op z.2) := rfl

/-- **`ev2` is a weak equivalence.** -/
theorem ev2_weak : SSetW.IsWeakEquivalence (ev2 L) :=
  ((SSetW.isWeakEquivalence_of_isIso _).comp (evOuter_weak L)).comp (evInner_weak L)

/-- `𝖻((Δᵒᵖ)², -)` on maps of bisimplicial sets. -/
def B2map {L L' : Bisimplicial.BisSet.{u}} (g : L ⟶ L') : B2 L ⟶ B2 L' :=
  Bisimplicial.diag.map (barMap (Functor.whiskerRight (Functor.uncurry.map g)
    (Functor.const SimplexCategoryᵒᵖ)))

lemma aux_nat {L L' : Bisimplicial.BisSet.{u}} (g : L ⟶ L') {a b : SimplexCategoryᵒᵖ}
    (f₁ : a ⟶ b) {c d : SimplexCategoryᵒᵖ} (f₂ : c ⟶ d) (x : (L.obj a).obj c) :
    (L'.map f₁).app d ((L'.obj a).map f₂ ((g.app a).app c x)) =
      (g.app b).app d ((L.map f₁).app d ((L.obj a).map f₂ x)) := by
  rw [← NatTrans.naturality_apply (g.app a) f₂ x]
  exact (congrArg (fun φ => φ.app d ((L.obj a).map f₂ x)) (g.naturality f₁)).symm

/-- **Naturality of the two-index evaluation** in maps of bisimplicial sets. -/
theorem ev2_naturality {L L' : Bisimplicial.BisSet.{u}} (g : L ⟶ L') :
    B2map g ≫ ev2 L' = ev2 L ≫ Bisimplicial.diag.map g := by
  ext p z
  exact aux_nat g _ _ z.2

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.TwoIndexU

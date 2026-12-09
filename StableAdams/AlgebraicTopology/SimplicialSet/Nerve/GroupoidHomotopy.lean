module

public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Homotopies of maps into groupoid nerves are natural isomorphisms

For a simplicial set `K` and a groupoid `G`, a map `f : K ⟶ N G` corresponds by the nerve
adjunction to a functor `Φ f : ho K ⥤ G`. This file proves that two maps are simplicially
homotopic exactly when the corresponding functors are naturally isomorphic
(`nonempty_homotopy_iff`).

The proof uses Mathlib's identification `ho (K ⊗ Δ[1]) ≌ ho K × ho Δ[1]`
(`SSet.Truncated.HomotopyCategory.BinaryProduct`) and the thin functor `ho Δ[1] ⥤ Fin 2`.
A homotopy `H : K ⊗ Δ[1] ⟶ N G` becomes a functor `ho K × ho Δ[1] ⥤ G`. Evaluating it on the
edge `0 ⟶ 1` of `Δ[1]` gives the natural isomorphism. Conversely, a natural isomorphism `θ`
gives the functor `ho Δ[1] ⥤ Fin 2 ⥤ (ho K ⥤ G)` sending the edge to `θ`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet Opposite
open SimplexCategory.Truncated SimplicialObject.Truncated

namespace StableAdams.EtaleHomotopyType

namespace NerveHomotopy

open SSet.Truncated.HomotopyCategory

variable {K : SSet.{u}} {G : Type u} [Groupoid.{u} G]

/-- The functor `ho K ⥤ G` of a map into the nerve. -/
def Φ (f : K ⟶ nerveFunctor.obj (Cat.of G)) : K.HomotopyCategory ⥤ G :=
  ((nerveAdjunction.homEquiv K (Cat.of G)).symm f).toFunctor

lemma Φ_comp {L : SSet.{u}} (a : L ⟶ K) (f : K ⟶ nerveFunctor.obj (Cat.of G)) :
    Φ (a ≫ f) = SSet.mapHomotopyCategory a ⋙ Φ f := by
  unfold Φ
  rw [nerveAdjunction.homEquiv_naturality_left_symm]
  rfl

lemma Φ_injective : Function.Injective (Φ (K := K) (G := G)) := by
  intro f g h
  apply (nerveAdjunction.homEquiv K (Cat.of G)).symm.injective
  exact Cat.Hom.ext h

/-- The vertices of `Δ[1]`. -/
abbrev v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
/-- The vertices of `Δ[1]`. -/
abbrev v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The index of a vertex of `Δ[1]`. -/
def idx (v : (Δ[1] : SSet.{u}) _⦋0⦌) : Fin 2 := stdSimplex.asOrderHom v 0

lemma idx_le {x y : ((SSet.truncation 2).obj (Δ[1] : SSet.{u})) _⦋0⦌₂}
    (e : SSet.Truncated.Edge x y) : idx x ≤ idx y := by
  let E : (Δ[1] : SSet.{u}) _⦋1⦌ := e.edge
  have hs : (Δ[1] : SSet.{u}).δ 1 E = x := e.src_eq
  have ht : (Δ[1] : SSet.{u}).δ 0 E = y := e.tgt_eq
  have h0 : idx ((Δ[1] : SSet.{u}).δ 1 E) = stdSimplex.asOrderHom E 0 := rfl
  have h1 : idx ((Δ[1] : SSet.{u}).δ 0 E) = stdSimplex.asOrderHom E 1 := rfl
  calc idx x = stdSimplex.asOrderHom E 0 := (congrArg idx hs).symm.trans h0
    _ ≤ stdSimplex.asOrderHom E 1 := (stdSimplex.asOrderHom E).monotone (by decide)
    _ = idx y := h1.symm.trans (congrArg idx ht)

/-- **The thin functor** `ho Δ[1] ⥤ Fin 2`. -/
def ρ : ((SSet.truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory ⥤ Fin 2 :=
  lift (fun v => idx v) (fun e => homOfLE (idx_le e)) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The edge `0 ⟶ 1` of `Δ[1]`. -/
def e01 : SSet.Truncated.Edge (X := (SSet.truncation 2).obj (Δ[1] : SSet.{u})) v0 v1 where
  edge := (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌)
  src_eq := by
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl
  tgt_eq := by
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl

/-- The edge `0 ⟶ 1` as a morphism of `ho Δ[1]`. -/
abbrev a01 : (mk v0 : ((SSet.truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory) ⟶ mk v1 :=
  homMk e01

variable (K) in
/-- The inclusion of `ho K` at the vertex `v` of `Δ[1]`. -/
abbrev incl (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    K.HomotopyCategory ⥤ ((SSet.truncation 2).obj K).HomotopyCategory ×
      ((SSet.truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory :=
  (𝟭 _).prod' ((Functor.const _).obj (mk v))

variable (K) in
/-- `ho (K × Δ[1]) ⥤ ...`, the inverse of the product comparison, typed at `K ⊗ Δ[1]`. -/
abbrev inv' : ((SSet.truncation 2).obj K).HomotopyCategory ×
      ((SSet.truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory ⥤ (K ⊗ Δ[1]).HomotopyCategory :=
  BinaryProduct.inverse ((SSet.truncation 2).obj K) ((SSet.truncation 2).obj (Δ[1] : SSet.{u}))

variable (K) in
/-- The product comparison, typed at `K ⊗ Δ[1]`. -/
abbrev fun' : (K ⊗ Δ[1]).HomotopyCategory ⥤ ((SSet.truncation 2).obj K).HomotopyCategory ×
      ((SSet.truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory :=
  BinaryProduct.functor ((SSet.truncation 2).obj K) ((SSet.truncation 2).obj (Δ[1] : SSet.{u}))

lemma inv'_comp_fun' : inv' K ⋙ fun' K = 𝟭 _ :=
  BinaryProduct.inverse_comp_functor _ _

/-- Morphisms of edges with propositionally equal endpoints and equal underlying simplices. -/
lemma homMk_congr {V : SSet.Truncated.{u} 2} {a b a' b' : V _⦋0⦌₂}
    (e : SSet.Truncated.Edge a b) (e' : SSet.Truncated.Edge a' b') (ha : a = a') (hb : b = b')
    (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg mk ha) ≫ homMk e' ≫ eqToHom (congrArg mk hb).symm := by
  subst ha hb
  obtain rfl : e = e' := SSet.Truncated.Edge.ext h
  simp

lemma lift_const_app_zero (v : (Δ[1] : SSet.{u}) _⦋0⦌) (x : K _⦋0⦌) :
    (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v)).app _ x = (x, v) := by
  refine Prod.ext rfl ?_
  change (SSet.const v : K ⟶ Δ[1]).app _ x = v
  rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  rfl

lemma lift_const_edge (v : (Δ[1] : SSet.{u}) _⦋0⦌) (x : K _⦋1⦌) :
    (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v)).app _ x = (x, (Δ[1] : SSet.{u}).σ 0 v) := by
  refine Prod.ext rfl ?_
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- `ho` of the inclusion `lift 𝟙 (const v) : K ⟶ K ⊗ Δ[1]`. -/
lemma mapHo_lift_const (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    SSet.mapHomotopyCategory (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v)) =
      incl K v ⋙ inv' K :=
  functor_ext
    (fun x => (congrArg (fun z : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌ =>
      (mk (V := (SSet.truncation 2).obj (K ⊗ Δ[1])) z)) (lift_const_app_zero v x) :))
    (fun x y e => by
      exact homMk_congr (V := (SSet.truncation 2).obj (K ⊗ Δ[1]))
        (e.map ((SSet.truncation 2).map (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v))))
        (e.tensor (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj (Δ[1] : SSet.{u})) v))
        (lift_const_app_zero v x) (lift_const_app_zero v y) (lift_const_edge v e.edge))

lemma mapHo_ι₀ : SSet.mapHomotopyCategory (ι₀ : K ⟶ K ⊗ Δ[1]) =
    incl K v0 ⋙ inv' K :=
  mapHo_lift_const v0

lemma mapHo_ι₁ : SSet.mapHomotopyCategory (ι₁ : K ⟶ K ⊗ Δ[1]) =
    incl K v1 ⋙ inv' K :=
  mapHo_lift_const v1

/-- Precomposing an uncurried functor with an inclusion evaluates the flipped curried functor. -/
lemma incl_comp_eq {C : Type*} [Category C] (P : ((SSet.truncation 2).obj K).HomotopyCategory ×
      ((SSet.truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory ⥤ C)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    incl K v ⋙ P = (Functor.curry.obj P).flip.obj (mk v) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => by simp)

/-- **A homotopy gives a natural isomorphism.** -/
def isoOfHomotopy {f g : K ⟶ nerveFunctor.obj (Cat.of G)} (H : SSet.Homotopy f g) :
    Φ f ≅ Φ g :=
  let P := inv' K ⋙ Φ H.h
  have e0 : Φ f = (Functor.curry.obj P).flip.obj (mk v0) := by
    rw [← H.h₀, Φ_comp, mapHo_ι₀, Functor.assoc, incl_comp_eq]
  have e1 : Φ g = (Functor.curry.obj P).flip.obj (mk v1) := by
    rw [← H.h₁, Φ_comp, mapHo_ι₁, Functor.assoc, incl_comp_eq]
  have : IsIso ((Functor.curry.obj P).flip.map a01) := by
    have : ∀ x, IsIso (((Functor.curry.obj P).flip.map a01).app x) := fun _ => inferInstance
    exact NatIso.isIso_of_isIso_app _
  eqToIso e0 ≪≫ asIso ((Functor.curry.obj P).flip.map a01) ≪≫ eqToIso e1.symm

/-- The functor `ho Δ[1] ⥤ (ho K ⥤ G)` sending the edge `0 ⟶ 1` to a natural transformation. -/
def edgeFunctor {F₀ F₁ : K.HomotopyCategory ⥤ G} (θ : F₀ ⟶ F₁) :
    ((SSet.truncation 2).obj (Δ[1] : SSet.{u})).HomotopyCategory ⥤ (K.HomotopyCategory ⥤ G) :=
  ρ ⋙ ComposableArrows.mk₁ θ

/-- **A natural isomorphism gives a homotopy.** -/
def homotopyOfIso {f g : K ⟶ nerveFunctor.obj (Cat.of G)} (θ : Φ f ≅ Φ g) :
    SSet.Homotopy f g :=
  let P := Functor.uncurry.obj (edgeFunctor θ.hom).flip
  let Hh : K ⊗ Δ[1] ⟶ nerveFunctor.obj (Cat.of G) :=
    nerveAdjunction.homEquiv _ _ (fun' K ⋙ P).toCatHom
  have hΦ : Φ Hh = fun' K ⋙ P := by
    unfold Φ
    simp only [Hh, Equiv.symm_apply_apply]
    rfl
  have hQ : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, incl K v ⋙ P = (edgeFunctor θ.hom).obj (mk v) :=
    fun v => CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => by simp [P])
  have hP : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      Φ (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v) ≫ Hh) = (edgeFunctor θ.hom).obj (mk v) := by
    intro v
    rw [Φ_comp, mapHo_lift_const, Functor.assoc, hΦ, ← Functor.assoc (inv' K), inv'_comp_fun',
      Functor.id_comp, hQ]
  StableAdams.EtaleHomotopyType.HoLim.mkHomotopy Hh
    (Φ_injective ((hP v0).trans (rfl : (edgeFunctor θ.hom).obj (mk v0) = Φ f)))
    (Φ_injective ((hP v1).trans (rfl : (edgeFunctor θ.hom).obj (mk v1) = Φ g)))

/-- **Homotopy of maps into a groupoid nerve is natural isomorphism of the functors.** -/
theorem nonempty_homotopy_iff (f g : K ⟶ nerveFunctor.obj (Cat.of G)) :
    Nonempty (SSet.Homotopy f g) ↔ Nonempty (Φ f ≅ Φ g) :=
  ⟨fun ⟨H⟩ => ⟨isoOfHomotopy H⟩, fun ⟨θ⟩ => ⟨homotopyOfIso θ⟩⟩

end NerveHomotopy

end StableAdams.EtaleHomotopyType

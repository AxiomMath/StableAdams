/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.FactorEqualizer
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.FactorGerm
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stalk formula for finite affine direct images, elementwise

Let `B` be a finite `A`-algebra, `f = Spec B ⟶ Spec A`, and `ȳ = Spec Ω ⟶ Spec A` a geometric
point with `Ω` **algebraically closed**. For an abelian étale sheaf `F` on `Spec B`, the stalk
comparison maps `stalkMap xb F : (f_* F)_ȳ ⟶ F_xb`, for `xb` in the geometric fibre:

* **`stalkMap_finite_injective`**: are jointly injective;
* **`stalkMap_finite_surjective`**: are jointly surjective onto `∏_{xb} F_xb`: any family of germs
  is the image of a single element of `(f_* F)_ȳ`.

So `(f_* F)_ȳ → ∏_{x̄ ↦ ȳ} F_x̄` is bijective (SGA 4 VIII 5.5, finite affine case).

Ingredients: geometric points of the fibre are `A`-algebra maps `ψ : B → Ω`
(`fibPtOf_surjective`); split stages are cofinal; the factors of a split stage form a
disjoint cover of `W ×_Y X`, reindexed by points through `geomPtMax` (`IsDisjointCover.reindex`); germ realization and germ killing at each point, stated here
without the auxiliary `B`-algebra structure on `Ω` (`kill_step`, `kill_mono`, `germ_step`,
`germ_mono`). Algebraic closedness is necessary for the product form: for separably closed,
non-perfect `Ω` a purely inseparable point has no `Ω`-point.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct CommRingCat
  GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

open Constructible

/-- Disjoint covers can be reindexed along an equivalence. -/
lemma _root_.StableAdams.EtaleHomotopyType.Constructible.IsDisjointCover.reindex {X : Scheme.{u}}
    {ι ι' : Type u} {T : X.Etale} {Z : ι → X.Etale} {π : ∀ i, Z i ⟶ T} (h : IsDisjointCover π)
    (e : ι' ≃ ι) : IsDisjointCover (fun i' => π (e i')) where
  mono i' := h.mono (e i')
  cover t := by
    obtain ⟨i, y, hy⟩ := h.cover t
    obtain ⟨i', rfl⟩ := e.surjective i
    exact ⟨i', y, hy⟩
  disj i j hij y y' := h.disj (e i) (e j) (fun h' => hij (e.injective h')) y y'

/-- Elementwise form of the stalk comparison on germs. -/
lemma stalkMap_apply_germ {X Y : Scheme.{u}} {f : X ⟶ Y} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {yb : Spec (.of Ω) ⟶ Y} (xb : FibPt f yb) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) (v : (Y.pointSmallEtale yb).fiber.obj V)
    (s : ToType (((directImage f AddCommGrpCat.{u}).obj F).obj.obj (op V))) :
    stalkMap AddCommGrpCat.{u} xb F
        ((Y.pointSmallEtale yb).toPresheafFiber V v ((directImage f _).obj F).obj s) =
      (X.pointSmallEtale xb.1).toPresheafFiber _ (liftPt xb v) F.obj s := by
  exact ConcreteCategory.congr_hom (toPresheafFiber_stalkMap AddCommGrpCat.{u} xb F V v) s

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω] [IsAlgClosed Ω]
  (B : Type u) [CommRing B] [Algebra A B]

omit [IsAlgClosed Ω] in
/-- **Points of the geometric fibre are `A`-algebra maps `B → Ω`.** -/
theorem fibPtOf_surjective (xb : FibPt (specMor A B) (specMor A Ω)) :
    ∃ ψ : B →ₐ[A] Ω, fibPtOf B ψ = xb := by
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of B ⟶ CommRingCat.of Ω, Spec.map φ = xb.1 :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  have h2 : Spec.map φ ≫ specMor A B = specMor A Ω := by rw [hφ]; exact xb.2
  rw [← Spec.map_comp] at h2
  have h3 := congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  refine ⟨{ φ.hom with commutes' := fun a => congrArg (fun χ => χ a) h3 }, Subtype.ext ?_⟩
  exact hφ

variable [Module.Finite A B] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))]

variable {B}

/-- The canonical map at the point `ψ`, without the auxiliary `B`-algebra structure. -/
def canonG {S T : SplitStage A Ω B} (τ : S ⟶ T) (ψ : B →ₐ[A] Ω) :
    stageFacEt B T (geomPtMax B ψ) ⟶ (etPull (specMor A B)).obj (stageEt S.N) :=
  stageInc B T (geomPtMax B ψ) ≫ (etPull (specMor A B)).map (stageHom τ.1)

/-- The factor point at `ψ`. -/
def factorPtG (T : SplitStage A Ω B) (ψ : B →ₐ[A] Ω) :
    ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).fiber.obj (stageFacEt B T (geomPtMax B ψ)) :=
  letI := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  factorPt T

/-- The factor transition at `ψ`. -/
def facTransG {T T' : SplitStage A Ω B} (u : T ⟶ T') (ψ : B →ₐ[A] Ω) :
    stageFacEt B T' (geomPtMax B ψ) ⟶ stageFacEt B T (geomPtMax B ψ) :=
  letI := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  facTrans u

lemma stageInc_factorPtG (T : SplitStage A Ω B) (ψ : B →ₐ[A] Ω) :
    ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).fiber.map (stageInc B T (geomPtMax B ψ))
      (factorPtG T ψ) = liftPt (fibPtOf B ψ) (stagePtEt T.N) := by
  let _i : Algebra B Ω := ψ.toRingHom.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  exact stageInc_factorPt T

variable (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u})

lemma kill_step (ψ : B →ₐ[A] Ω) {S T : SplitStage A Ω B} (τ : S ⟶ T)
    (x : F.obj.obj (op ((etPull (specMor A B)).obj (stageEt S.N))))
    (hx : ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).toPresheafFiber _
      (liftPt (fibPtOf B ψ) (stagePtEt S.N)) F.obj x = 0) :
    ∃ (T' : SplitStage A Ω B) (u : T ⟶ T'), F.obj.map (canonG (τ ≫ u) ψ).op x = 0 := by
  let _i : Algebra B Ω := ψ.toRingHom.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  exact exists_canon_kill F τ x hx

lemma kill_mono (ψ : B →ₐ[A] Ω) {S T T' : SplitStage A Ω B} (τ : S ⟶ T) (u : T ⟶ T')
    (x : F.obj.obj (op ((etPull (specMor A B)).obj (stageEt S.N))))
    (h : F.obj.map (canonG τ ψ).op x = 0) : F.obj.map (canonG (τ ≫ u) ψ).op x = 0 := by
  let _i : Algebra B Ω := ψ.toRingHom.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  have hc : canonG (τ ≫ u) ψ = facTransG u ψ ≫ canonG τ ψ := (canon_comp τ u).symm
  rw [hc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h, map_zero]

lemma germ_step (ψ : B →ₐ[A] Ω) (S : SplitStage A Ω B)
    (p : ToType (((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).presheafFiber.obj F.obj)) :
    ∃ (T : SplitStage A Ω B) (_ : S ⟶ T) (σ : F.obj.obj (op (stageFacEt B T (geomPtMax B ψ)))),
      ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).toPresheafFiber _ (factorPtG T ψ)
        F.obj σ = p := by
  let _i : Algebra B Ω := ψ.toRingHom.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  exact exists_germ_factor F S p

lemma germ_mono (ψ : B →ₐ[A] Ω) {T T' : SplitStage A Ω B} (u : T ⟶ T')
    (σ : F.obj.obj (op (stageFacEt B T (geomPtMax B ψ)))) :
    ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).toPresheafFiber _ (factorPtG T' ψ)
        F.obj (F.obj.map (facTransG u ψ).op σ) =
      ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).toPresheafFiber _ (factorPtG T ψ)
        F.obj σ := by
  let _i : Algebra B Ω := ψ.toRingHom.toAlgebra
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  rw [Point.toPresheafFiber_w_apply]
  exact congrArg (fun z => ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).toPresheafFiber _ z
    F.obj σ) (facTrans_pt u)

variable (B) in
/-- **Joint injectivity of the stalk comparison for finite affine direct images.** -/
theorem stalkMap_finite_injective' [DecidableEq (B →ₐ[A] Ω)] [Fintype (B →ₐ[A] Ω)]
    (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u})
    (z : ToType (((Spec (.of A)).pointSmallEtale (specMor A Ω)).sheafFiber.obj
      ((directImage (specMor A B) AddCommGrpCat.{u}).obj F)))
    (hz : ∀ xb : FibPt (specMor A B) (specMor A Ω), stalkMap AddCommGrpCat.{u} xb F z = 0) :
    z = 0 := by
  obtain ⟨W, w, t, rfl⟩ := Point.toPresheafFiber_jointly_surjective
    ((Spec (.of A)).pointSmallEtale (specMor A Ω)) z
  obtain ⟨S₀, m, hm⟩ := exists_splitStage_map B W w
  let t₀ : ToType (F.obj.obj (op ((etPull (specMor A B)).obj (stageEt S₀.N)))) :=
    F.obj.map ((etPull (specMor A B)).map m).op t
  have hz₀ : ((Spec (.of A)).pointSmallEtale (specMor A Ω)).toPresheafFiber W w
      ((directImage (specMor A B) _).obj F).obj t =
      ((Spec (.of A)).pointSmallEtale (specMor A Ω)).toPresheafFiber _ (stagePtEt S₀.N)
      ((directImage (specMor A B) _).obj F).obj t₀ := by
    rw [← hm, ← Point.toPresheafFiber_w_apply]
    rfl
  refine hz₀.trans ?_
  have hk : ∀ ψ : B →ₐ[A] Ω, ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).toPresheafFiber _
      (liftPt (fibPtOf B ψ) (stagePtEt S₀.N)) F.obj t₀ = 0 := fun ψ =>
    (stalkMap_apply_germ (fibPtOf B ψ) F (stageEt S₀.N) (stagePtEt S₀.N) t₀).symm.trans
      ((congrArg (stalkMap AddCommGrpCat.{u} (fibPtOf B ψ) F) hz₀).symm.trans (hz (fibPtOf B ψ)))
  have key : ∀ s : Finset (B →ₐ[A] Ω), ∃ (T : SplitStage A Ω B) (τ : S₀ ⟶ T),
      ∀ ψ ∈ s, F.obj.map (canonG τ ψ).op t₀ = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨S₀, 𝟙 _, by simp⟩
    | @insert ψ s hψ ih =>
      obtain ⟨T, τ, hτ⟩ := ih
      obtain ⟨T', u, hu⟩ := kill_step F ψ τ t₀ (hk ψ)
      refine ⟨T', τ ≫ u, fun ψ' hψ' => ?_⟩
      rcases Finset.mem_insert.1 hψ' with rfl | h'
      · exact hu
      · exact kill_mono F ψ' τ u t₀ (hτ ψ' h')
  obtain ⟨T, τ, hτ⟩ := key Finset.univ
  let t₁ : ToType (F.obj.obj (op ((etPull (specMor A B)).obj (stageEt T.N)))) :=
    F.obj.map ((etPull (specMor A B)).map (stageHom τ.1)).op t₀
  have ht₁ : t₁ = 0 := ext_disjoint ((isDisjointCover_stage B T).reindex (geomPtMax B)) F t₁ 0
    (fun ψ => by
      rw [map_zero]
      change F.obj.map (stageInc B T (geomPtMax B ψ)).op
        (F.obj.map ((etPull (specMor A B)).map (stageHom τ.1)).op t₀) = 0
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      exact hτ ψ (Finset.mem_univ _))
  rw [← stageHom_pt τ.1]
  refine (Point.toPresheafFiber_w_apply _ (stageHom τ.1) (stagePtEt T.N)
    ((directImage (specMor A B) AddCommGrpCat.{u}).obj F).obj
    (t₀ : ToType (((directImage (specMor A B) AddCommGrpCat.{u}).obj F).obj.obj
      (op (stageEt S₀.N))))).symm.trans ?_
  change ((Spec (.of A)).pointSmallEtale (specMor A Ω)).toPresheafFiber _ (stagePtEt T.N)
    ((directImage (specMor A B) _).obj F).obj t₁ = 0
  rw [ht₁]
  exact map_zero _

variable (B) in
/-- **Joint surjectivity of the stalk comparison for finite affine direct images.** -/
theorem stalkMap_finite_surjective' [DecidableEq (B →ₐ[A] Ω)] [Fintype (B →ₐ[A] Ω)]
    (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u})
    (p : ∀ xb : FibPt (specMor A B) (specMor A Ω),
      ToType (((Spec (.of B)).pointSmallEtale xb.1).sheafFiber.obj F)) :
    ∃ z : ToType (((Spec (.of A)).pointSmallEtale (specMor A Ω)).sheafFiber.obj
        ((directImage (specMor A B) AddCommGrpCat.{u}).obj F)),
      ∀ xb, stalkMap AddCommGrpCat.{u} xb F z = p xb := by
  obtain ⟨S₀⟩ := SplitStage.nonempty (A := A) (Ω := Ω) B
  have key : ∀ s : Finset (B →ₐ[A] Ω), ∃ (T : SplitStage A Ω B)
      (σ : ∀ ψ, ToType (F.obj.obj (op (stageFacEt B T (geomPtMax B ψ))))),
      ∀ ψ ∈ s, ((Spec (.of B)).pointSmallEtale (fibPtOf B ψ).1).toPresheafFiber _
        (factorPtG T ψ) F.obj (σ ψ) = p (fibPtOf B ψ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨S₀, fun _ => 0, by simp⟩
    | @insert ψ s hψ ih =>
      obtain ⟨T, σ, hσ⟩ := ih
      obtain ⟨T', u, σψ, hσψ⟩ := germ_step F ψ T (p (fibPtOf B ψ))
      refine ⟨T', Function.update (fun ψ' => F.obj.map (facTransG u ψ').op (σ ψ')) ψ σψ,
        fun ψ' hψ' => ?_⟩
      by_cases hne : ψ' = ψ
      · subst hne
        rw [Function.update_self]
        exact hσψ
      · rw [Function.update_of_ne hne, germ_mono]
        exact hσ ψ' ((Finset.mem_insert.1 hψ').resolve_left hne)
  obtain ⟨T, σ, hσ⟩ := key Finset.univ
  obtain ⟨s, hs⟩ := exists_glue_disjoint_ab ((isDisjointCover_stage B T).reindex (geomPtMax B)) F σ
  refine ⟨((Spec (.of A)).pointSmallEtale (specMor A Ω)).toPresheafFiber _ (stagePtEt T.N)
    ((directImage (specMor A B) _).obj F).obj s, fun xb => ?_⟩
  obtain ⟨ψ, rfl⟩ := fibPtOf_surjective B xb
  refine (stalkMap_apply_germ (fibPtOf B ψ) F (stageEt T.N) (stagePtEt T.N) s).trans ?_
  rw [← stageInc_factorPtG, ← Point.toPresheafFiber_w_apply]
  have := hs ψ
  change F.obj.map (stageInc B T (geomPtMax B ψ)).op s = σ ψ at this
  rw [this]
  exact hσ ψ (Finset.mem_univ _)

omit [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] in
variable (B) in
/-- **Joint injectivity of the stalk comparison for finite affine direct images.** -/
theorem stalkMap_finite_injective (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u})
    (z : ToType (((Spec (.of A)).pointSmallEtale (specMor A Ω)).sheafFiber.obj
      ((directImage (specMor A B) AddCommGrpCat.{u}).obj F)))
    (hz : ∀ xb : FibPt (specMor A B) (specMor A Ω), stalkMap AddCommGrpCat.{u} xb F z = 0) :
    z = 0 := by
  classical
  have : Finite (MaximalSpectrum ((Sh A Ω) ⊗[A] B)) := finite_maximalSpectrum_tensor (Ω := Ω) B
  have := Fintype.ofFinite (MaximalSpectrum ((Sh A Ω) ⊗[A] B))
  have : Fintype (B →ₐ[A] Ω) := Fintype.ofEquiv _ (geomPtMax B).symm
  exact stalkMap_finite_injective' B F z hz

omit [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] in
variable (B) in
/-- **Joint surjectivity of the stalk comparison for finite affine direct images.** -/
theorem stalkMap_finite_surjective (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u})
    (p : ∀ xb : FibPt (specMor A B) (specMor A Ω),
      ToType (((Spec (.of B)).pointSmallEtale xb.1).sheafFiber.obj F)) :
    ∃ z : ToType (((Spec (.of A)).pointSmallEtale (specMor A Ω)).sheafFiber.obj
        ((directImage (specMor A B) AddCommGrpCat.{u}).obj F)),
      ∀ xb, stalkMap AddCommGrpCat.{u} xb F z = p xb := by
  classical
  have : Finite (MaximalSpectrum ((Sh A Ω) ⊗[A] B)) := finite_maximalSpectrum_tensor (Ω := Ω) B
  have := Fintype.ofFinite (MaximalSpectrum ((Sh A Ω) ⊗[A] B))
  have : Fintype (B →ₐ[A] Ω) := Fintype.ofEquiv _ (geomPtMax B).symm
  exact stalkMap_finite_surjective' B F p

omit [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] in
variable (B) in
/-- **The stalk formula for finite affine direct images**:
`(f_* F)_ȳ ≅ ∏_{x̄ ↦ ȳ} F_x̄` for `f = Spec B ⟶ Spec A`, `B` finite over `A`, `Ω` algebraically
closed, and every abelian étale sheaf `F` on `Spec B`. -/
theorem isIso_stalkComp_finite (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (stalkComp AddCommGrpCat.{u} (f := specMor A B) (specMor A Ω) F) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hπ : ∀ (z : ToType (((Spec (.of A)).pointSmallEtale (specMor A Ω)).sheafFiber.obj
      ((directImage (specMor A B) AddCommGrpCat.{u}).obj F))) (xb : FibPt (specMor A B)
        (specMor A Ω)),
      Pi.π (fun xb : FibPt (specMor A B) (specMor A Ω) =>
        ((Spec (.of B)).pointSmallEtale xb.1).sheafFiber.obj F) xb (stalkComp AddCommGrpCat.{u} (f := specMor A B) (specMor A Ω) F z) =
        stalkMap AddCommGrpCat.{u} xb F z := fun z xb =>
    ConcreteCategory.congr_hom (stalkComp_π AddCommGrpCat.{u} F xb) z
  refine ⟨fun z z' hzz => ?_, fun q => ?_⟩
  · have h0 := stalkMap_finite_injective B F (z - z') (fun xb => by
      rw [map_sub, ← hπ, ← hπ, hzz, sub_self])
    exact sub_eq_zero.1 h0
  · obtain ⟨z, hz⟩ := stalkMap_finite_surjective B F (fun xb => Pi.π (fun xb : FibPt (specMor A B) (specMor A Ω) =>
        ((Spec (.of B)).pointSmallEtale xb.1).sheafFiber.obj F) xb q)
    refine ⟨z, (Limits.Concrete.productEquiv _).injective (funext fun xb => ?_)⟩
    rw [Limits.Concrete.productEquiv_apply_apply, Limits.Concrete.productEquiv_apply_apply, hπ, hz]

end StrictHenselization

end StableAdams.EtaleHomotopyType

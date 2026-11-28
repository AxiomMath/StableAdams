/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.EtaleNeighborhood.FactorEqualizer
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Germs at a geometric point through stage factors

Setting: `f = Spec B ⟶ Spec A` with `B` finite, `Ω` algebraically closed with
an `A`-compatible `B`-algebra structure, `x̄` the point of `Spec B`, `Z_T` the factor at `x̄` of a
split stage `T`.

* `stageHom_comp`, `etPull_map_fst`, `etPull_map_snd`;
* **`facTrans_stageInc`**: factor inclusions are natural in the stage;
* `canon t : Z_T ⟶ W_S ×_Y X` for `t : S ⟶ T`, the factor inclusion followed by base change of
  `W_T ⟶ W_S`. **`canon_comp`**: `facTrans u ≫ canon t = canon (t ≫ u)`. **`canon_pt`**: it sends
  `factorPt T` to the lifted point `(w_S, x̄)`.

For an abelian étale sheaf `F` on `Spec B`:

* **`exists_germ_factor`**: every element of the stalk `F_x̄` is the germ at `factorPt T` of a
  section over the factor `Z_T` of some split stage `T` after `S` (`exists_stageFac_lift`);
* **`exists_canon_kill`**: if a section `x` over `W_S ×_Y X` has zero germ at the lifted point,
  then `canon (t ≫ u)` kills it for some later stage. This uses `exists_stageFac_lift`,
  `exists_facTrans_eq` and `canon_comp`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct CommRingCat
  GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

open Constructible

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]

lemma stageHom_comp [IsSepClosed Ω] {N L K : PtNbhd A Ω} (g : N ⟶ L) (h : L ⟶ K) :
    stageHom (g ≫ h) = stageHom h ≫ stageHom g := by
  apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
  change Spec.map (ofHom (h.u.comp g.u).toRingHom) =
    Spec.map (ofHom h.u.toRingHom) ≫ Spec.map (ofHom g.u.toRingHom)
  rw [← Spec.map_comp]
  rfl

variable {X Y : Scheme.{u}} (φ : X ⟶ Y)

lemma etPull_map_fst {W W' : Y.Etale} (g : W ⟶ W') :
    ((etPull φ).map g).left ≫ pullback.fst W'.hom φ = pullback.fst W.hom φ ≫ g.left := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

lemma etPull_map_snd {W W' : Y.Etale} (g : W ⟶ W') :
    ((etPull φ).map g).left ≫ pullback.snd W'.hom φ = pullback.snd W.hom φ := by
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  exact pullback.lift_snd _ _ _

variable {B : Type u} [CommRing B] [Algebra A B] [Algebra B Ω] [IsScalarTower A B Ω]
  [Module.Finite A B] [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] [IsAlgClosed Ω]

/-- **Factor inclusions are natural in the stage.** -/
theorem facTrans_stageInc {T T' : SplitStage A Ω B} (u : T ⟶ T') :
    facTrans u ≫ stageInc B T (pM A Ω B) =
      stageInc B T' (pM A Ω B) ≫ (etPull (specMor A B)).map (stageHom u.1) := by
  apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
  change Spec.map (ofHom (facMap u).toRingHom) ≫
      (idemMap (.of (T.N.P.Ring ⊗[A] B)) T.e (pM A Ω B) ≫ (pullbackSpecIso A T.N.P.Ring B).inv) =
    (idemMap (.of (T'.N.P.Ring ⊗[A] B)) T'.e (pM A Ω B) ≫ (pullbackSpecIso A T'.N.P.Ring B).inv) ≫
      ((etPull (specMor A B)).map (stageHom u.1)).left
  apply pullback.hom_ext
  · have hL : Spec.map (ofHom (facMap u).toRingHom) ≫
        (idemMap (.of (T.N.P.Ring ⊗[A] B)) T.e (pM A Ω B) ≫ (pullbackSpecIso A T.N.P.Ring B).inv) ≫
          pullback.fst (specMor A T.N.P.Ring) (specMor A B) =
        Spec.map (ofHom (((facMap u).toRingHom.comp (facMk T)).comp
          (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := T.N.P.Ring) (B := B)))) := by
      rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← Spec.map_comp]
      rfl
    have hR : ((idemMap (.of (T'.N.P.Ring ⊗[A] B)) T'.e (pM A Ω B) ≫
        (pullbackSpecIso A T'.N.P.Ring B).inv) ≫
          ((etPull (specMor A B)).map (stageHom u.1)).left) ≫
          pullback.fst (specMor A T.N.P.Ring) (specMor A B) =
        Spec.map (ofHom (((facMk T').comp
          (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := T'.N.P.Ring) (B := B))).comp
            u.1.u.toRingHom)) := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (etPull_map_fst _ (stageHom u.1))).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (stageHom u.1).left) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullbackSpecIso_inv_fst A T'.N.P.Ring B)))).trans ?_
      change (Spec.map (ofHom (facMk T')) ≫ Spec.map (ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := T'.N.P.Ring) (B := B)))) ≫
          Spec.map (ofHom u.1.u.toRingHom) = _
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    refine (Category.assoc _ _ _).trans (hL.trans (Eq.trans ?_ hR.symm))
    congr 2
  · have hL : Spec.map (ofHom (facMap u).toRingHom) ≫
        (idemMap (.of (T.N.P.Ring ⊗[A] B)) T.e (pM A Ω B) ≫ (pullbackSpecIso A T.N.P.Ring B).inv) ≫
          pullback.snd (specMor A T.N.P.Ring) (specMor A B) =
        Spec.map (ofHom (((facMap u).toRingHom.comp (facMk T)).comp
          (Algebra.TensorProduct.includeRight (R := A) (A := T.N.P.Ring) (B := B)).toRingHom)) := by
      rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← Spec.map_comp]
      rfl
    have hR : ((idemMap (.of (T'.N.P.Ring ⊗[A] B)) T'.e (pM A Ω B) ≫
        (pullbackSpecIso A T'.N.P.Ring B).inv) ≫
          ((etPull (specMor A B)).map (stageHom u.1)).left) ≫
          pullback.snd (specMor A T.N.P.Ring) (specMor A B) =
        Spec.map (ofHom ((facMk T').comp
          (Algebra.TensorProduct.includeRight (R := A) (A := T'.N.P.Ring) (B := B)).toRingHom)) := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (etPull_map_snd _ (stageHom u.1))).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (pullbackSpecIso_inv_snd A T'.N.P.Ring B)).trans ?_
      rw [← Spec.map_comp]
      rfl
    refine (Category.assoc _ _ _).trans (hL.trans (Eq.trans ?_ hR.symm))
    congr 2
    ext b
    change facMap u (facMk T (1 ⊗ₜ b)) = facMk T' (1 ⊗ₜ b)
    rw [facMap_mk, stT_tmul_one]

/-- **The canonical map** `Z_T ⟶ W_S ×_Y X`. -/
def canon {S T : SplitStage A Ω B} (t : S ⟶ T) :
    stageFacEt B T (pM A Ω B) ⟶ (etPull (specMor A B)).obj (stageEt S.N) :=
  stageInc B T (pM A Ω B) ≫ (etPull (specMor A B)).map (stageHom t.1)

lemma canon_comp {S T T' : SplitStage A Ω B} (t : S ⟶ T) (u : T ⟶ T') :
    facTrans u ≫ canon t = canon (t ≫ u) := by
  rw [canon, canon, ← Category.assoc, facTrans_stageInc, Category.assoc, ← Functor.map_comp,
    ← stageHom_comp, SplitStage.comp_val]

lemma canon_pt {S T : SplitStage A Ω B} (t : S ⟶ T) :
    ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).fiber.map (canon t) (factorPt T) =
      liftPt (fibPtOf B (ψB A Ω B)) (stagePtEt S.N) := by
  rw [canon, Functor.map_comp_apply, stageInc_factorPt, liftPt_map, stageHom_pt]

variable (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u})

/-- **Every germ at `x̄` is the germ of a section over a stage factor.** -/
theorem exists_germ_factor (S : SplitStage A Ω B)
    (p : ToType (((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).presheafFiber.obj
      F.obj)) :
    ∃ (T : SplitStage A Ω B) (_ : S ⟶ T) (σ : F.obj.obj (op (stageFacEt B T (pM A Ω B)))),
      ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).toPresheafFiber _ (factorPt T)
        F.obj σ = p := by
  obtain ⟨V, v, s, rfl⟩ := Point.toPresheafFiber_jointly_surjective _ p
  obtain ⟨T, t, g, hg⟩ := exists_stageFac_lift S V v
  refine ⟨T, t, F.obj.map g.op s, ?_⟩
  rw [Point.toPresheafFiber_w_apply, hg]

/-- **A section with zero germ at the lifted point is killed by a canonical map.** -/
theorem exists_canon_kill {S T : SplitStage A Ω B} (t : S ⟶ T)
    (x : F.obj.obj (op ((etPull (specMor A B)).obj (stageEt S.N))))
    (hx : ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).toPresheafFiber _
      (liftPt (fibPtOf B (ψB A Ω B)) (stagePtEt S.N)) F.obj x = 0) :
    ∃ (T' : SplitStage A Ω B) (u : T ⟶ T'), F.obj.map (canon (t ≫ u)).op x = 0 := by
  have hx' : ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).toPresheafFiber _
      (liftPt (fibPtOf B (ψB A Ω B)) (stagePtEt S.N)) F.obj x =
      ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).toPresheafFiber _
      (liftPt (fibPtOf B (ψB A Ω B)) (stagePtEt S.N)) F.obj 0 := by
    rw [hx, map_zero]
  obtain ⟨Y', f', y', hfy, hF⟩ := (Point.toPresheafFiber_eq_iff' _ _ _ _ _).1 hx'
  obtain ⟨T₁, t₁, g, hg⟩ := exists_stageFac_lift T Y' y'
  have e₁ : ((Spec (.of B)).pointSmallEtale (fibPtOf B (ψB A Ω B)).1).fiber.map (g ≫ f')
      (factorPt T₁) = liftPt (fibPtOf B (ψB A Ω B)) (stagePtEt S.N) := by
    rw [Functor.map_comp_apply, hg, hfy]
  obtain ⟨T₂, t₂, ht₂⟩ := exists_facTrans_eq T₁ S.N (g ≫ f') (canon (t ≫ t₁)) e₁ (canon_pt _)
  refine ⟨T₂, t₁ ≫ t₂, ?_⟩
  have hc : canon (t ≫ t₁ ≫ t₂) = facTrans t₂ ≫ g ≫ f' := by
    rw [← Category.assoc, ← canon_comp, ht₂]
  rw [hc, op_comp, op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hF, map_zero, map_zero, map_zero]

end StrictHenselization

end StableAdams.EtaleHomotopyType

module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.NerveBarNaturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FiberwiseInvarianceSmall
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibrewise invariance of two-sided Grothendieck constructions, arbitrary universes

Universe generalization of `FreeFactorHammockSplitting.GrOne.weak_qMap_id`, which is stated for a small base
`W : Type w` (`SmallCategory`) with coefficients in `Cat.{w, w}`. Here the base is
`W : Type u` with `Category.{v} W` and the coefficients take values in `Cat.{v₁, u₁}`, all four
universes independent.

* `qMapU v φ ψ : 𝒬(F, W, G) ⥤ 𝒬(F', W', G')`: the change-of-base functor of `TwoSidedNerveBarComparison.TwoSidedBar.qMap`
  (same formula, copied with attribution) for arbitrary universes;
* `upF`: the strict isomorphism of categories `𝒬(F, W, G) ≅ 𝒬(F₀, W₀, G₀)`, where
  `W₀ = AsSmall W`, `F₀ = F ∘ down ⋙ AsSmall`, `G₀ = G ∘ down ⋙ AsSmall` (all in the single
  universe `max u v u₁ v₁`); it intertwines `qMapU (𝟭 W) φ ψ` with the small-universe
  `qMap (𝟭 W₀) φ₀ ψ₀` (`upF_qMap`);
* `weak_qMapU_id`: **if the fibre functors of `φ, ψ` are weak on nerves, so is
  `qMapU (𝟭 W) φ ψ`.** Proof: conjugate by the nerve isomorphism of `upF` to the small case
  `FreeFactorHammockSplitting.GrOne.weak_qMap_id`; the fibre hypotheses transfer along `N(AsSmall C) ≅ ULift (N C)`
  and `MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift`.

This is a statement about the same Grothendieck construction and the same change-of-coefficient
functor; `AsSmall` only appears inside the proof.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

universe v u v' u' v₁ u₁

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.GrOneU

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided

/-! ### The change-of-base functor at arbitrary universes -/

section QMap

variable {W : Type u} [Category.{v} W] {W' : Type u'} [Category.{v'} W']
  {F : Wᵒᵖ ⥤ Cat.{v₁, u₁}} {G : W ⥤ Cat.{v₁, u₁}} {F' : W'ᵒᵖ ⥤ Cat.{v₁, u₁}}
  {G' : W' ⥤ Cat.{v₁, u₁}}
  (v : W ⥤ W') (φ : F ⟶ v.op ⋙ F') (ψ : G ⟶ v ⋙ G')

lemma phi_natU {w w' : W} (u : w ⟶ w') :
    (F.map u.op).toFunctor ⋙ (φ.app (op w)).toFunctor =
      (φ.app (op w')).toFunctor ⋙ (F'.map (v.map u).op).toFunctor := by
  rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor (φ.naturality u.op)

lemma psi_natU {w w' : W} (u : w ⟶ w') :
    (G.map u).toFunctor ⋙ (ψ.app w').toFunctor =
      (ψ.app w).toFunctor ⋙ (G'.map (v.map u)).toFunctor := by
  rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor (ψ.naturality u)

omit [Category.{v'} W'] in
lemma hom_hextU {X X' Y Y' : Obj F G} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (hu : Hom.u f ≍ Hom.u g) (ha : Hom.a f ≍ Hom.a g) (hb : Hom.b f ≍ Hom.b g) : f ≍ g := by
  subst hX hY
  rcases f with ⟨u, a, b⟩
  rcases g with ⟨u', a', b'⟩
  cases hu
  cases ha
  cases hb
  rfl

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar in
/-- **The change-of-base functor** `𝒬(F, W, G) ⥤ 𝒬(F', W', G')` (the formula of
`TwoSidedNerveBarComparison.TwoSidedBar.qMap`, arbitrary universes). -/
def qMapU : Obj F G ⥤ Obj F' G' where
  obj X := ⟨v.obj X.w, (φ.app (op X.w)).toFunctor.obj X.A, (ψ.app X.w).toFunctor.obj X.B⟩
  map {X Y} f := ⟨v.map f.u, (φ.app (op X.w)).toFunctor.map f.a ≫
      eqToHom (Functor.congr_obj (phi_natU v φ f.u) Y.A),
    eqToHom (Functor.congr_obj (psi_natU v ψ f.u) X.B).symm ≫ (ψ.app Y.w).toFunctor.map f.b⟩
  map_id X := by
    refine hom_ext' _ _ (v.map_id _) ?_ ?_
    · exact eq_H5 (φ.app (op X.w)).toFunctor (F_id_obj X.w X.A).symm _ _
        (F_id_obj (F := F') _ _).symm
    · exact eqToHom_eqToHom_map (ψ.app X.w).toFunctor _ _ (G_id_obj X.w X.B)
  map_comp {X Y Z} f g := by
    refine eq_of_heq (hom_hextU rfl rfl _ _ (heq_of_eq (v.map_comp _ _)) ?_ ?_)
    · rw [comp_a, comp_a]
      exact (LQ1 (φ.app (op X.w)).toFunctor _ _ _ _).trans
        ((LQ3 _ _ _ _ _ (Functor.congr_hom (phi_natU v φ f.u) g.a)).trans
        (LQ2 (F'.map (v.map f.u).op).toFunctor _ _ _ _ _).symm)
    · rw [comp_b, comp_b]
      exact (LQ4 (ψ.app Z.w).toFunctor _ _ _ _).trans
        ((LQ6 _ _ _ _ _ (Functor.congr_hom (psi_natU v ψ g.u) f.b)).trans
        (LQ5 (G'.map (v.map g.u)).toFunctor _ _ _ _ _).symm)

end QMap

/-! ### Lifting nerve isomorphisms and strict inverses -/

/-- A functor with a strict inverse has an invertible nerve map (any universes). -/
lemma isIso_nerveMap_of_invU {A B : Type u} [Category.{v} A] [Category.{v} B] (T : B ⥤ A)
    (S : A ⥤ B) (h1 : S ⋙ T = 𝟭 A) (h2 : T ⋙ S = 𝟭 B) : IsIso (nerveMap T) := by
  refine ⟨nerveMap S, ?_, ?_⟩
  · change nerveMap (T ⋙ S) = _
    rw [h2]; rfl
  · change nerveMap (S ⋙ T) = _
    rw [h1]; rfl

/-- `N(AsSmall C) ≅ ULift (N C)`, chains unchanged (as `MixedVarianceBarComparison.ResBar.nerveAsSmallIso`). -/
def nerveAsSmallIso (C : Type u₁) [Category.{v₁} C] :
    nerve (AsSmall.{max u v u₁ v₁} C) ≅ SSet.uliftFunctor.{max u v u₁ v₁, max u₁ v₁}.obj (nerve C) :=
  NatIso.ofComponents (fun n =>
    { hom := TypeCat.ofHom fun c => ULift.up (c ⋙ AsSmall.down)
      inv := TypeCat.ofHom fun c => c.down ⋙ AsSmall.up
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

/-- `N(AsSmall f)` is weak if `N f` is. -/
theorem weak_nerveMap_asSmall {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D] (f : C ⥤ D)
    (hf : SSetW.IsWeakEquivalence (nerveMap f)) :
    SSetW.IsWeakEquivalence
      (nerveMap (AsSmall.down ⋙ f ⋙ AsSmall.up :
        AsSmall.{max u v u₁ v₁} C ⥤ AsSmall.{max u v u₁ v₁} D)) :=
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj.weak_of_conj (nerveAsSmallIso.{v, u} C) (nerveAsSmallIso.{v, u} D)
    (g := SSet.uliftFunctor.{max u v u₁ v₁, max u₁ v₁}.map (nerveMap f)) rfl
    (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ hf)

/-! ### Transport to the small case -/

section Transport

variable {W : Type u} [Category.{v} W]

/-- The base in the single universe `max u v u₁ v₁`. -/
abbrev W0 (W : Type u) [Category.{v} W] : Type (max u v u₁ v₁) := AsSmall.{max u v u₁ v₁} W

/-- Contravariant coefficients over the small base. -/
abbrev F0 (F : Wᵒᵖ ⥤ Cat.{v₁, u₁}) :
    (W0.{v, u, v₁, u₁} W)ᵒᵖ ⥤ Cat.{max u v u₁ v₁, max u v u₁ v₁} :=
  AsSmall.down.op ⋙ F ⋙ Cat.asSmallFunctor.{max u v u₁ v₁}

/-- Covariant coefficients over the small base. -/
abbrev G0 (G : W ⥤ Cat.{v₁, u₁}) : W0.{v, u, v₁, u₁} W ⥤ Cat.{max u v u₁ v₁, max u v u₁ v₁} :=
  AsSmall.down ⋙ G ⋙ Cat.asSmallFunctor.{max u v u₁ v₁}

variable {F F' : Wᵒᵖ ⥤ Cat.{v₁, u₁}} {G G' : W ⥤ Cat.{v₁, u₁}}

/-- The coefficient map `φ` over the small base. -/
def phi0 (φ : F ⟶ (𝟭 W).op ⋙ F') : F0 F ⟶ (𝟭 (W0.{v, u, v₁, u₁} W)).op ⋙ F0 F' where
  app w := Cat.asSmallFunctor.{max u v u₁ v₁}.map (φ.app (op (ULift.down (unop w))))
  naturality a b f := by
    refine (Cat.asSmallFunctor.{max u v u₁ v₁}.map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ (Cat.asSmallFunctor.{max u v u₁ v₁}.map_comp _ _)
    exact congrArg _ (φ.naturality (AsSmall.down.op.map f))

/-- The coefficient map `ψ` over the small base. -/
def psi0 (ψ : G ⟶ 𝟭 W ⋙ G') : G0 G ⟶ 𝟭 (W0.{v, u, v₁, u₁} W) ⋙ G0 G' where
  app w := Cat.asSmallFunctor.{max u v u₁ v₁}.map (ψ.app (ULift.down w))
  naturality a b f := by
    refine (Cat.asSmallFunctor.{max u v u₁ v₁}.map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ (Cat.asSmallFunctor.{max u v u₁ v₁}.map_comp _ _)
    exact congrArg _ (ψ.naturality (AsSmall.down.map f))

/-- `eqToHom` in `AsSmall C`, read in `C`. -/
lemma asSmall_eqToHom_down (C : Cat.{v₁, u₁})
    {X Y : Cat.asSmallFunctor.{max u v u₁ v₁}.obj C} (h : X = Y) :
    (AsSmall.down : AsSmall.{max u v u₁ v₁} C ⥤ C).map (eqToHom h) =
      eqToHom (congrArg ULift.down h) := by
  subst h; rfl

/-- Morphisms of `AsSmall C` agree when they agree in `C`. -/
lemma asSmall_hom_ext (C : Cat.{v₁, u₁}) {X Y : Cat.asSmallFunctor.{max u v u₁ v₁}.obj C}
    (f g : X ⟶ Y)
    (h : (AsSmall.down : AsSmall.{max u v u₁ v₁} C ⥤ C).map f =
      (AsSmall.down : AsSmall.{max u v u₁ v₁} C ⥤ C).map g) : f = g := ULift.ext h

variable (F G) in
/-- **The strict isomorphism `𝒬(F, W, G) ≅ 𝒬(F₀, W₀, G₀)`**, forward direction. -/
def upF : Obj F G ⥤ Obj (F0.{v, u, v₁, u₁} F) (G0.{v, u, v₁, u₁} G) where
  obj X := ⟨AsSmall.up.obj X.w, AsSmall.up.obj X.A, AsSmall.up.obj X.B⟩
  map {X Y} f := (⟨ULift.up f.u, ULift.up f.a, ULift.up f.b⟩ : Hom _ _)
  map_id X := by
    refine Hom.ext rfl (heq_of_eq (asSmall_hom_ext.{v, u} (F.obj (op X.w)) _ _ ?_))
      (heq_of_eq (asSmall_hom_ext.{v, u} (G.obj X.w) _ _ ?_))
    · exact (asSmall_eqToHom_down.{v, u} _ (congrArg AsSmall.up.obj (F_id_obj X.w X.A).symm)).symm
    · exact (asSmall_eqToHom_down.{v, u} _ (congrArg AsSmall.up.obj (G_id_obj X.w X.B))).symm
  map_comp {X Y Z} f g := by
    refine Hom.ext rfl (heq_of_eq (asSmall_hom_ext.{v, u} (F.obj (op X.w)) _ _ ?_))
      (heq_of_eq (asSmall_hom_ext.{v, u} (G.obj Z.w) _ _ ?_))
    · refine congrArg (Hom.a f ≫ (F.map (Hom.u f).op).toFunctor.map (Hom.a g) ≫ ·) ?_
      exact (asSmall_eqToHom_down.{v, u} (F.obj (op X.w)) _).symm
    · refine congrArg (· ≫ (G.map (Hom.u g)).toFunctor.map (Hom.b f) ≫ Hom.b g) ?_
      exact (asSmall_eqToHom_down.{v, u} (G.obj Z.w) _).symm

variable (F G) in
/-- The inverse of `upF`. -/
def downF : Obj (F0.{v, u, v₁, u₁} F) (G0.{v, u, v₁, u₁} G) ⥤ Obj F G where
  obj X := ⟨ULift.down X.w, ULift.down X.A, ULift.down X.B⟩
  map {X Y} f :=
    (⟨AsSmall.down.map (Hom.u f),
      (AsSmall.down : AsSmall.{max u v u₁ v₁} (F.obj (op (ULift.down X.w))) ⥤ _).map (Hom.a f),
      (AsSmall.down : AsSmall.{max u v u₁ v₁} (G.obj (ULift.down Y.w)) ⥤ _).map (Hom.b f)⟩ :
      Hom _ _)
  map_id X := by
    refine Hom.ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · exact asSmall_eqToHom_down.{v, u} (F.obj (op (ULift.down X.w))) _
    · exact asSmall_eqToHom_down.{v, u} (G.obj (ULift.down X.w)) _
  map_comp {X Y Z} f g := by
    refine Hom.ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
    · refine congrArg (_ ≫ _ ≫ ·) ?_
      exact asSmall_eqToHom_down.{v, u} (F.obj (op (ULift.down X.w))) _
    · refine congrArg (· ≫ _ ≫ _) ?_
      exact asSmall_eqToHom_down.{v, u} (G.obj (ULift.down Z.w)) _

lemma upF_downF : upF F G ⋙ downF F G = 𝟭 _ := rfl

lemma downF_upF : downF F G ⋙ upF F G = 𝟭 _ := rfl

/-- **The nerve isomorphism** `N 𝒬(F, W, G) ≅ N 𝒬(F₀, W₀, G₀)`. -/
def nerveUpIso (F : Wᵒᵖ ⥤ Cat.{v₁, u₁}) (G : W ⥤ Cat.{v₁, u₁}) :
    nerve (Obj F G) ≅ nerve (Obj (F0.{v, u, v₁, u₁} F) (G0.{v, u, v₁, u₁} G)) :=
  NatIso.ofComponents (fun _ =>
    { hom := TypeCat.ofHom fun c => c ⋙ upF F G
      inv := TypeCat.ofHom fun c => c ⋙ downF F G
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

/-- **`upF` intertwines the change-of-coefficient functors.** -/
theorem upF_qMap (φ : F ⟶ (𝟭 W).op ⋙ F') (ψ : G ⟶ 𝟭 W ⋙ G') :
    upF F G ⋙ StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar.qMap (𝟭 _) (phi0 φ) (psi0 ψ) =
      qMapU (𝟭 W) φ ψ ⋙ upF F' G' := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y f => heq_of_eq ?_
  refine Hom.ext rfl (heq_of_eq (asSmall_hom_ext.{v, u} (F'.obj (op X.w)) _ _ ?_))
    (heq_of_eq (asSmall_hom_ext.{v, u} (G'.obj Y.w) _ _ ?_))
  · refine congrArg ((φ.app (op X.w)).toFunctor.map (Hom.a f) ≫ ·) ?_
    exact asSmall_eqToHom_down.{v, u} (F'.obj (op X.w)) _
  · refine congrArg (· ≫ (ψ.app Y.w).toFunctor.map (Hom.b f)) ?_
    exact asSmall_eqToHom_down.{v, u} (G'.obj Y.w) _

/-- **Fibrewise invariance over a fixed base, arbitrary universes.** For `W : Type u` with
`Category.{v} W`, coefficients in `Cat.{v₁, u₁}` and strict coefficient maps `φ, ψ` over the
identity of `W` whose fibre functors are weak on nerves, `qMapU (𝟭 W) φ ψ` is weak on nerves. -/
theorem weak_qMapU_id (φ : F ⟶ (𝟭 W).op ⋙ F') (ψ : G ⟶ 𝟭 W ⋙ G')
    (hφ : ∀ w : W, SSetW.IsWeakEquivalence (nerveMap (φ.app (op w)).toFunctor))
    (hψ : ∀ w : W, SSetW.IsWeakEquivalence (nerveMap (ψ.app w).toFunctor)) :
    SSetW.IsWeakEquivalence (nerveMap (qMapU (𝟭 W) φ ψ)) := by
  refine StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj.weak_of_conj (nerveUpIso.{v, u} F G) (nerveUpIso.{v, u} F' G')
    (g := nerveMap (StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar.qMap (𝟭 _) (phi0 φ) (psi0 ψ))) ?_ ?_
  · ext n c
    exact congrArg (c ⋙ ·) (upF_qMap φ ψ).symm
  · exact StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.GrOne.weak_qMap_id (phi0 φ) (psi0 ψ)
      (fun w => weak_nerveMap_asSmall.{v, u} _ (hφ (ULift.down w)))
      (fun w => weak_nerveMap_asSmall.{v, u} _ (hψ (ULift.down w)))

end Transport

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.GrOneU

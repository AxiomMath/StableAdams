module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Anodyne
import Mathlib.Tactic.ContinuousFunctionalCalculus
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology

@[expose] public section

/-!
# Anodyne extensions induce quasi-isomorphisms on normalized chains

The filtered-union argument, carried out on *normalized* chains:

* `exists_stage_chainN`: every normalized chain of the union `X_∞` of an `ℕ`-sequence lies in a
  finite stage (normalized basis: nondegenerate simplices, each from a stage);
* `monoQuasiIsoN`: monomorphisms inducing quasi-isomorphisms on normalized chains, closed under
  identities, composition, finite composites of transitions and the union
  (`monoQuasiIsoN_ι_app_zero`, via relative acyclicity of the injective normalized maps);
* each transition (a horn attachment) is in this class (`pushouts_coproducts_J_le_monoQuasiIsoN`,
  from `quasiIso_normalizedChainComplexMap_attachInl`);
* `quasiIso_normalizedChainComplexMap_of_anodyneExtensions_direct`: with the retract step, every
  anodyne extension induces a quasi-isomorphism on normalized chains.
-/

open CategoryTheory Limits Opposite MorphismProperty
open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

open SSet

variable (R : Type u) [CommRing R]

/-- Monomorphisms inducing quasi-isomorphisms on normalized `R`-chains. -/
def monoQuasiIsoN : MorphismProperty SSet.{u} := fun _ _ g =>
  Mono g ∧ QuasiIso (normalizedChainComplexMap g (ModuleCat.of R R))

theorem normalizedChainComplexMap_id' (Z : SSet.{u}) :
    normalizedChainComplexMap (𝟙 Z) (ModuleCat.of R R) = 𝟙 _ :=
  (normalizedChainComplexFunctorObj (ModuleCat.of R R)).map_id Z

theorem monoQuasiIsoN_id (Z : SSet.{u}) : monoQuasiIsoN R (𝟙 Z) := by
  refine ⟨inferInstance, ?_⟩
  rw [normalizedChainComplexMap_id']
  infer_instance

theorem monoQuasiIsoN_comp {Z₁ Z₂ Z₃ : SSet.{u}} {g₁ : Z₁ ⟶ Z₂} {g₂ : Z₂ ⟶ Z₃}
    (h₁ : monoQuasiIsoN R g₁) (h₂ : monoQuasiIsoN R g₂) : monoQuasiIsoN R (g₁ ≫ g₂) := by
  obtain ⟨_, _⟩ := h₁
  obtain ⟨_, _⟩ := h₂
  refine ⟨mono_comp _ _, ?_⟩
  rw [normalizedChainComplexMap_comp']
  infer_instance

variable {R}

theorem relAcyclic_of_monoQuasiIsoN {Z W : SSet.{u}} {g : Z ⟶ W} (h : monoQuasiIsoN R g) :
    RelAcyclic (normalizedChainComplexMap g (ModuleCat.of R R)) := by
  obtain ⟨_, _⟩ := h
  exact (quasiIso_iff_relAcyclic _ (normalizedChainComplexMap_f_injective_of_mono R g)).1
    inferInstance

variable (F : ℕ ⥤ SSet.{u})

theorem monoQuasiIsoN_map_of_succ
    (hF : ∀ j, monoQuasiIsoN R (F.map (homOfLE (Nat.le_succ j)))) {j j' : ℕ} (h : j ≤ j') :
    monoQuasiIsoN R (F.map (homOfLE h)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    have : homOfLE h = 𝟙 j := Subsingleton.elim _ _
    rw [this, F.map_id]
    exact monoQuasiIsoN_id R _
  | succ d ih =>
    have : homOfLE h = homOfLE (Nat.le_add_right j d) ≫ homOfLE (Nat.le_succ (j + d)) :=
      Subsingleton.elim _ _
    rw [this, F.map_comp]
    exact monoQuasiIsoN_comp R (ih _) (hF _)

variable {F} {c : Cocone F} (hc : IsColimit c)

include hc in
/-- **Normalized chains of the union lie in a finite stage.** -/
theorem exists_stage_chainN (k : ℕ)
    (z : (c.pt.normalizedChainComplex (ModuleCat.of R R)).X k) :
    ∃ (j : ℕ) (z' : ((F.obj j).normalizedChainComplex (ModuleCat.of R R)).X k),
      ((normalizedChainComplexMap (c.ι.app j) (ModuleCat.of R R)).f k).hom z' = z := by
  let rng : ℕ → Submodule R ((c.pt.normalizedChainComplex (ModuleCat.of R R)).X k) := fun j =>
    LinearMap.range ((normalizedChainComplexMap (c.ι.app j) (ModuleCat.of R R)).f k).hom
  have hmono : Monotone rng := by
    intro j j' h
    have hw : c.ι.app j = F.map (homOfLE h) ≫ c.ι.app j' := (c.w (homOfLE h)).symm
    change LinearMap.range ((normalizedChainComplexMap (c.ι.app j) (ModuleCat.of R R)).f k).hom ≤ _
    rw [hw, normalizedChainComplexMap_comp', HomologicalComplex.comp_f, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  have htop : (⊤ : Submodule R _) ≤ ⨆ j, rng j := by
    rw [← span_chain_nonDegenerate R c.pt k, Submodule.span_le]
    rintro _ ⟨y, -, rfl⟩
    have hc' := isColimitOfPreserves ((evaluation _ _).obj (op ⦋k⦌)) hc
    obtain ⟨j, y', hy'⟩ := Types.jointly_surjective_of_isColimit hc' y
    refine Submodule.mem_iSup_of_mem j ⟨chain R y', ?_⟩
    rw [chain_map]
    exact congrArg (chain R) hy'
  have hz := htop (Submodule.mem_top (x := z))
  rw [Submodule.mem_iSup_of_directed rng hmono.directed_le] at hz
  obtain ⟨j, z', hz'⟩ := hz
  exact ⟨j, z', hz'⟩

include hc in
/-- **The union**: for an `ℕ`-sequence of monomorphisms inducing quasi-isomorphisms on normalized
chains, the map from the initial stage to the union does too (cycles of the union live in a finite
stage, and boundaries there are already boundaries in a finite stage). -/
theorem monoQuasiIsoN_ι_app_zero (hF : ∀ j, monoQuasiIsoN R (F.map (homOfLE (Nat.le_succ j)))) :
    monoQuasiIsoN R (c.ι.app 0) := by
  have hF' : ∀ {j j' : ℕ} (h : j ≤ j'), monoQuasiIsoN R (F.map (homOfLE h)) := fun h =>
    monoQuasiIsoN_map_of_succ F hF h
  have hmono : ∀ j, Mono (c.ι.app j) := mono_ι_app_of_isColimit hc (fun h => (hF' h).1)
  refine ⟨hmono 0, ?_⟩
  refine (quasiIso_iff_relAcyclic _ (normalizedChainComplexMap_f_injective_of_mono R _)).2 ?_
  rintro k z ⟨y, hy⟩
  obtain ⟨j, z', rfl⟩ := exists_stage_chainN hc k z
  set ι := normalizedChainComplexMap (c.ι.app j) (ModuleCat.of R R)
  set φ := normalizedChainComplexMap (F.map (homOfLE (Nat.zero_le j))) (ModuleCat.of R R)
  have hw : normalizedChainComplexMap (c.ι.app 0) (ModuleCat.of R R) = φ ≫ ι := by
    rw [← normalizedChainComplexMap_comp']
    exact congrArg (fun g => normalizedChainComplexMap g (ModuleCat.of R R))
      (c.w (homOfLE (Nat.zero_le j))).symm
  have hwf : ∀ i (x : ((F.obj 0).normalizedChainComplex (ModuleCat.of R R)).X i),
      ((normalizedChainComplexMap (c.ι.app 0) (ModuleCat.of R R)).f i).hom x =
        (ι.f i).hom ((φ.f i).hom x) := fun i x => by
    rw [hw, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  have := hmono j
  have hinj := normalizedChainComplexMap_f_injective_of_mono R (c.ι.app j) (k - 1)
  have hd : (((F.obj j).normalizedChainComplex (ModuleCat.of R R)).d k (k - 1)).hom z' =
      (φ.f (k - 1)).hom y := by
    apply hinj
    change (ι.f (k - 1)).hom _ = _
    rw [hom_comm_apply]
    exact hy.trans (hwf _ y)
  obtain ⟨w', y', hw'⟩ := relAcyclic_of_monoQuasiIsoN (hF' (Nat.zero_le j)) k z' ⟨y, hd⟩
  refine ⟨(ι.f (k + 1)).hom w', y', ?_⟩
  rw [hw', map_add, hom_comm_apply, hwf]
  rfl

variable (R)

/-- **Each transition**: a pushout of a coproduct of horn inclusions is a monomorphism inducing a
quasi-isomorphism on normalized chains (the relative horn calculation). -/
theorem pushouts_coproducts_J_le_monoQuasiIsoN :
    (coproducts.{u} modelCategoryQuillen.J.{u}).pushouts ≤ monoQuasiIsoN R := by
  intro X Y q ⟨A', B', p, t, b, hp, sq⟩
  obtain ⟨A, hA⟩ := (coproducts_iff _ p).1 hp
  obtain ⟨n, i, hn, ⟨e⟩⟩ := exists_arrowIso_hornCoprodInc p hA
  have sq' : IsPushout (e.inv.left ≫ t) (hornCoprodInc n i) q (e.inv.right ≫ b) :=
    sq.of_iso (Arrow.leftFunc.mapIso e) (Iso.refl _) (Arrow.rightFunc.mapIso e) (Iso.refl _)
      (by change t ≫ 𝟙 _ = e.hom.left ≫ e.inv.left ≫ t; simp)
      (by change p ≫ e.hom.right = e.hom.left ≫ hornCoprodInc n i; exact (Arrow.w e.hom).symm)
      (by simp) (by change b ≫ 𝟙 _ = e.hom.right ≫ e.inv.right ≫ b; simp)
  have hq : q = attachInl n i (e.inv.left ≫ t) ≫ sq'.isoPushout.inv :=
    sq'.inl_isoPushout_inv.symm
  rw [hq]
  refine ⟨mono_comp _ _, ?_⟩
  rw [normalizedChainComplexMap_comp']
  have := quasiIso_normalizedChainComplexMap_attachInl n i (e.inv.left ≫ t) R hn
  have : IsIso (normalizedChainComplexMap sq'.isoPushout.inv (ModuleCat.of R R)) :=
    (normalizedChainComplexFunctorObj (ModuleCat.of R R)).map_isIso _
  infer_instance

theorem transfiniteCompositionsOfShape_le_monoQuasiIsoN :
    ((coproducts.{u} modelCategoryQuillen.J.{u}).pushouts).transfiniteCompositionsOfShape ℕ ≤
      monoQuasiIsoN R := by
  rintro X Y f ⟨h⟩
  have hF : ∀ j, monoQuasiIsoN R (h.F.map (homOfLE (Nat.le_succ j))) := fun j =>
    pushouts_coproducts_J_le_monoQuasiIsoN R _ (h.map_mem j (not_isMax j))
  have h0 := monoQuasiIsoN_ι_app_zero h.isColimit hF
  rw [← h.fac]
  have : IsIso (normalizedChainComplexMap h.isoBot.inv (ModuleCat.of R R)) :=
    (normalizedChainComplexFunctorObj (ModuleCat.of R R)).map_isIso _
  exact monoQuasiIsoN_comp R ⟨inferInstance, inferInstance⟩ h0

/-- **Anodyne extensions induce quasi-isomorphisms on normalized chains**, directly by the
normalized filtered-union argument and the retract step. -/
theorem quasiIso_normalizedChainComplexMap_of_anodyneExtensions_direct {X Y : SSet.{u}}
    (i : X ⟶ Y) (hi : anodyneExtensions i) :
    QuasiIso (normalizedChainComplexMap i (ModuleCat.of R R)) := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hi
  obtain ⟨Z, W, g, r, hg⟩ := hi
  have : QuasiIso ((normalizedChainComplexFunctorObj (ModuleCat.of R R)).map g) :=
    (transfiniteCompositionsOfShape_le_monoQuasiIsoN R _ hg).2
  exact quasiIso_of_retractArrow (r.map (normalizedChainComplexFunctorObj (ModuleCat.of R R)))

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration

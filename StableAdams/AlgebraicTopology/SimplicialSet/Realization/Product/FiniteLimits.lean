module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Equalizers
public import Mathlib.Topology.Category.CompactlyGenerated
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite limits of simplicial sets and compactly generated realization

* `kFunctor : TopCat ⥤ CompactlyGenerated` (kification) is right adjoint to the inclusion, so the
  category of compactly generated spaces is coreflective in `TopCat` and has all limits,
  computed as `k(lim)`.
* `realCG : SSet ⥤ CompactlyGenerated` is geometric realization, valued in compactly generated
  spaces; it **preserves finite limits** (`realCG_preservesFiniteLimits`).

All realizations are Hausdorff (`StableAdams/AlgebraicTopology/SimplicialSet/Realization/Hausdorff.lean`), so
the objects involved are CGWH; the limits on the right are the compactly generated limits.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace CGLimits

open ProdSimplex Equalizers RealizationPiZero

/-! ### Kification as a coreflection -/

instance uCompactlyGeneratedSpace_kSpace (Y : Type u) [TopologicalSpace Y] :
    UCompactlyGeneratedSpace.{u} (KSpace Y) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ f hf => ?_
  refine continuous_from_compactlyGenerated (X := Y) f fun S g => ?_
  exact hf S ⟨g, continuous_toKSpace_compHaus S g⟩

/-- Kification `TopCat ⥤ CompactlyGenerated`. -/
noncomputable def kFunctor : TopCat.{u} ⥤ CompactlyGenerated.{u, u} where
  obj X := CompactlyGenerated.of (KSpace X)
  map {X Y} f := CompactlyGenerated.ofHom
    ⟨fun x : KSpace X => (f x : Y), continuous_toKSpace (Y := Y) _
      ((f.hom.continuous).comp (continuous_ofKSpace X))⟩

/-- The inclusion is left adjoint to kification. -/
noncomputable def adj : CompactlyGenerated.compactlyGeneratedToTop.{u, u} ⊣ kFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ X =>
        { toFun := fun f => CompactlyGenerated.ofHom
            ⟨fun z => (f z : X), continuous_toKSpace (Y := X) _ f.hom.continuous⟩
          invFun := fun g => TopCat.ofHom
            ⟨fun z => (g z : X), (continuous_ofKSpace X).comp (ConcreteCategory.hom g).continuous⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

noncomputable instance coreflective : Coreflective CompactlyGenerated.compactlyGeneratedToTop.{u, u} where
  R := kFunctor
  adj := adj

instance hasLimits : HasLimitsOfSize.{u, u} CompactlyGenerated.{u, u} :=
  ⟨fun _ _ => hasLimitsOfShape_of_coreflective CompactlyGenerated.compactlyGeneratedToTop⟩

instance : IsIso adj.{u}.unit := inferInstance

instance : PreservesLimitsOfSize.{u, u} kFunctor.{u} := adj.rightAdjoint_preservesLimits

/-- Limits of compactly generated spaces are kifications of topological limits. -/
noncomputable def limitIsoK {J : Type u} [SmallCategory J] (F : J ⥤ CompactlyGenerated.{u, u}) :
    limit F ≅ kFunctor.obj (limit (F ⋙ CompactlyGenerated.compactlyGeneratedToTop)) :=
  (HasLimit.isoOfNatIso (F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F (asIso adj.unit))) ≪≫
    (preservesLimitIso kFunctor (F ⋙ CompactlyGenerated.compactlyGeneratedToTop)).symm

/-! ### Realization valued in compactly generated spaces -/

/-- Geometric realization as a functor to compactly generated spaces. -/
noncomputable def realCG : SSet.{u} ⥤ CompactlyGenerated.{u, u} where
  obj K := CompactlyGenerated.of |K|
  map f := CompactlyGenerated.ofHom (SSet.toTop.map f).hom
  map_id K := by
    ext x
    exact congrArg (fun φ => (ConcreteCategory.hom φ) x) (SSet.toTop.map_id K)
  map_comp f g := by
    ext x
    exact congrArg (fun φ => (ConcreteCategory.hom φ) x) (SSet.toTop.map_comp f g)

lemma realCG_map_apply {K L : SSet.{u}} (f : K ⟶ L) (x : |K|) :
    (ConcreteCategory.hom (realCG.map f)) x = SSet.toTop.map f x := rfl

/-- `Δ[0]` is terminal. -/
def isTerminalStdZero : IsTerminal (Δ[0] : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun A => PtSSet.toStdZero A) fun A f => by ext

instance : Subsingleton |(Δ[0] : SSet.{u})| :=
  (RealizationPiZero.stdSimplexHomeo 0).symm.injective.subsingleton

/-- The realization of `Δ[0]` is terminal among compactly generated spaces. -/
noncomputable def isTerminalRealStdZero : IsTerminal (realCG.obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun T => CompactlyGenerated.ofHom
      ⟨fun _ => RealizationPiZero.stdSimplexHomeo 0 default, continuous_const⟩)
    fun T f => by
      ext x
      exact Subsingleton.elim (α := |(Δ[0] : SSet.{u})|) _ _

instance realCG_preservesTerminal : PreservesLimit (Functor.empty.{0} SSet.{u}) realCG :=
  preservesLimit_of_preserves_limit_cone isTerminalStdZero
    ((isLimitMapConeEmptyConeEquiv realCG _).symm isTerminalRealStdZero)

/-! ### Pullbacks -/

section Pullback

variable {K M C : SSet.{u}} (p : K ⟶ C) (q : M ⟶ C)

lemma pbSub_w : ((pbSub p q).ι ≫ fst K M) ≫ p = ((pbSub p q).ι ≫ snd K M) ≫ q := by
  rw [Category.assoc, Category.assoc]
  exact eqSub_ι_comp _ _

/-- The subcomplex `pbSub p q` is a pullback of `p` and `q`. -/
theorem isPullback_pbSub :
    IsPullback ((pbSub p q).ι ≫ fst K M) ((pbSub p q).ι ≫ snd K M) p q := by
  refine ⟨⟨pbSub_w p q⟩, ⟨evaluationJointlyReflectsLimits _ fun n => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ (pbSub_w p q)).2 ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩ |>.isLimit
  · exact congrArg (fun φ => φ.app n) (pbSub_w p q)
  · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext h1 h2)
  · intro a b h
    exact ⟨⟨(a, b), h⟩, rfl, rfl⟩

lemma realCG_pbSub_w : realCG.map ((pbSub p q).ι ≫ fst K M) ≫ realCG.map p =
    realCG.map ((pbSub p q).ι ≫ snd K M) ≫ realCG.map q := by
  rw [← realCG.map_comp, ← realCG.map_comp, pbSub_w]

/-- The realized pullback is a pullback of compactly generated spaces. -/
theorem isPullback_realCG_pbSub :
    IsPullback (realCG.map ((pbSub p q).ι ≫ fst K M)) (realCG.map ((pbSub p q).ι ≫ snd K M))
      (realCG.map p) (realCG.map q) := by
  have cond : ∀ (s : PullbackCone (realCG.map p) (realCG.map q)) (x : s.pt),
      SSet.toTop.map p (ConcreteCategory.hom s.fst x) =
        SSet.toTop.map q (ConcreteCategory.hom s.snd x) :=
    fun s x => congrArg (fun φ => (ConcreteCategory.hom φ) x) s.condition
  let lift (s : PullbackCone (realCG.map p) (realCG.map q)) :
      s.pt ⟶ realCG.obj (pbSub p q : SSet.{u}) :=
    CompactlyGenerated.ofHom ⟨fun x => (pullbackHomeo p q).symm
        ⟨((ConcreteCategory.hom s.fst x, ConcreteCategory.hom s.snd x) : KSpace (|K| × |M|)),
          cond s x⟩,
      (pullbackHomeo p q).symm.continuous.comp (Continuous.subtype_mk
        (continuous_toKSpace (Y := |K| × |M|) _
          ((ConcreteCategory.hom s.fst).continuous.prodMk (ConcreteCategory.hom s.snd).continuous))
        _)⟩
  have key : ∀ (s : PullbackCone (realCG.map p) (realCG.map q)) (x : s.pt),
      ((pullbackHomeo p q (ConcreteCategory.hom (lift s) x)).1 : |K| × |M|) =
        (ConcreteCategory.hom s.fst x, ConcreteCategory.hom s.snd x) := by
    intro s x
    change ((pullbackHomeo p q ((pullbackHomeo p q).symm _)).1 : |K| × |M|) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ (realCG_pbSub_w p q)) ?_
  refine PullbackCone.IsLimit.mk _ lift (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)
  · ext x
    exact (congrArg Prod.fst (pullbackHomeo_apply p q _)).symm.trans (congrArg Prod.fst (key s x))
  · ext x
    exact (congrArg Prod.snd (pullbackHomeo_apply p q _)).symm.trans (congrArg Prod.snd (key s x))
  · ext x
    apply (pullbackHomeo p q).injective
    apply Subtype.ext
    refine (pullbackHomeo_apply p q _).trans (Eq.trans ?_ (key s x).symm)
    refine Prod.ext ?_ ?_
    · exact congrArg (fun φ => (ConcreteCategory.hom φ) x) h₁
    · exact congrArg (fun φ => (ConcreteCategory.hom φ) x) h₂

instance realCG_preservesPullback : PreservesLimit (cospan p q) realCG :=
  preservesLimit_of_preserves_limit_cone (isPullback_pbSub p q).isLimit
    ((isLimitMapConePullbackConeEquiv realCG (pbSub_w p q)).symm
      (isPullback_realCG_pbSub p q).isLimit)

end Pullback

instance realCG_preservesPullbacks : PreservesLimitsOfShape WalkingCospan realCG.{u} :=
  ⟨fun {K} => preservesLimit_of_iso_diagram realCG (diagramIsoCospan K).symm⟩

instance : PreservesLimitsOfShape (Discrete.{0} PEmpty) realCG.{u} :=
  preservesLimitsOfShape_pempty_of_preservesTerminal realCG

/-- **Realization preserves finite limits** (valued in compactly generated spaces). -/
instance realCG_preservesFiniteLimits : PreservesFiniteLimits realCG.{u} :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks realCG.{u}

end CGLimits

end StableAdams.GammaSpaceHomotopyTheory

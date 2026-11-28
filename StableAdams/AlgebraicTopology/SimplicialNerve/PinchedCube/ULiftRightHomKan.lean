module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftRightHom
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.ParametrizedAdjunction
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ContractibleUnion
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.RightHomObject
public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.ResolutionHom
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.RightHomKan
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftPrismWeaklyContractible
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pinched and prism right-Hom objects in an arbitrary universe

The lifted fixed models `S₊ = SPlusU`, `W = WFU` are cosimplicial frames on the point of `SSet.{u}`
(Reedy cofibrant, objectwise weakly contractible, a point in degree `0`), so for a Kan complex
`K : SSet.{u}` the right-Hom objects `R_{S₊} K` and `R_W K` are Kan; `ψ : S₊ → Δ[•]` and `ρ : W → S₊`
are objectwise weak equivalences between Reedy-cofibrant objects, so `ψ^* : K → R_{S₊} K` and
`ρ^* : R_{S₊} K → R_W K` are weak equivalences.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace PinchedKanU

open SSet StableAdams.GammaSpaceHomotopyTheory ContrUnionU Pinched PinchedU PrismWeakU Frame CoherentMapResU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

lemma pt_eq {U : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u}).obj U) : a = b :=
  stdSimplex.objEquiv.injective (by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _)

/-- The map to the point. -/
def toPt (X : SSet.{u}) : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X

/-- A degreewise bijective map is an isomorphism. -/
lemma isIso_of_bij {X Y : SSet.{u}} (f : X ⟶ Y) (h : ∀ U, Function.Bijective (f.app U)) : IsIso f := by
  have : ∀ U, IsIso (f.app U) := fun U => (isIso_iff_bijective _).2 (h U)
  exact NatIso.isIso_of_isIso_app f

lemma isIso_toPt_Sp0 : IsIso (toPt (SpL.{u} 0)) := by
  refine isIso_of_bij _ fun U => ⟨fun a b _ => ULift.ext
    (Subsingleton.elim (α := Flag (Fin 1) U.unop.len) a.down b.down), fun y => ?_⟩
  exact ⟨ULift.up (Flag.const (0 : Fin 1) _), pt_eq _ _⟩

lemma isIso_toPt_W0 : IsIso (toPt (WL.{u} 0)) := by
  refine isIso_of_bij _ fun U => ⟨fun a b _ => ULift.ext
    (Subsingleton.elim (α := WPair 0 U.unop.len) a.down b.down), fun y => ?_⟩
  exact ⟨ULift.up (basePair (n := 0) _), pt_eq _ _⟩

lemma weq_toPt {X : SSet.{u}} (h : WContr X) : WeakEquivalence (toPt X) := by
  have e : toPt X = terminal.from X ≫ (terminalIsoIsTerminal stdSimplex.isTerminalObj₀.{u}).hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  haveI := (KanQuillen.weakEquivalence_iff _).2 h
  haveI := weq_of_isIso (terminalIsoIsTerminal stdSimplex.isTerminalObj₀.{u}).hom
  infer_instance

instance : IsCofibrant (Δ[0] : SSet.{u}) :=
  (isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

/-- The augmentation `F → cΔ[0]`. -/
def aug (F : SimplexCategory ⥤ SSet.{u}) : F ⟶ (Functor.const SimplexCategory).obj (Δ[0] : SSet.{u}) where
  app x := toPt (F.obj x)
  naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **`S₊` is a cosimplicial frame on the point** of `SSet.{u}`. -/
noncomputable def framePlus : CosimplicialFrame (Δ[0] : SSet.{u}) where
  F := SPlusU
  reedyCofibrant x := (SSet.modelCategoryQuillen.cofibration_iff _).2 (SPlusU_latchMap_mono x.len)
  ε := aug SPlusU
  weak x := weq_toPt (wcontr_Sp x.len)
  e0 := @asIso _ _ _ _ (toPt (SPlusU.obj ⦋0⦌)) isIso_toPt_Sp0
  e0_hom := rfl

/-- **`W` is a cosimplicial frame on the point** of `SSet.{u}`. -/
noncomputable def frameW : CosimplicialFrame (Δ[0] : SSet.{u}) where
  F := WFU
  reedyCofibrant x := (SSet.modelCategoryQuillen.cofibration_iff _).2 (WFU_latchMap_mono x.len)
  ε := aug WFU
  weak x := weq_toPt (wcontr_W x.len)
  e0 := @asIso _ _ _ _ (toPt (WFU.obj ⦋0⦌)) isIso_toPt_W0
  e0_hom := rfl

variable (K : SSet.{u})

/-- `R_{S₊} K ≅ H(S₊, K)`. -/
def RSfixIso : RSfixU K ≅ homObj SPlusU K :=
  NatIso.ofComponents (fun _ => Equiv.toIso Equiv.ulift) (fun _ => rfl)

/-- `R_W K ≅ H(W, K)`. -/
def RWfixIso : RWfixU K ≅ homObj WFU K :=
  NatIso.ofComponents (fun _ => Equiv.toIso Equiv.ulift) (fun _ => rfl)

/-! ### The standard cosimplicial simplex is Reedy cofibrant -/

/-- **`Δ[•]` is Reedy cofibrant** in `SSet.{u}`: its latching maps are monomorphisms. -/
theorem std_latchMap_mono (n : ℕ) : Mono (Reedy.latchMap SimplexReedy.reedy SSet.stdSimplex.{u} ⦋n⦌) := by
  refine LatchMonoU.latchMap_mono _ n (fun a U x y hxy => ?_) ?_
  · apply stdSimplex.objEquiv.injective
    have : Mono a.hom := a.dir
    exact (cancel_mono a.hom).1 (congrArg stdSimplex.objEquiv hxy)
  · intro a b U x y hxy
    have hφ : stdSimplex.objEquiv x ≫ a.hom = stdSimplex.objEquiv y ≫ b.hom := congrArg stdSimplex.objEquiv hxy
    let F := SimplexReedy.imageFactorization (stdSimplex.objEquiv x ≫ a.hom)
    have hi : Function.Surjective F.i.toOrderHom := (SimplexCategory.epi_iff_surjective).1 F.hi
    have key : ∀ {Y : SimplexCategory} (q : Y ⟶ ⦋n⦌), MorphismProperty.identities _ q →
        Function.Surjective q.toOrderHom := by
      rintro Y q ⟨_⟩; exact fun v => ⟨v, rfl⟩
    have hne : ¬ MorphismProperty.identities SimplexCategory F.p := by
      intro h
      apply AugReedy.not_surj_of_latch a
      intro v
      obtain ⟨t, ht⟩ := (key F.p h).comp hi v
      refine ⟨(stdSimplex.objEquiv x).toOrderHom t, ?_⟩
      rw [← ht]
      exact congrArg (fun g : _ ⟶ ⦋n⦌ => g.toOrderHom t) F.fac.symm
    let c : LatchMono.LObj n := ⟨F.Z, F.p, F.hp, hne⟩
    have hra : ∀ t, ∃ s, a.hom.toOrderHom s = F.p.toOrderHom t := by
      intro t
      obtain ⟨u, rfl⟩ := hi t
      exact ⟨(stdSimplex.objEquiv x).toOrderHom u,
        (congrArg (fun g : _ ⟶ ⦋n⦌ => g.toOrderHom u) F.fac).symm⟩
    have hrb : ∀ t, ∃ s, b.hom.toOrderHom s = F.p.toOrderHom t := by
      intro t
      obtain ⟨u, rfl⟩ := hi t
      exact ⟨(stdSimplex.objEquiv y).toOrderHom u,
        (congrArg (fun g : _ ⟶ ⦋n⦌ => g.toOrderHom u) (F.fac.trans hφ)).symm⟩
    obtain ⟨ga, hga⟩ := PinchedKan.factor_thru_mono a.hom (PinchedKan.latch_inj a) F.p hra
    obtain ⟨gb, hgb⟩ := PinchedKan.factor_thru_mono b.hom (PinchedKan.latch_inj b) F.p hrb
    have hma : Mono ga := by
      have : Mono (ga ≫ a.hom) := by rw [hga]; exact F.hp
      exact mono_of_mono ga a.hom
    have hmb : Mono gb := by
      have : Mono (gb ≫ b.hom) := by rw [hgb]; exact F.hp
      exact mono_of_mono gb b.hom
    refine ⟨c, ⟨ga, hma, hga⟩, ⟨gb, hmb, hgb⟩, stdSimplex.objEquiv.symm F.i, stdSimplex.objEquiv.symm F.i, ?_, ?_⟩
    · apply stdSimplex.objEquiv.injective
      have : Mono a.hom := a.dir
      refine (cancel_mono a.hom).1 ?_
      change (F.i ≫ ga) ≫ a.hom = _
      rw [Category.assoc, hga, F.fac]
    · apply stdSimplex.objEquiv.injective
      have : Mono b.hom := b.dir
      refine (cancel_mono b.hom).1 ?_
      change (F.i ≫ gb) ≫ b.hom = _
      rw [Category.assoc, hgb, F.fac, hφ]

/-! ### The maps `ψ^*` and `ρ^*` -/

/-- The cosimplicial `ψ : S₊ → Δ[•]`. -/
def psiNat : SPlusU ⟶ SSet.stdSimplex.{u} where
  app x := psiL x.len
  naturality _ _ α := psiL_natural α

/-- The cosimplicial `ρ : W → S₊`. -/
def rhoNat : WFU.{u} ⟶ SPlusU where
  app x := rhoL x.len
  naturality _ _ α := rhoL_natural α

/-- **Yoneda**: `K ≅ R_Δ K`. -/
noncomputable def yonedaIso : K ≅ homObj SSet.stdSimplex.{u} K :=
  NatIso.ofComponents (fun U => Equiv.toIso (SSet.yonedaEquiv (n := U.unop)).symm) (fun {U V} θ => by
    ext k
    change SSet.yonedaEquiv.symm (K.map θ k) = SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm k
    rw [SSet.yonedaEquiv_symm_naturality_left]
    rfl)

/-- **`ψ^* : K → R_{S₊} K`**, `k ↦ ψ_n ≫ k`. -/
noncomputable def psiStarU : K ⟶ RSfixU K :=
  (yonedaIso K).hom ≫ (homNat psiNat).app K ≫ (RSfixIso K).inv

lemma psiStarU_app {U : SimplexCategoryᵒᵖ} (k : K.obj U) :
    ((psiStarU K).app U k).down = psiL U.unop.len ≫ SSet.yonedaEquiv.symm k := rfl

lemma rhoFixU_eq : rhoFixU K = (RSfixIso K).hom ≫ (homNat rhoNat).app K ≫ (RWfixIso K).inv := rfl

lemma psiStarU_natural {K L : SSet.{u}} (f : K ⟶ L) : f ≫ psiStarU L = psiStarU K ≫ RSmapU f := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun k => ?_)
  apply ULift.ext
  change psiL U.unop.len ≫ SSet.yonedaEquiv.symm (f.app U k) = (psiL U.unop.len ≫ SSet.yonedaEquiv.symm k) ≫ f
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

lemma weq_iso {X Y : SSet.{u}} (e : X ≅ Y) : WeakEquivalence e.hom := weq_of_isIso e.hom

lemma weq_iso_inv {X Y : SSet.{u}} (e : X ≅ Y) : WeakEquivalence e.inv := weq_of_isIso e.inv

/-- **`ψ^*` is a weak equivalence.** -/
theorem psiStarU_weq [KanComplex K] : SSetW.IsWeakEquivalence (psiStarU K) := by
  have hF : IsReedyCofibrant SPlusU.{u} := framePlus.{u}.reedyCofibrant
  have hG : IsReedyCofibrant SSet.stdSimplex.{u} := fun x =>
    (SSet.modelCategoryQuillen.cofibration_iff _).2 (std_latchMap_mono x.len)
  have h := HomBrown.homNat_weq (M := SSet.{u}) hF hG psiNat (fun x => (KanQuillen.weakEquivalence_iff _).2 (psiL_weq x.len)) K
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  haveI := weq_iso (yonedaIso K)
  haveI := weq_iso_inv (RSfixIso K)
  unfold psiStarU
  infer_instance

/-- **`ρ^*` is a weak equivalence.** -/
theorem rhoFixU_weq [KanComplex K] : SSetW.IsWeakEquivalence (rhoFixU K) := by
  have hF : IsReedyCofibrant WFU.{u} := frameW.{u}.reedyCofibrant
  have hG : IsReedyCofibrant SPlusU.{u} := framePlus.{u}.reedyCofibrant
  have h := HomBrown.homNat_weq (M := SSet.{u}) hF hG rhoNat (fun x => (KanQuillen.weakEquivalence_iff _).2 (rhoL_weq x.len)) K
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  haveI := weq_iso (RSfixIso K)
  haveI := weq_iso_inv (RWfixIso K)
  rw [rhoFixU_eq]
  infer_instance

end PinchedKanU

end StableAdams.SectionedFibrationClassification.Univ

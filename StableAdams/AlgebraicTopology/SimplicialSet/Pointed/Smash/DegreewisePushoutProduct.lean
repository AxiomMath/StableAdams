module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pushout products of pointed simplicial sets

Lifting properties for the degreewise
smash `PtSSet.smash`, the based mapping object
`PtSSet.mapObj` and the pointed model `PointedSimplicialSetModel.PointedModel.modelCategory`.

* `mapPre i X : M(B, X) ⟶ M(A, X)`, precomposition with a based map `i : A ⟶ B`;
* `curry_comp`, `curry_smashMap_right`, `curry_smashMap_left`: naturality of the currying
  bijection `Hom_*(A ∧ K, X) ≃ Hom_*(K, M(A, X))` in all three variables;
* `ppow i p : M(B, X) ⟶ M(A, X) ×_{M(A, Y)} M(B, Y)`, the pointed pullback-power map, and
  `hasLiftingProperty_ppow`: it has the right lifting property against every simplicial map
  against which the unpointed pullback-power `Map(B, X) ⟶ Map(A, X) ×_{Map(A, Y)} Map(B, Y)` has
  it; hence (SM7 for `SSet`) it is a Kan fibration for `i` a cofibration and `p` a fibration,
  trivial if `i` or `p` is (`ppow_rlp`);
* `smashPP i j : (B ∧ K) ⊔_{A ∧ K} (A ∧ L) ⟶ B ∧ L` and `hasLiftingProperty_smashPP`: lifting
  problems of `smashPP i j` against `p` correspond to lifting problems of `j` against `ppow i p`;
* `smashPP_cofibration`: the smash pushout product of two pointed cofibrations is a pointed
  cofibration, trivial if either factor is trivial.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial MonoidalCategory
  MonoidalClosed Opposite SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

open PtSSet SSet SSet.modelCategoryQuillen PuncturedCellRetraction

attribute [local instance] KanQuillen.modelCategory

/-! ### Precomposition -/

section Pre

variable {A B : PtSSet.{u}} (i : A ⟶ B) (X : PtSSet.{u})

/-- Precomposition `M(B, X) ⟶ M(A, X)` with a based map `i : A ⟶ B`. -/
def mapPre : mapObj B X ⟶ mapObj A X where
  app m := ⟨fun φ =>
    { app := fun k α => i.app k ≫ φ.app k α
      nat := fun {k l} θ α a => by
        change (φ.app l (θ.unop ≫ α)).toFun ((i.app l).toFun ((A.map θ).toFun a)) =
          (X.map θ).toFun ((φ.app k α).toFun ((i.app k).toFun a))
        rw [app_naturality_toFun i θ a, φ.nat] }, by
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext a
    rfl⟩
  naturality m m' ρ := rfl

end Pre

/-! ### Naturality of currying -/

section Curry

variable {A B K L X Y : PtSSet.{u}}

lemma curry_comp (f : smash A K ⟶ X) (g : X ⟶ Y) :
    curryEquiv (f ≫ g) = curryEquiv f ≫ mapObjMap g := rfl

lemma curry_smashMap_right (j : K ⟶ L) (f : smash A L ⟶ X) :
    curryEquiv (smashMap (𝟙 A) j ≫ f) = j ≫ curryEquiv f := by
  refine NatTrans.ext (funext fun m => Pointed.Hom.ext (funext fun b => MapFam.ext
    (funext fun k => funext fun α => Pointed.Hom.ext (funext fun a => ?_))))
  change (f.app k).toFun (PointedSmash.mk a ((j.app k).toFun ((K.map α.op).toFun b))) =
    (f.app k).toFun (PointedSmash.mk a ((L.map α.op).toFun ((j.app m).toFun b)))
  rw [app_naturality_toFun]

lemma curry_smashMap_left (i : A ⟶ B) (f : smash B K ⟶ X) :
    curryEquiv (smashMap i (𝟙 K) ≫ f) = curryEquiv f ≫ mapPre i X := rfl

end Curry

/-! ### The pullback-power and pushout-product maps -/

section PP

variable {A B K L X Y : PtSSet.{u}} (i : A ⟶ B) (j : K ⟶ L) (p : X ⟶ Y)

lemma smashMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : PtSSet.{u}} (f : A₁ ⟶ A₂) (f' : A₂ ⟶ A₃)
    (g : B₁ ⟶ B₂) (g' : B₂ ⟶ B₃) :
    smashMap f g ≫ smashMap f' g' = smashMap (f ≫ f') (g ≫ g') :=
  NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

/-- The target `M(A, X) ×_{M(A, Y)} M(B, Y)` of the pullback-power map. -/
noncomputable abbrev ppowTgt : PtSSet.{u} := pullback (mapObjMap (A := A) p) (mapPre i Y)

/-- **The pointed pullback-power map** `M(B, X) ⟶ M(A, X) ×_{M(A, Y)} M(B, Y)`. -/
noncomputable def ppow : mapObj B X ⟶ ppowTgt i p :=
  pullback.lift (mapPre i X) (mapObjMap (A := B) p) rfl

@[reassoc (attr := simp)]
lemma ppow_fst : ppow i p ≫ pullback.fst _ _ = mapPre i X := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ppow_snd : ppow i p ≫ pullback.snd _ _ = mapObjMap (A := B) p := pullback.lift_snd _ _ _

/-- The source `(B ∧ K) ⊔_{A ∧ K} (A ∧ L)` of the pushout-product map. -/
noncomputable abbrev ppSrc : PtSSet.{u} := pushout (smashMap i (𝟙 K)) (smashMap (𝟙 A) j)

/-- **The smash pushout-product map** `(B ∧ K) ⊔_{A ∧ K} (A ∧ L) ⟶ B ∧ L`. -/
noncomputable def smashPP : ppSrc i j ⟶ smash B L :=
  pushout.desc (smashMap (𝟙 B) j) (smashMap i (𝟙 L)) (by
    rw [smashMap_comp, smashMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id])

@[reassoc (attr := simp)]
lemma inl_smashPP : pushout.inl _ _ ≫ smashPP i j = smashMap (𝟙 B) j := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_smashPP : pushout.inr _ _ ≫ smashPP i j = smashMap i (𝟙 L) := pushout.inr_desc _ _ _

/-- **Adjunction of lifting problems**: if `j` lifts against `ppow i p`, then `smashPP i j`
lifts against `p`. -/
theorem hasLiftingProperty_smashPP (h : HasLiftingProperty j (ppow i p)) :
    HasLiftingProperty (smashPP i j) p := by
  refine ⟨fun {t b} sq => ?_⟩
  let top' : K ⟶ mapObj B X := curryEquiv (pushout.inl _ _ ≫ t)
  have hb : curryEquiv (pushout.inr _ _ ≫ t) ≫ mapObjMap p = curryEquiv b ≫ mapPre i Y := by
    rw [← curry_comp, ← curry_smashMap_left, Category.assoc, sq.w, inr_smashPP_assoc]
  let bot' : L ⟶ ppowTgt i p := pullback.lift (curryEquiv (pushout.inr _ _ ≫ t)) (curryEquiv b) hb
  have sq' : CommSq top' j (ppow i p) bot' := ⟨by
    apply pullback.hom_ext
    · simp only [top', bot', Category.assoc, ppow_fst, pullback.lift_fst]
      rw [← curry_smashMap_left, ← Category.assoc, pushout.condition, Category.assoc,
        curry_smashMap_right]
    · simp only [top', bot', Category.assoc, ppow_snd, pullback.lift_snd]
      rw [← curry_comp, Category.assoc, sq.w, inl_smashPP_assoc, curry_smashMap_right]⟩
  let l := sq'.lift
  have hl₁ : j ≫ l = top' := sq'.fac_left
  have hl₂ : l ≫ ppow i p = bot' := sq'.fac_right
  refine ⟨⟨⟨curryEquiv.symm l, ?_, ?_⟩⟩⟩
  · apply pushout.hom_ext
    · rw [inl_smashPP_assoc]
      apply curryEquiv.injective
      rw [curry_smashMap_right, Equiv.apply_symm_apply, hl₁]
    · rw [inr_smashPP_assoc]
      apply curryEquiv.injective
      rw [curry_smashMap_left, Equiv.apply_symm_apply, ← ppow_fst, ← Category.assoc, hl₂]
      exact pullback.lift_fst _ _ _
  · apply curryEquiv.injective
    rw [curry_comp, Equiv.apply_symm_apply, ← ppow_snd, ← Category.assoc, hl₂]
    exact pullback.lift_snd _ _ _

end PP

/-! ### The pullback-power map lifts like the unpointed one -/

section Fibration

variable {A B X Y : PtSSet.{u}} (i : A ⟶ B) (p : X ⟶ Y)

lemma mapIncl_pre :
    mapIncl B X ≫ (pre (toSSet.map i)).app (toSSet.obj X) =
      toSSet.map (mapPre i X) ≫ mapIncl A X := by
  ext m φ
  apply Functor.HomObj.ext
  funext k α
  ext a
  change ((((pre (toSSet.map i)).app (toSSet.obj X)).app m ((mapIncl B X).app m φ)).app k α) a = _
  rw [pre_app_app_app]
  rfl

lemma basept_comp : basept A ≫ toSSet.map i = basept B := by
  ext n x
  exact (i.app n).map_point

/-- The unpointed SM7 square for `(toSSet i, toSSet p)`, as an internal-hom square. -/
noncomputable abbrev unpSq :=
  SimplicialModelFunctionComplex.toInternalHomSq
    (Functor.PullbackObjObj.ofHasPullback (sHomFunctor SSet.{u}) (toSSet.map i) (toSSet.map p))

/-- The unpointed pullback-power map, typed with internal homs. -/
noncomputable abbrev πI : (ihom (toSSet.obj B)).obj (toSSet.obj X) ⟶ (unpSq i p).pt :=
  (unpSq i p).π
noncomputable abbrev fstI : (unpSq i p).pt ⟶ (ihom (toSSet.obj A)).obj (toSSet.obj X) :=
  (unpSq i p).fst
noncomputable abbrev sndI : (unpSq i p).pt ⟶ (ihom (toSSet.obj B)).obj (toSSet.obj Y) :=
  (unpSq i p).snd

lemma isPullbackI : IsPullback (fstI i p) (sndI i p) ((ihom (toSSet.obj A)).map (toSSet.map p))
    ((pre (toSSet.map i)).app (toSSet.obj Y)) := (unpSq i p).isPullback

lemma π_fst' : πI i p ≫ fstI i p = (pre (toSSet.map i)).app (toSSet.obj X) :=
  (unpSq i p).π_fst

lemma π_snd' : πI i p ≫ sndI i p = (ihom (toSSet.obj B)).map (toSSet.map p) :=
  (unpSq i p).π_snd

/-- The comparison of the two targets. -/
noncomputable def ι : toSSet.obj (ppowTgt i p) ⟶ (unpSq i p).pt :=
  (isPullbackI i p).lift (toSSet.map (pullback.fst _ _) ≫ mapIncl A X)
    (toSSet.map (pullback.snd _ _) ≫ mapIncl B Y) (by
      rw [Category.assoc, Category.assoc, mapIncl_naturality, mapIncl_pre, ← Category.assoc,
        ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, pullback.condition])

lemma ι_fst : ι i p ≫ fstI i p = toSSet.map (pullback.fst _ _) ≫ mapIncl A X :=
  (isPullbackI i p).lift_fst _ _ _

lemma ι_snd : ι i p ≫ sndI i p = toSSet.map (pullback.snd _ _) ≫ mapIncl B Y :=
  (isPullbackI i p).lift_snd _ _ _

lemma mapIncl_π : mapIncl B X ≫ πI i p = toSSet.map (ppow i p) ≫ ι i p := by
  apply (isPullbackI i p).hom_ext
  · rw [Category.assoc, π_fst', mapIncl_pre, Category.assoc, ι_fst, ← Category.assoc,
      ← Functor.map_comp, ppow_fst]
  · rw [Category.assoc, π_snd', mapIncl_naturality, Category.assoc, ι_snd, ← Category.assoc,
      ← Functor.map_comp, ppow_snd]

/-- **`ppow i p` lifts against every map against which the unpointed pullback-power lifts.** -/
theorem hasLiftingProperty_ppow {S T : SSet.{u}} (m : S ⟶ T)
    (h : HasLiftingProperty m (πI i p)) : HasLiftingProperty m (toSSet.map (ppow i p)) := by
  refine ⟨fun {tt bb} sq0 => ?_⟩
  have sq1 : CommSq (tt ≫ mapIncl B X) m (πI i p) (bb ≫ ι i p) := ⟨by
    rw [Category.assoc, mapIncl_π, ← Category.assoc, sq0.w, Category.assoc]⟩
  let ℓ := sq1.lift
  have hℓ₁ : m ≫ ℓ = tt ≫ mapIncl B X := sq1.fac_left
  have hℓ₂ : ℓ ≫ πI i p = bb ≫ ι i p := sq1.fac_right
  have hpre : ℓ ≫ (pre (toSSet.map i)).app (toSSet.obj X) =
      bb ≫ toSSet.map (pullback.fst _ _) ≫ mapIncl A X := by
    rw [← π_fst', ← Category.assoc, hℓ₂, Category.assoc, ι_fst]
  have hK := isPullback_mapIncl B X
  have hA := isPullback_mapIncl A X
  have hc : ℓ ≫ (pre (basept B)).app (toSSet.obj X) = isTerminalPtS.from _ ≫ constPt X := by
    rw [← basept_comp i, pre_map, NatTrans.comp_app, ← Category.assoc, hpre, Category.assoc,
      Category.assoc, hA.w, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ constPt X) (isTerminalPtS.hom_ext _ _)
  let ℓ' : T ⟶ toSSet.obj (mapObj B X) := hK.lift ℓ (isTerminalPtS.from _) hc
  have hℓ' : ℓ' ≫ mapIncl B X = ℓ := hK.lift_fst _ _ _
  have hR := (IsPullback.of_hasPullback (mapObjMap (A := A) p) (mapPre i Y)).map toSSet.{u}
  refine ⟨⟨⟨ℓ', ?_, ?_⟩⟩⟩
  · apply hK.hom_ext
    · rw [Category.assoc, hℓ', hℓ₁]
    · exact isTerminalPtS.hom_ext _ _
  · apply hR.hom_ext
    · apply hA.hom_ext
      · have e : toSSet.map (ppow i p) ≫ toSSet.map (pullback.fst _ _) =
            toSSet.map (mapPre i X) := by rw [← Functor.map_comp, ppow_fst]
        rw [Category.assoc, Category.assoc, reassoc_of% e, ← mapIncl_pre,
          ← Category.assoc, hℓ', hpre, Category.assoc]
      · exact isTerminalPtS.hom_ext _ _
    · apply (isPullback_mapIncl B Y).hom_ext
      · have e : toSSet.map (ppow i p) ≫ toSSet.map (pullback.snd _ _) =
            toSSet.map (mapObjMap (A := B) p) := by rw [← Functor.map_comp, ppow_snd]
        rw [Category.assoc, Category.assoc, reassoc_of% e, ← mapIncl_naturality,
          ← Category.assoc, hℓ', ← π_snd', ← Category.assoc, hℓ₂, Category.assoc, ι_snd,
          Category.assoc]
      · exact isTerminalPtS.hom_ext _ _

/-- **The pointed pullback-power is a Kan fibration**, trivial if `i` or `p` is. -/
theorem ppow_rlp (hi : Mono (toSSet.map i)) (hp : J.rlp (toSSet.map p)) :
    J.rlp (toSSet.map (ppow i p)) ∧
      (SSetW.IsWeakEquivalence (toSSet.map i) ∨ SSetW.IsWeakEquivalence (toSSet.map p) →
        I.rlp (toSSet.map (ppow i p))) := by
  have : Cofibration (toSSet.map i) := (modelCategoryQuillen.cofibration_iff _).2 hi
  have : Fibration (toSSet.map p) := (modelCategoryQuillen.fibration_iff _).2 hp
  have h7 := SimplicialModelFunctionComplex.sm7_sSet (toSSet.map i) (toSSet.map p)
    (Functor.PullbackObjObj.ofHasPullback (sHomFunctor SSet.{u}) (toSSet.map i) (toSSet.map p))
  refine ⟨fun _ _ ι hι => hasLiftingProperty_ppow i p ι (h7.1 ι hι), fun hw => ?_⟩
  have hw' : WeakEquivalence (toSSet.map i) ∨ WeakEquivalence (toSSet.map p) := by
    rcases hw with hw | hw
    · exact Or.inl ((KanQuillen.weakEquivalence_iff _).2 hw)
    · exact Or.inr ((KanQuillen.weakEquivalence_iff _).2 hw)
  have hI : I.rlp (πI i p) :=
    KanQuillen.trivialFibrations_le_rlp_I KanQuillen.keyFacts _ ⟨h7.1, h7.2 hw'⟩
  exact fun _ _ b hb => hasLiftingProperty_ppow i p b (hI b hb)

end Fibration

/-! ### The smash pushout-product of pointed cofibrations -/

section Smash

attribute [local instance] categoryWithWeakEquivalences categoryWithFibrations
  categoryWithCofibrations modelCategory

lemma lift_mono_of_rlp_I {S T X Y : SSet.{u}} (m : S ⟶ T) [Mono m] (q : X ⟶ Y) (hq : I.rlp q) :
    HasLiftingProperty m q := by
  rw [← rlp_monomorphisms] at hq
  exact hq m (monomorphisms.infer_property m)

/-- **The smash pushout product of two pointed cofibrations is a pointed cofibration, trivial if
either factor is trivial.** -/
theorem smashPP_cofibration {A B K L : PtSSet.{u}} (i : A ⟶ B) (j : K ⟶ L)
    (hi : Mono (toSSet.map i)) (hj : Mono (toSSet.map j)) :
    Mono (toSSet.map (smashPP i j)) ∧
      (SSetW.IsWeakEquivalence (toSSet.map i) ∨ SSetW.IsWeakEquivalence (toSSet.map j) →
        SSetW.IsWeakEquivalence (toSSet.map (smashPP i j))) := by
  have hcof : cofibrations PtSSet.{u} (smashPP i j) := by
    rw [← llp_eq_of_wfs (cofibrations PtSSet.{u}) (trivialFibrations PtSSet.{u})]
    intro X Y p hp
    apply hasLiftingProperty_smashPP
    apply hasLiftingProperty_of
    exact lift_mono_of_rlp_I _ _ ((ppow_rlp i p hi hp.1).2 (Or.inr hp.2))
  refine ⟨(cofP_iff _).1 hcof, fun hw => ?_⟩
  have htriv : trivialCofibrations PtSSet.{u} (smashPP i j) := by
    rw [← llp_eq_of_wfs (trivialCofibrations PtSSet.{u}) (fibrations PtSSet.{u})]
    intro X Y p hp
    apply hasLiftingProperty_smashPP
    apply hasLiftingProperty_of
    rcases hw with hw | hw
    · exact lift_mono_of_rlp_I _ _ ((ppow_rlp i p hi hp).2 (Or.inl hw))
    · have h1 : trivialCofibrations SSet.{u} (toSSet.map j) := ⟨hj, hw⟩
      have h2 : fibrations SSet.{u} (toSSet.map (ppow i p)) := (ppow_rlp i p hi hp).1
      exact hasLiftingProperty_of_wfs _ _ h1 h2
  exact htriv.2

/-! ### Tensors `A ⊗ K = A ∧ K₊` -/

/-- `K ⟶ K₊` on underlying simplicial sets. -/
def someMap (K : SSet.{u}) : K ⟶ toSSet.obj (plus.obj K) where
  app n := TypeCat.ofHom fun x => some x
  naturality _ _ _ := rfl

lemma isPushout_of_app' {A B X P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ P} {b : X ⟶ P}
    (w : t ≫ r = l ≫ b) (h : ∀ n, IsPushout (t.app n) (l.app n) (r.app n) (b.app n)) :
    IsPushout t l r b :=
  ⟨⟨w⟩, ⟨evaluationJointlyReflectsColimits _ fun n =>
    (isColimitMapCoconePushoutCoconeEquiv _ w).2 (h n).isColimit⟩⟩

lemma isPushout_plus {K L : SSet.{u}} (j : K ⟶ L) [hj : Mono j] :
    IsPushout j (someMap K) (someMap L) (toSSet.map (plus.map j)) := by
  refine isPushout_of_app' rfl fun n => ?_
  have hinj : Function.Injective (j.app n) :=
    (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app j).1 hj n)
  have hmono : Mono ((someMap L).app n) :=
    (CategoryTheory.mono_iff_injective _).2 fun _ _ h => Option.some_injective _ h
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
    · intro x y ⟨h1, _⟩; exact hinj h1
    · intro x o h
      rcases o with _ | k
      · exact absurd h (Option.some_ne_none _)
      · have h' : x = j.app n k := (Option.some_injective _ h)
        exact ⟨k, h'.symm, rfl⟩
  · ext o
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases o with _ | x
    · exact Or.inr ⟨none, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
  · intro o o' ho ho' _
    rcases o with _ | x
    · rcases o' with _ | x'
      · rfl
      · exact absurd ⟨x', rfl⟩ ho'
    · exact absurd ⟨x, rfl⟩ ho

lemma mono_plus_map {K L : SSet.{u}} (j : K ⟶ L) [hj : Mono j] : Mono (toSSet.map (plus.map j)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  have hinj : Function.Injective (j.app n) :=
    (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app j).1 hj n)
  intro o o' h
  rcases o with _ | x <;> rcases o' with _ | x'
  · rfl
  · exact absurd h (Option.some_ne_none _).symm
  · exact absurd h (Option.some_ne_none _)
  · exact congrArg some (hinj (Option.some_injective _ h))

lemma weak_plus_map {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (hw : SSetW.IsWeakEquivalence j) :
    SSetW.IsWeakEquivalence (toSSet.map (plus.map j)) := by
  have : (trivialCofibrations SSet.{u}).IsStableUnderCobaseChange := by
    rw [← llp_eq_of_wfs (trivialCofibrations SSet.{u}) (fibrations SSet.{u})]; infer_instance
  have h : trivialCofibrations SSet.{u} j := ⟨inferInstanceAs (Mono j), hw⟩
  exact (MorphismProperty.of_isPushout (isPushout_plus j).flip h).2

/-- The tensor pushout-product `(B ⊗ K) ⊔_{A ⊗ K} (A ⊗ L) ⟶ B ⊗ L`, `A ⊗ K = A ∧ K₊`. -/
noncomputable abbrev tensorPP {A B : PtSSet.{u}} (i : A ⟶ B) {K L : SSet.{u}} (j : K ⟶ L) :=
  smashPP i (plus.map j)

/-- **The tensor pushout product of a pointed cofibration with an unpointed monomorphism is a
pointed cofibration, trivial if either factor is trivial.** -/
theorem tensorPP_cofibration {A B : PtSSet.{u}} (i : A ⟶ B) {K L : SSet.{u}} (j : K ⟶ L)
    (hi : Mono (toSSet.map i)) [Mono j] :
    Mono (toSSet.map (tensorPP i j)) ∧
      (SSetW.IsWeakEquivalence (toSSet.map i) ∨ SSetW.IsWeakEquivalence j →
        SSetW.IsWeakEquivalence (toSSet.map (tensorPP i j))) := by
  have h := smashPP_cofibration i (plus.map j) hi (mono_plus_map j)
  refine ⟨h.1, fun hw => h.2 ?_⟩
  rcases hw with hw | hw
  · exact Or.inl hw
  · exact Or.inr (weak_plus_map j hw)

end Smash

end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

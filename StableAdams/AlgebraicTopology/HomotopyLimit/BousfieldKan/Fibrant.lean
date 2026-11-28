module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.OverNerveLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Algebra.Group.End
import Aesop.Main
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Fibrancy of the Bousfield–Kan homotopy limit

For `J : Type u₁` with `Category.{v₁} J` and diagrams `F G : J ⥤ SSet.{w}`:

* `holim_kanComplex`: if every `F a` is a Kan complex, `holim F` is a Kan complex;
* `holim_fibration`: if `p : F ⟶ G` is objectwise a Kan fibration, so is `holim p`;
* `holim_rlp_I`: if `p` is objectwise a trivial fibration (right lifting property against the
  boundary inclusions), so is `holim p`.

All three live in `SSet.{max u₁ v₁ w}`; no smallness of `J` is used. They follow from the
cellular lifting theorem `HoLim.exists_lift`, the correspondence between maps `K ⟶ holim F` and
natural maps `N(J/–) ⊗ K ⟶ F` (`fromCyl`, `toCyl`), and the transfer of lifting properties
along `SSet.uliftFunctor` (`hasLiftingProperty_uliftFunctor_map`, `fibration_uliftFunctor_map`,
`rlp_I_uliftFunctor_map`).
-/

noncomputable section

universe w v₁ u₁ v t u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet HomotopicalAlgebra

namespace StableAdams.EtaleHomotopyType

namespace HoLim

/-! ### Lifting properties along `SSet.uliftFunctor` -/

section ULift

/-- `SSet.uliftFunctor` is fully faithful. -/
def uliftFullyFaithful : (SSet.uliftFunctor.{v, w}).FullyFaithful :=
  fullyFaithfulULiftFunctor.whiskeringRight _

lemma hasLiftingProperty_uliftFunctor_map {A B X Y : SSet.{w}} (i : A ⟶ B) (p : X ⟶ Y)
    [HasLiftingProperty i p] :
    HasLiftingProperty (SSet.uliftFunctor.{v}.map i) (SSet.uliftFunctor.{v}.map p) := by
  refine ⟨fun {f g} sq => ?_⟩
  let ff := uliftFullyFaithful.{w, v}
  have sq' : CommSq (ff.preimage f) i p (ff.preimage g) :=
    ⟨ff.map_injective (by simp only [Functor.map_comp, ff.map_preimage, sq.w])⟩
  exact ⟨⟨{ l := SSet.uliftFunctor.{v}.map sq'.lift
            fac_left := by
              rw [← Functor.map_comp, sq'.fac_left, ff.map_preimage]
            fac_right := by
              rw [← Functor.map_comp, sq'.fac_right, ff.map_preimage] }⟩⟩

/-- The standard simplex in the larger universe is the lift of the standard simplex. -/
def stdSimplexULiftIso (n : SimplexCategory) :
    stdSimplex.{max w v}.obj n ≅ SSet.uliftFunctor.{v}.obj (stdSimplex.{w}.obj n) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    (stdSimplex.objEquiv.trans (stdSimplex.objEquiv.symm.trans Equiv.ulift.symm)))
    (fun _ => rfl)

/-- A subcomplex of `Δ[n]` cut out by a universe-independent condition, in two universes. -/
def subcomplexULiftIso {n : SimplexCategory} (S : (stdSimplex.{w}.obj n).Subcomplex)
    (S' : (stdSimplex.{max w v}.obj n).Subcomplex)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (x : (stdSimplex.{max w v}.obj n).obj m),
      x ∈ S'.obj m ↔ stdSimplex.objEquiv.symm (stdSimplex.objEquiv x) ∈ S.obj m) :
    (S' : SSet.{max w v}) ≅ SSet.uliftFunctor.{v}.obj (S : SSet.{w}) :=
  NatIso.ofComponents (fun m => Equiv.toIso
    { toFun := fun x => ULift.up ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1),
        (h m x.1).1 x.2⟩
      invFun := fun y => ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv y.down.1),
        (h m _).2 y.down.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    (fun _ => rfl)

/-- The arrow isomorphism between the inclusion of `S'` and the lift of the inclusion of `S`. -/
def subcomplexULiftArrowIso {n : SimplexCategory} (S : (stdSimplex.{w}.obj n).Subcomplex)
    (S' : (stdSimplex.{max w v}.obj n).Subcomplex)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (x : (stdSimplex.{max w v}.obj n).obj m),
      x ∈ S'.obj m ↔ stdSimplex.objEquiv.symm (stdSimplex.objEquiv x) ∈ S.obj m) :
    Arrow.mk S'.ι ≅ Arrow.mk (SSet.uliftFunctor.{v}.map S.ι) :=
  Arrow.isoMk (subcomplexULiftIso S S' h) (stdSimplexULiftIso n)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

lemma hornArrowIso_aux (n : ℕ) (i : Fin (n + 1)) (m : SimplexCategoryᵒᵖ)
    (x : (stdSimplex.{max w v}.obj ⦋n⦌).obj m) :
    x ∈ (horn.{max w v} n i).obj m ↔
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv x) ∈ (horn.{w} n i).obj m := Iff.rfl

lemma boundaryArrowIso_aux (n : ℕ) (m : SimplexCategoryᵒᵖ)
    (x : (stdSimplex.{max w v}.obj ⦋n⦌).obj m) :
    x ∈ (boundary.{max w v} n).obj m ↔
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv x) ∈ (boundary.{w} n).obj m := Iff.rfl

open modelCategoryQuillen in
/-- The lift of a Kan fibration is a Kan fibration. -/
lemma fibration_uliftFunctor_map {X Y : SSet.{w}} (p : X ⟶ Y) [Fibration p] :
    Fibration (SSet.uliftFunctor.{v}.map p) := by
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  have := hasLiftingProperty_uliftFunctor_map.{w, v} (horn.{w} (n + 1) i).ι p
  exact HasLiftingProperty.of_arrow_iso_left
    (subcomplexULiftArrowIso _ _ (hornArrowIso_aux.{w, v} (n + 1) i)).symm _

open modelCategoryQuillen in
/-- The lift of a trivial fibration is a trivial fibration. -/
lemma rlp_I_uliftFunctor_map {X Y : SSet.{w}} (p : X ⟶ Y) (hp : I.rlp p) :
    I.rlp (SSet.uliftFunctor.{v}.map p) := by
  intro _ _ _ hf
  obtain ⟨n⟩ := hf
  have := hp _ (boundary_ι_mem_I.{w} n)
  have := hasLiftingProperty_uliftFunctor_map.{w, v} (boundary.{w} n).ι p
  exact HasLiftingProperty.of_arrow_iso_left
    (subcomplexULiftArrowIso _ _ (boundaryArrowIso_aux.{w, v} n)).symm _

end ULift

/-! ### Maps into the homotopy limit -/

section Adjunction

variable {J : Type u₁} [Category.{v₁} J]

/-- For a simplex `x : K_n`, the map `N(J/–) ⊗ Δ[n] ⟶ N(J/–) ⊗ K` it classifies. -/
def cylOf {K : SSet.{max u₁ v₁ w}} {n : SimplexCategory} (x : K.obj (op n)) :
    cyl.{w} (J := J) n ⟶ overNerve.{w} J ⋙ tensorRight K where
  app j := (overNerve.{w} J).obj j ◁ yonedaEquiv.symm x
  naturality _ _ _ := (whisker_exchange _ _).symm

/-- The map `N(J/–) ⊗ K ⟶ N(J/–) ⊗ L` induced by `i : K ⟶ L`. -/
def nerveWhisker {K L : SSet.{max u₁ v₁ w}} (i : K ⟶ L) :
    overNerve.{w} J ⋙ tensorRight K ⟶ overNerve.{w} J ⋙ tensorRight L where
  app j := (overNerve.{w} J).obj j ◁ i
  naturality _ _ _ := (whisker_exchange _ _).symm

lemma cylMap_cylOf {K : SSet.{max u₁ v₁ w}} {m n : SimplexCategory} (f : m ⟶ n)
    (x : K.obj (op n)) : cylMap f ≫ cylOf.{w} (J := J) x = cylOf (K.map f.op x) := by
  ext j : 2
  change (_ ◁ stdSimplex.map f) ≫ (_ ◁ yonedaEquiv.symm x) = _ ◁ yonedaEquiv.symm (K.map f.op x)
  rw [← MonoidalCategory.whiskerLeft_comp, yonedaEquiv_symm_naturality_left]

lemma cylOf_nerveWhisker {K L : SSet.{max u₁ v₁ w}} (i : K ⟶ L) {n : SimplexCategory}
    (x : K.obj (op n)) : cylOf.{w} (J := J) x ≫ nerveWhisker i = cylOf (i.app _ x) := by
  ext j : 2
  change (_ ◁ yonedaEquiv.symm x) ≫ (_ ◁ i) = _ ◁ yonedaEquiv.symm (i.app _ x)
  rw [← MonoidalCategory.whiskerLeft_comp, yonedaEquiv_symm_comp]

variable {F G : J ⥤ SSet.{w}}

/-- A natural map `N(J/–) ⊗ K ⟶ F` gives a map `K ⟶ holim F`. -/
def fromCyl {K : SSet.{max u₁ v₁ w}} (φ : overNerve.{w} J ⋙ tensorRight K ⟶ lift F) :
    K ⟶ (holim J).obj F where
  app n := TypeCat.ofHom fun x => cylOf x ≫ φ
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change cylOf (K.map f x) ≫ φ = cylMap f.unop ≫ cylOf x ≫ φ
    rw [← Category.assoc, cylMap_cylOf]
    rfl

lemma fromCyl_app {K : SSet.{max u₁ v₁ w}} (φ : overNerve.{w} J ⋙ tensorRight K ⟶ lift F)
    {n : SimplexCategoryᵒᵖ} (x : K.obj n) : (fromCyl φ).app n x = cylOf x ≫ φ := rfl

lemma comp_fromCyl {K L : SSet.{max u₁ v₁ w}} (i : K ⟶ L)
    (φ : overNerve.{w} J ⋙ tensorRight L ⟶ lift F) :
    i ≫ fromCyl φ = fromCyl (nerveWhisker i ≫ φ) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change cylOf (i.app n x) ≫ φ = cylOf x ≫ nerveWhisker i ≫ φ
  rw [← Category.assoc, cylOf_nerveWhisker]

lemma fromCyl_comp {K : SSet.{max u₁ v₁ w}} (φ : overNerve.{w} J ⋙ tensorRight K ⟶ lift F)
    (p : F ⟶ G) :
    fromCyl φ ≫ (holim J).map p = fromCyl (φ ≫ Functor.whiskerRight p SSet.uliftFunctor) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Category.assoc (cylOf x) φ (Functor.whiskerRight p SSet.uliftFunctor)

/-- The identity simplex of `Δ[n]`. -/
abbrev idSimplex (n : SimplexCategory) : (stdSimplex.{t}.obj n).obj (op n) :=
  stdSimplex.objEquiv.symm (𝟙 n)

lemma cylOf_app_idSimplex {K : SSet.{max u₁ v₁ w}} {n : SimplexCategory} (x : K.obj (op n))
    (j : J) (σ : ((overNerve.{w} J).obj j).obj (op n)) :
    ((cylOf.{w} (J := J) x).app j).app (op n)
        (Prod.mk σ (idSimplex.{max u₁ v₁ w} n) : ((cyl.{w} (J := J) n).obj j).obj (op n)) =
      (Prod.mk σ x : ((overNerve.{w} J).obj j ⊗ K).obj (op n)) := by
  change (σ, (yonedaEquiv.symm x).app (op n) (stdSimplex.objEquiv.symm (𝟙 n))) = (σ, x)
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  simp

lemma fromCyl_injective {K : SSet.{max u₁ v₁ w}} {φ ψ : overNerve.{w} J ⋙ tensorRight K ⟶ lift F}
    (h : fromCyl φ = fromCyl ψ) : φ = ψ := by
  refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun y => ?_))
  obtain ⟨n⟩ := n
  obtain ⟨σ, x⟩ := y
  have h' := congrArg (fun η : cyl.{w} (J := J) n ⟶ lift F =>
    (η.app j).app (op n) (Prod.mk σ (idSimplex.{max u₁ v₁ w} n) :
      ((cyl.{w} (J := J) n).obj j).obj (op n)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) x)
  have e := cylOf_app_idSimplex.{w} (J := J) x j σ
  calc ((φ.app j).app (op n)) (σ, x)
      = ((φ.app j).app (op n)) (((cylOf.{w} (J := J) x).app j).app (op n)
          (Prod.mk σ (idSimplex.{max u₁ v₁ w} n) : ((cyl.{w} (J := J) n).obj j).obj (op n))) := by
        rw [e]
    _ = ((ψ.app j).app (op n)) (((cylOf.{w} (J := J) x).app j).app (op n)
          (Prod.mk σ (idSimplex.{max u₁ v₁ w} n) : ((cyl.{w} (J := J) n).obj j).obj (op n))) := h'
    _ = ((ψ.app j).app (op n)) (σ, x) := by rw [e]

/-- The value of `g : K ⟶ holim F` on `(σ, x)`. -/
def toCylVal {K : SSet.{max u₁ v₁ w}} (g : K ⟶ (holim J).obj F) (j : J) {n : SimplexCategoryᵒᵖ}
    (σ : ((overNerve.{w} J).obj j).obj n) (x : K.obj n) : ((lift F).obj j).obj n :=
  (((g.app n x : cyl.{w} (J := J) n.unop ⟶ lift F).app j).app n
    (Prod.mk σ (idSimplex.{max u₁ v₁ w} n.unop) : ((cyl.{w} (J := J) n.unop).obj j).obj n))

lemma g_app_map {K : SSet.{max u₁ v₁ w}} (g : K ⟶ (holim J).obj F) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (x : K.obj n) :
    (g.app m (K.map f x) : cyl.{w} (J := J) m.unop ⟶ lift F) =
      cylMap f.unop ≫ (g.app n x : cyl.{w} (J := J) n.unop ⟶ lift F) :=
  ConcreteCategory.congr_hom (g.naturality f) x

lemma idSimplex_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (stdSimplex.{t}.map f.unop).app m (idSimplex.{t} m.unop) =
      (stdSimplex.{t}.obj n.unop).map f (idSimplex.{t} n.unop) := by
  apply stdSimplex.objEquiv.injective
  change 𝟙 _ ≫ f.unop = f.unop ≫ 𝟙 _
  simp

lemma toCylVal_map {K : SSet.{max u₁ v₁ w}} (g : K ⟶ (holim J).obj F) (j : J)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (σ : ((overNerve.{w} J).obj j).obj n) (x : K.obj n) :
    toCylVal g j (((overNerve.{w} J).obj j).map f σ) (K.map f x) =
      ((lift F).obj j).map f (toCylVal g j σ x) := by
  unfold toCylVal
  rw [g_app_map g f x]
  have h := ConcreteCategory.congr_hom
    (((g.app n x : cyl.{w} (J := J) n.unop ⟶ lift F).app j).naturality f)
    (Prod.mk σ (idSimplex.{max u₁ v₁ w} n.unop) : ((cyl.{w} (J := J) n.unop).obj j).obj n)
  refine Eq.trans ?_ h
  change (((g.app n x : cyl.{w} (J := J) n.unop ⟶ lift F).app j).app m)
      (Prod.mk (((overNerve.{w} J).obj j).map f σ)
        ((stdSimplex.map f.unop).app m (idSimplex.{max u₁ v₁ w} m.unop))) = _
  rw [idSimplex_map]
  rfl

lemma toCylVal_natJ {K : SSet.{max u₁ v₁ w}} (g : K ⟶ (holim J).obj F) {j j' : J} (a : j ⟶ j')
    {n : SimplexCategoryᵒᵖ} (σ : ((overNerve.{w} J).obj j).obj n) (x : K.obj n) :
    toCylVal g j' (((overNerve.{w} J).map a).app n σ) x =
      ((lift F).map a).app n (toCylVal g j σ x) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((g.app n x : cyl.{w} (J := J) n.unop ⟶ lift F).naturality a) n)
    (Prod.mk σ (idSimplex.{max u₁ v₁ w} n.unop) : ((cyl.{w} (J := J) n.unop).obj j).obj n)
  exact h

/-- A map `K ⟶ holim F` gives a natural map `N(J/–) ⊗ K ⟶ F`. -/
def toCyl {K : SSet.{max u₁ v₁ w}} (g : K ⟶ (holim J).obj F) :
    overNerve.{w} J ⋙ tensorRight K ⟶ lift F where
  app j :=
    { app := fun n => TypeCat.ofHom fun y => toCylVal g j y.1 y.2
      naturality := fun n m f => ConcreteCategory.hom_ext _ _ fun y =>
        toCylVal_map g j f y.1 y.2 }
  naturality j j' a := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y =>
    toCylVal_natJ g a y.1 y.2)

lemma fromCyl_toCyl {K : SSet.{max u₁ v₁ w}} (g : K ⟶ (holim J).obj F) :
    fromCyl (toCyl g) = g := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨n⟩ := n
  refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun m =>
    ConcreteCategory.hom_ext _ _ fun y => ?_))
  obtain ⟨σ, t⟩ := y
  change toCylVal g j σ ((yonedaEquiv.symm x).app m t) = _
  have hx : (yonedaEquiv.symm x).app m t = K.map (stdSimplex.objEquiv t).op x := by
    rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
  rw [hx]
  unfold toCylVal
  rw [g_app_map g (stdSimplex.objEquiv t).op x]
  change ((g.app (op n) x : cyl.{w} (J := J) n ⟶ lift F).app j).app m
      (Prod.mk σ ((stdSimplex.map (stdSimplex.objEquiv t)).app m (idSimplex.{max u₁ v₁ w} m.unop))) =
    ((g.app (op n) x : cyl.{w} (J := J) n ⟶ lift F).app j).app m (Prod.mk σ t)
  congr 2
  apply stdSimplex.objEquiv.injective
  change 𝟙 _ ≫ stdSimplex.objEquiv t = stdSimplex.objEquiv t
  rw [Category.id_comp]

end Adjunction

/-! ### Lifting against `holim p` -/

section Lifting

variable {J : Type u₁} [Category.{v₁} J]

/-- If `p : F ⟶ G` has, objectwise after lifting universes, the right lifting property against
all pushout-products `∂Δ[d] □ i`, then `holim p` has the right lifting property against `i`. -/
theorem holim_hasLiftingProperty {K L : SSet.{max u₁ v₁ w}} (i : K ⟶ L) {F G : J ⥤ SSet.{w}}
    (p : F ⟶ G)
    (hp : ∀ (a : J) (d : ℕ),
      HasLiftingProperty (Lift.sqC.{w, v₁, u₁} i d).ι (SSet.uliftFunctor.{max u₁ v₁}.map (p.app a))) :
    HasLiftingProperty i ((holim J).map p) := by
  refine ⟨fun {f g} sq => ?_⟩
  let p' := Functor.whiskerRight p SSet.uliftFunctor.{max u₁ v₁}
  have huv : ∀ j, (toCyl f).app j ≫ p'.app j =
      ((overNerve.{w} J).obj j ◁ i) ≫ (toCyl g).app j := by
    have e : toCyl f ≫ p' = nerveWhisker i ≫ toCyl g := by
      apply fromCyl_injective
      rw [← fromCyl_comp, ← comp_fromCyl, fromCyl_toCyl, fromCyl_toCyl, sq.w]
    intro j
    exact NatTrans.congr_app e j
  obtain ⟨W, hW₁, hW₂⟩ := exists_lift i p' hp (toCyl f) (toCyl g) huv
  have hW₁' : nerveWhisker i ≫ W = toCyl f := NatTrans.ext (funext hW₁)
  exact ⟨⟨{ l := fromCyl W
            fac_left := by rw [comp_fromCyl, hW₁', fromCyl_toCyl]
            fac_right := by rw [fromCyl_comp, hW₂, fromCyl_toCyl] }⟩⟩

lemma mono_sqC_ι {K L : SSet.{max u₁ v₁ w}} (i : K ⟶ L) [Mono i] (d : ℕ) :
    Mono (Lift.sqC.{w, v₁, u₁} i d).ι := by
  have : Mono (((curriedTensor SSet.{max u₁ v₁ w}).obj Δ[d]).map i) :=
    (tensorLeft Δ[d]).map_mono i
  have : Mono (((curriedTensor SSet.{max u₁ v₁ w}).map ∂Δ[d].ι).app L) :=
    (tensorRight L).map_mono ∂Δ[d].ι
  refine Functor.PushoutObjObj.mono_ι_of_isPullback (Lift.sqC.{w, v₁, u₁} i d)
    (IsPullback.mk' (by exact (whisker_exchange _ _).symm) ?_ ?_)
  · intro _ _ _ h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa using h₂ =≫ CartesianMonoidalCategory.fst _ _
    · simpa using h₁ =≫ CartesianMonoidalCategory.snd _ _
  · intro _ a b h
    refine ⟨CartesianMonoidalCategory.lift (b ≫ CartesianMonoidalCategory.fst _ _)
      (a ≫ CartesianMonoidalCategory.snd _ _), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simpa using (h =≫ CartesianMonoidalCategory.fst _ _).symm
      · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using h =≫ CartesianMonoidalCategory.snd _ _

open modelCategoryQuillen in
/-- **The homotopy limit of an objectwise Kan fibration is a Kan fibration.** -/
theorem holim_fibration {F G : J ⥤ SSet.{w}} (p : F ⟶ G) [hp : ∀ a, Fibration (p.app a)] :
    Fibration ((holim J).map p) := by
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨k⟩⟩ := hf
  refine holim_hasLiftingProperty _ p fun a d => ?_
  have hfib := fibration_uliftFunctor_map.{w, max u₁ v₁} (p.app a)
  exact anodyneExtensions_pushoutObjObjι _ (anodyneExtensions.horn_ι k) _
    ((HomotopicalAlgebra.fibration_iff _).1 hfib)

open modelCategoryQuillen in
/-- **The homotopy limit of an objectwise trivial fibration is a trivial fibration.** -/
theorem holim_rlp_I {F G : J ⥤ SSet.{w}} (p : F ⟶ G) (hp : ∀ a, I.rlp (p.app a)) :
    I.rlp ((holim J).map p) := by
  intro _ _ _ hf
  obtain ⟨n⟩ := hf
  refine holim_hasLiftingProperty _ p fun a d => ?_
  have h := rlp_I_uliftFunctor_map.{w, max u₁ v₁} (p.app a) (hp a)
  rw [← rlp_monomorphisms] at h
  have := mono_sqC_ι.{w, v₁, u₁} (boundary.{max u₁ v₁ w} n).ι d
  exact h _ (MorphismProperty.monomorphisms.infer_property _)

end Lifting

/-! ### Kan complexes -/

section Kan

variable {J : Type u₁} [Category.{v₁} J]

/-- A simplicial set whose simplices are unique is a Kan complex. -/
lemma kanComplex_of_subsingleton (X : SSet.{u}) (h : ∀ m, Subsingleton (X.obj m))
    (h' : ∀ m, Nonempty (X.obj m)) : KanComplex X := by
  rw [KanComplex.iff]
  intro n i f _
  refine ⟨{ app := fun m => TypeCat.ofHom fun _ => Classical.choice (h' m)
            naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
              Subsingleton.elim _ _ }, fun j hj => ?_⟩
  exact NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)

lemma subsingleton_terminal_obj (m : SimplexCategoryᵒᵖ) : Subsingleton ((⊤_ SSet.{w}).obj m) := by
  obtain ⟨⟨m⟩⟩ := m
  refine ⟨fun x y => ?_⟩
  have : yonedaEquiv.symm x = yonedaEquiv.symm y := Subsingleton.elim _ _
  exact yonedaEquiv.symm.injective this

/-- The constant terminal diagram. -/
abbrev constTerminal (J : Type u₁) [Category.{v₁} J] : J ⥤ SSet.{w} :=
  (Functor.const J).obj (⊤_ SSet.{w})

lemma holim_constTerminal_kan : KanComplex ((holim J).obj (constTerminal.{w} J)) := by
  have hs : ∀ (m : SimplexCategoryᵒᵖ) (a : J) (k : SimplexCategoryᵒᵖ),
      Subsingleton (((lift (constTerminal.{w} J)).obj a).obj k) := fun m a k =>
    ⟨fun x y => ULift.ext ((subsingleton_terminal_obj.{w} k).elim _ _)⟩
  have pt : ∀ k : SimplexCategoryᵒᵖ, (⊤_ SSet.{w}).obj k := fun k =>
    yonedaEquiv (terminal.from (stdSimplex.obj k.unop))
  refine kanComplex_of_subsingleton _ (fun m => ⟨fun η η' => ?_⟩) (fun m => ⟨?_⟩)
  · exact NatTrans.ext (funext fun a => NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun _ => (hs m a k).elim _ _))
  · exact
      { app := fun a =>
          { app := fun k => TypeCat.ofHom fun _ => ULift.up (pt k)
            naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
              (hs m a _).elim _ _ }
        naturality := fun _ _ _ => NatTrans.ext (funext fun k =>
          ConcreteCategory.hom_ext _ _ fun _ => (hs m _ k).elim _ _) }

open modelCategoryQuillen in
/-- **The homotopy limit of an objectwise Kan diagram is a Kan complex.** -/
theorem holim_kanComplex (F : J ⥤ SSet.{w}) [hF : ∀ a, KanComplex (F.obj a)] :
    KanComplex ((holim J).obj F) := by
  let p : F ⟶ constTerminal.{w} J := { app := fun a => terminal.from (F.obj a) }
  have : ∀ a, Fibration (p.app a) := fun a => (isFibrant_iff (F.obj a)).1 (hF a)
  have h₁ := (HomotopicalAlgebra.fibration_iff _).1 (holim_fibration p)
  have h₂ := (HomotopicalAlgebra.fibration_iff _).1
    ((isFibrant_iff _).1 (holim_constTerminal_kan.{w, v₁, u₁} (J := J)))
  refine (isFibrant_iff _).2 ((HomotopicalAlgebra.fibration_iff _).2 ?_)
  have e : terminal.from ((holim J).obj F) =
      (holim J).map p ≫ terminal.from ((holim J).obj (constTerminal.{w} J)) :=
    terminal.hom_ext _ _
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ h₁ h₂

end Kan

end HoLim

end StableAdams.EtaleHomotopyType

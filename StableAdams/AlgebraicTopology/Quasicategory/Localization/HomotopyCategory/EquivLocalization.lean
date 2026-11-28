module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMap
public import StableAdams.AlgebraicTopology.SimplicialNerve.EdgeClass
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.TriangleUniversePolymorphic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy category of the actual localization `L(C, W) = N_hc Q H(C, W)` is `W⁻¹C`

For a relative category `(C, W)` (`C : Type (max u v)`, `Category.{v}`, `W` multiplicative), `L(C, W) = LL W` is the homotopy coherent nerve of the Kan-replaced hammock category `Q H(C, W)`, a quasicategory. Its
edge-quotient category `h₂ L(C, W)` (`StableAdams.SectionedFibrationClassification.QCat.h2`) is compared with Mathlib's localization:

* `Ev v`: the coherent edge of a vertex `v` of a hom complex of `Q H(C, W)`; `cls_Ev_vcomp` (composition of
  vertices is composition of classes, from the actual strict triangles), `cls_Ev_of_joined` (joined vertices have
  the same class, from the actual triangle of an edge of the hom complex);
* **`Gam W : π₀ H(C, W) ⥤ h₂ L(C, W)`**, `[u] ↦ [E(η u)]` (`η` the actual unit `H ⟶ Q H`); faithful
  (`Gam_faithful`: through the component functor and the `π₀`-injectivity of the weak unit `η`), full
  (`Gam_full`: every edge is `E` of its arrow vertex, which is joined to a unit image), essentially surjective;
* **`lam W := fromLoc ⋙ Gam : W⁻¹C ⥤ h₂ L(C, W)`**, an equivalence (`lam_isEquivalence`), with
  `lam_map_Q`: on `W.Q f` it is the class of `E(η(fw f))`, the class of the actual edge `ℓ f` (`ell_edge`).
-/

open CategoryTheory Opposite Simplicial SimplicialCategory EnrichedCategory

universe v u

noncomputable section

namespace StableAdams.SmashingLocalization.HoLL

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve
  StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap

/-! ### Coherent edges of vertices in a locally Kan simplicial category -/

section Generic

variable {D : Type u} [Category.{u} D] [SimplicialCategory D] [(SimplicialNerve D).Quasicategory]

/-- The coherent edge of a vertex of a hom complex. -/
abbrev Ev {x y : D} (a : (sHom x y : SSet.{u}) _⦋0⦌) : (SimplicialNerve D).Edge (vt x) (vt y) :=
  E ((homEquiv' x y).symm a)

lemma homEquiv'_symm_vcomp {x y z : D} (a : (sHom x y : SSet.{u}) _⦋0⦌) (b : (sHom y z : SSet.{u}) _⦋0⦌) :
    (homEquiv' x z).symm (vcomp a b) = (homEquiv' x y).symm a ≫ (homEquiv' y z).symm b := by
  apply (homEquiv' x z).injective
  rw [Equiv.apply_symm_apply, homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Composition of vertices is composition of classes.** -/
theorem cls_Ev_vcomp {x y z : D} (a : (sHom x y : SSet.{u}) _⦋0⦌) (b : (sHom y z : SSet.{u}) _⦋0⦌) :
    StableAdams.SectionedFibrationClassification.QCat.cls (Ev (vcomp a b)) = StableAdams.SectionedFibrationClassification.QCat.cls (Ev a) ≫ StableAdams.SectionedFibrationClassification.QCat.cls (Ev b) := by
  rw [Ev, homEquiv'_symm_vcomp]
  exact ((StableAdams.SectionedFibrationClassification.QCat.tri_iff _ _ _).1 (tri_of_comp _ _)).symm

theorem cls_Ev_vid (x : D) : StableAdams.SectionedFibrationClassification.QCat.cls (Ev (vid x)) = 𝟙 _ := by
  have h : (homEquiv' x x).symm (vid x) = 𝟙 x := by
    rw [Equiv.symm_apply_eq, homEquiv'_id]
  rw [Ev, h, E_id]
  rfl

/-- **Joined vertices have the same class.** -/
theorem cls_Ev_of_joined {x y : D} {a b : (sHom x y : SSet.{u}) _⦋0⦌} (h : Joined a b) :
    StableAdams.SectionedFibrationClassification.QCat.cls (Ev a) = StableAdams.SectionedFibrationClassification.QCat.cls (Ev b) := by
  obtain ⟨e, he1, he0⟩ := h
  have h0 : (sHom x y : SSet.{u}).δ 0 e = homEquiv' x y ((homEquiv' x y).symm b ≫ 𝟙 y) := by
    rw [Category.comp_id, Equiv.apply_symm_apply, he0]
  have h1 : (sHom x y : SSet.{u}).δ 1 e = homEquiv' x y ((homEquiv' x y).symm a) := by
    rw [Equiv.apply_symm_apply, he1]
  have T := tri_of_edge _ _ e h0 _ h1
  have := (StableAdams.SectionedFibrationClassification.QCat.tri_iff _ _ _).1 T
  rw [E_id, StableAdams.SectionedFibrationClassification.QCat.cls_id, Category.comp_id] at this
  exact this.symm

end Generic

/-! ### The functor `π₀ H(C, W) ⥤ h₂ L(C, W)` -/

variable {C : Type (max u v)} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

/-- The actual unit image of a hammock vertex. -/
abbrev eta {X Y : HCat W} (w : X ⟶ Y) :
    (sHom ((unit (HCat W)).obj X) ((unit (HCat W)).obj Y) : SSet.{max u v}) _⦋0⦌ :=
  ((unit (HCat W)).map X Y).app (op ⦋0⦌) w

/-- On hammock vertices: `w ↦ [E(η w)]`. -/
def Gam0 : HCat W ⥤ StableAdams.SectionedFibrationClassification.QCat.h2 (LL W) where
  obj X := SSet.Truncated.HomotopyCategory₂.mk (vt ((unit (HCat W)).obj X))
  map w := StableAdams.SectionedFibrationClassification.QCat.cls (Ev (eta W w))
  map_id X := by
    change StableAdams.SectionedFibrationClassification.QCat.cls (Ev (((unit (HCat W)).map X X).app (op ⦋0⦌) (vid X))) = _
    rw [StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocEq.ef_vid]
    exact cls_Ev_vid _
  map_comp {X Y Z} w w' := by
    change StableAdams.SectionedFibrationClassification.QCat.cls (Ev (((unit (HCat W)).map X Z).app (op ⦋0⦌) (vcomp w w'))) = _
    have h := StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocEq.ef_vcomp (unit (HCat W)) (a := X) (b := Y) (c := Z) w w'
    refine (congrArg (fun t => StableAdams.SectionedFibrationClassification.QCat.cls (Ev t)) h).trans ?_
    exact cls_Ev_vcomp _ _

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
/-- An edge of the hammock complex gives the hammock edge relation. -/
lemma edgeRel_of_edge {X Y : HCat W} {u u' : X ⟶ Y}
    (e : (sHom X Y : SSet.{max u v}).Edge (u : (sHom X Y : SSet.{max u v}) _⦋0⦌) u') :
    edgeRel W (X := X) (Y := Y) u u' :=
  ⟨e.edge, e.src_eq, e.tgt_eq⟩

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
lemma pi0Rel_iff_mk {X Y : HCat W} (u u' : X ⟶ Y) :
    pi0Rel W u u' ↔ SSet.π₀.mk (X := (sHom X Y : SSet.{max u v})) u = SSet.π₀.mk (X := (sHom X Y : SSet.{max u v})) u' := by
  refine Iff.trans ?_ (SSet.π₀.mk_eq_mk_iff _ _).symm
  constructor
  · intro h
    exact eqvGen_map id (fun a b ⟨E, h1, h0⟩ => ⟨SSet.Edge.mk (X := (sHom X Y : SSet.{max u v})) E h1 h0⟩) h
  · intro h
    exact eqvGen_map id (fun a b ⟨e⟩ => edgeRel_of_edge W e) h

lemma Gam0_map_eq_of_edgeRel {X Y : HCat W} {u u' : X ⟶ Y}
    (h : StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0.edgeRel W (X := X) (Y := Y) u u') : (Gam0 W).map u = (Gam0 W).map u' := by
  obtain ⟨E, h1, h0⟩ := h
  have hj : Joined (K := (sHom X Y : SSet.{max u v})) u u' := ⟨E, h1, h0⟩
  exact cls_Ev_of_joined (hj.map ((unit (HCat W)).map X Y))

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
/-- **The functor `π₀ H(C, W) ⥤ h₂ L(C, W)`**, `[u] ↦ [E(η u)]`. -/
def Gam : Pi0 W ⥤ StableAdams.SectionedFibrationClassification.QCat.h2 (LL W) :=
  CategoryTheory.Quotient.lift (pi0Rel W) (Gam0 W) fun X Y u u' h => by
    induction h with
    | rel _ _ h => exact Gam0_map_eq_of_edgeRel W h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
lemma Gam_map_cls {X Y : HCat W} (u : X ⟶ Y) : (Gam W).map (cls u) = StableAdams.SectionedFibrationClassification.QCat.cls (Ev (eta W u)) := rfl

/-! ### Faithfulness -/

section Faithful

open StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face

variable {D : Type u} [Category.{u} D] [SimplicialCategory D] [(SimplicialNerve D).Quasicategory]

/-- The arrow vertex of `Ev a` is `a`. -/
lemma av_Ev {x y : D} (a : (sHom x y : SSet.{u}) _⦋0⦌) : av (Ev a).edge = a :=
  (nTC_vertex ((homEquiv' x y).symm a)).trans (Equiv.apply_symm_apply _ _)

/-- **The component class of `Ev a` is the component of `a`.** -/
lemma edgeCls_Ev {x y : D} (a : (sHom x y : SSet.{u}) _⦋0⦌) : edgeCls (Ev a) = mk0 a := by
  refine eq_of_heq ((edgeCls_heq _).trans ?_)
  change HEq (mk0 (av (Ev a).edge)) (mk0 a)
  rw [av_Ev]
  exact HEq.rfl

end Faithful

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass in
/-- **`Gam` is faithful.** -/
theorem Gam_faithful : (Gam W).Faithful where
  map_injective {A B} φ ψ h := by
    obtain ⟨X⟩ := A
    obtain ⟨Y⟩ := B
    obtain ⟨u, rfl⟩ := (CategoryTheory.Quotient.functor (pi0Rel W)).map_surjective φ
    obtain ⟨u', rfl⟩ := (CategoryTheory.Quotient.functor (pi0Rel W)).map_surjective ψ
    have h' : StableAdams.SectionedFibrationClassification.QCat.cls (Ev (eta W u)) = StableAdams.SectionedFibrationClassification.QCat.cls (Ev (eta W u')) := h
    have h2 : edgeCls (Ev (eta W u)) = edgeCls (Ev (eta W u')) := congrArg (phi (QCat (HCat W))).map h'
    rw [edgeCls_Ev, edgeCls_Ev] at h2
    have h3 : SSet.mapπ₀ ((unit (HCat W)).map X Y) (SSet.π₀.mk (X := (sHom X Y : SSet.{max u v})) u) =
        SSet.mapπ₀ ((unit (HCat W)).map X Y) (SSet.π₀.mk (X := (sHom X Y : SSet.{max u v})) u') := h2
    have h4 := (unit_weak (C := HCat W) X Y).bijective_mapπ₀.1 h3
    exact CategoryTheory.Quotient.sound _ ((pi0Rel_iff_mk W u u').2 h4)

/-! ### Fullness -/

section Full

variable {D : Type u} [Category.{u} D] [SimplicialCategory D] [(SimplicialNerve D).Quasicategory]

lemma ob_vt (P : D) : StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.ob (O := D) (vt P) = P := rfl

/-- **Every edge between coherent vertices is the coherent edge of a vertex.** -/
theorem exists_Ev_eq {P R : D} (G : (SimplicialNerve D).Edge (vt P) (vt R)) :
    ∃ a : (sHom P R : SSet.{u}) _⦋0⦌, Ev a = G := by
  have hs : (G.edge : EnrichedFunctor SSet.{u} (StableAdams.SectionedFibrationClassification.Binerve.T.{u} 1) D).obj
      StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face.s0 = P := congrArg (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.ob (O := D)) G.src_eq
  have ht : (G.edge : EnrichedFunctor SSet.{u} (StableAdams.SectionedFibrationClassification.Binerve.T.{u} 1) D).obj
      StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face.s1 = R := congrArg (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.ob (O := D)) G.tgt_eq
  let a : (sHom P R : SSet.{u}) _⦋0⦌ := cast (by rw [hs, ht]) (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face.av (O := D) G.edge)
  refine ⟨a, ?_⟩
  apply SSet.Edge.ext
  refine StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.nhc1_ext' (O := D) _ _ ?_ ?_
  · funext t
    obtain ⟨⟨i, hi⟩⟩ := t
    match i, hi with
    | 0, _ =>
      exact (congrArg (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.ob (O := D)) (Ev a).src_eq).trans
        (congrArg (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.ob (O := D)) G.src_eq).symm
    | 1, _ =>
      exact (congrArg (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.ob (O := D)) (Ev a).tgt_eq).trans
        (congrArg (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass.ob (O := D)) G.tgt_eq).symm
  · change HEq (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face.av (O := D) (Ev a).edge) (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face.av (O := D) G.edge)
    rw [av_Ev]
    exact cast_heq _ _

end Full

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
/-- **`Gam` is full.** -/
theorem Gam_full : (Gam W).Full where
  map_surjective {A B} φ := by
    obtain ⟨X⟩ := A
    obtain ⟨Y⟩ := B
    obtain ⟨G, rfl⟩ := StableAdams.SectionedFibrationClassification.QCat.cls_surjective φ
    obtain ⟨a, rfl⟩ := exists_Ev_eq G
    obtain ⟨c, hc⟩ := (unit_weak (C := HCat W) X Y).bijective_mapπ₀.2 (SSet.π₀.mk a)
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨(CategoryTheory.Quotient.functor (pi0Rel W)).map u, ?_⟩
    change StableAdams.SectionedFibrationClassification.QCat.cls (Ev (eta W u)) = _
    exact cls_Ev_of_joined (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition.kan_joined_of_pi0 hc)

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
/-- **`Gam` is essentially surjective**: every vertex of `L(C, W)` is the coherent vertex of its object. -/
theorem Gam_essSurj : (Gam W).EssSurj where
  mem_essImage Y := by
    obtain ⟨x⟩ := Y
    refine ⟨⟨(StableAdams.SectionedFibrationClassification.CoherentMapRes.vo (O := QCat (HCat W)) x : HCat W)⟩, ⟨eqToIso ?_⟩⟩
    exact congrArg (fun y => (SSet.Truncated.HomotopyCategory₂.mk y : StableAdams.SectionedFibrationClassification.QCat.h2 (LL W)))
      (StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition.vt_vo x)

instance : (Gam W).Faithful := Gam_faithful W
instance : (Gam W).Full := Gam_full W
instance : (Gam W).EssSurj := Gam_essSurj W
instance : (Gam W).IsEquivalence := { }

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
/-- `π₀ H(C, W) ≌ W⁻¹C` (inverse isomorphisms of categories). -/
def pi0LocEquiv : Pi0 W ≌ W.Localization :=
  CategoryTheory.Equivalence.mk (toLoc W) (fromLoc W)
    (eqToIso (toLoc_fromLoc (W := W)).symm) (eqToIso (fromLoc_toLoc (W := W)))

/-- **The comparison `λ : W⁻¹C ⥤ h₂ L(C, W)`.** -/
def lam : W.Localization ⥤ StableAdams.SectionedFibrationClassification.QCat.h2 (LL W) := StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0.fromLoc W ⋙ Gam W

instance : (StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0.fromLoc W).IsEquivalence :=
  (pi0LocEquiv W).isEquivalence_inverse

/-- **`λ` is an equivalence: `h₂ L(C, W) ≃ W⁻¹C`.** -/
instance lam_isEquivalence : (lam W).IsEquivalence := by
  unfold lam; infer_instance

/-- The equivalence `W⁻¹C ≌ h₂ L(C, W)`. -/
def lamEquiv : W.Localization ≌ StableAdams.SectionedFibrationClassification.QCat.h2 (LL W) := (lam W).asEquivalence

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 in
/-- **`λ` on `W.Q f` is the class of the actual edge `ℓ f`**: of an edge whose `1`-simplex is that of
`(nerve.edgeMk f).map (ell W)`. -/
theorem lam_map_Q {X Y : C} (f : X ⟶ Y) :
    (lam W).map (W.Q.map f) = StableAdams.SectionedFibrationClassification.QCat.cls (Ev (qv (W := W) f)) ∧
      (Ev (qv (W := W) f)).edge = ((nerve.edgeMk f).map (ell W)).edge := by
  refine ⟨?_, (ell_edge f).symm⟩
  change (Gam W).map ((fromLoc W).map (W.Q.map f)) = _
  rw [fromLoc_Q_map]
  rfl

theorem lam_obj_Q (X : C) :
    (lam W).obj (W.Q.obj X) = SSet.Truncated.HomotopyCategory₂.mk (ellv W X) := by
  rw [ellv_eq_vt]
  rfl

end StableAdams.SmashingLocalization.HoLL

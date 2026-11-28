module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FilteredColimit
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Map
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized homotopy groups of Kan complexes and sequential colimits

For a pointed simplicial set `K` with Kan underlying simplicial set, the comparison
`Ψ_K : π_r(K, *) → π_r(|K|, *)` (simplicial to cubical groups of the Mathlib realization) is the
Milnor unit `K → Sing |K|` followed by the singular–cubical comparison; it is bijective and natural
in pointed maps (`psi_bijective`, `psi_natural`). Through it, the simplicial filtered-colimit
theorem (`KanCx.isColimit_πCocone`) gives the cubical statements for a sequential colimit of
pointed simplicial sets with Kan values (`exists_stage_rep`, `exists_stage_eq`): every class of
`π_r |colim D|` comes from a stage, and two classes at a stage with equal images are equal at a
later stage. No injectivity of the transition maps is assumed.
-/

open CategoryTheory Limits Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

open RealizationPiZero PtSSet PtTop Spectrum KanCx SingularCube PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

/-! ### Pointed realization and induced maps on homotopy groups -/

/-- The basepoint vertex of a pointed simplicial set. -/
abbrev pt0 (K : PtSSet.{u}) : (toSSet.obj K) _⦋0⦌ := (K.obj (op ⦋0⦌)).point

/-- The pointed realization `(|K|, *)`. -/
noncomputable abbrev rp (K : PtSSet.{u}) : PtTop.{u} := ⟨SSet.toTop.obj (toSSet.obj K), realBase K⟩

/-- The realization of a pointed map. -/
noncomputable def rmap {K L : PtSSet.{u}} (f : K ⟶ L) : rp K ⟶ rp L where
  f := (SSet.toTop.map (toSSet.map f)).hom
  map_pt := realBase_naturality f

lemma rmap_comp {K L M : PtSSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    rmap (f ≫ g) = rmap f ≫ rmap g := by
  apply PtTop.hom_ext
  change (SSet.toTop.map (toSSet.map (f ≫ g))).hom = _
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- `π_r` of a pointed space. -/
abbrev hπ (r : ℕ) (W : PtTop.{u}) : Type u := HomotopyGroup (Fin r) W.X W.pt

/-- The induced map on `π_r`. -/
def hπMap (r : ℕ) {W W' : PtTop.{u}} (g : W ⟶ W') : hπ r W → hπ r W' := hgMap g.f g.map_pt

lemma hπMap_comp (r : ℕ) {W W' W'' : PtTop.{u}} (g : W ⟶ W') (h : W' ⟶ W'') (a : hπ r W) :
    hπMap r (g ≫ h) a = hπMap r h (hπMap r g a) := by
  induction a using Quotient.inductionOn with | h p => rfl

lemma hπMap_id (r : ℕ) (W : PtTop.{u}) (a : hπ r W) : hπMap r (𝟙 W) a = a := by
  induction a using Quotient.inductionOn with | h p => rfl

lemma hπMap_congr (r : ℕ) {W W' : PtTop.{u}} {g g' : W ⟶ W'} (h : g = g') (a : hπ r W) :
    hπMap r g a = hπMap r g' a := by subst h; rfl

lemma hgMap_congr_fun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*}
    {x : X} {y : Y} {g g' : C(X, Y)} (h : g = g') (hg : g x = y) (hg' : g' x = y)
    (a : HomotopyGroup N X x) : hgMap g hg a = hgMap g' hg' a := by subst h; rfl

lemma hgMap_comp' {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {N : Type*} {x : X} {y : Y} {z : Z} (f : C(X, Y)) (g : C(Y, Z)) (hf : f x = y) (hg : g y = z)
    (a : HomotopyGroup N X x) :
    hgMap g hg (hgMap f hf a) = hgMap (g.comp f) (by simp [hf, hg]) a := by
  induction a using Quotient.inductionOn with | h p => rfl

/-! ### The pointed unit and the simplicial–cubical comparison -/

/-- The pointed unit `K → Sing |K|`. -/
noncomputable def uK (K : PtSSet.{u}) : K ⟶ sing (rp K) := TwoSidedNerveBarComparison.unitK K

lemma toSSet_map_uK (K : PtSSet.{u}) : toSSet.map (uK K) = sSetTopAdj.unit.app (toSSet.obj K) :=
  rfl

lemma uK_pt0 (K : PtSSet.{u}) : (toSSet.map (uK K)).app _ (pt0 K) = y0 (realBase K) :=
  ((uK K).app (op ⦋0⦌)).map_point

instance kanComplex_sing (W : PtTop.{u}) : SSet.KanComplex (toSSet.obj (sing W)) :=
  inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj W.X))

variable (r : ℕ)

/-- The realization unit, with target written as `Sing (rp K).X`. -/
noncomputable def unitT (K : PtSSet.{u}) : toSSet.obj K ⟶ TopCat.toSSet.obj (rp K).X :=
  sSetTopAdj.unit.app (toSSet.obj K)

lemma unit_pt0 (K : PtSSet.{u}) :
    (unitT K).app _ (pt0 K) = y0 (T := (rp K).X) (rp K).pt :=
  ((uK K).app (op ⦋0⦌)).map_point

lemma unitT_naturality {K L : PtSSet.{u}} (f : K ⟶ L) :
    toSSet.map f ≫ unitT L = unitT K ≫ TopCat.toSSet.map (TopCat.ofHom (rmap f).f) :=
  sSetTopAdj.unit.naturality (toSSet.map f)

/-- **The comparison** `Ψ_K : π_r(K, *) → π_r(|K|, *)`. -/
noncomputable def psi (K : PtSSet.{u}) [SSet.KanComplex (toSSet.obj K)] :
    π (toSSet.obj K) r (pt0 K) → hπ r (rp K) :=
  fun a => singularCubicalEquiv (T := (rp K).X)
    (mapπ (unitT K) (unit_pt0 K) a)

theorem psi_bijective (K : PtSSet.{u}) [SSet.KanComplex (toSSet.obj K)] :
    Function.Bijective (psi r K) := by
  refine singularCubicalEquiv.bijective.comp ?_
  have h := KanQuillen.Milnor.bijective_mapπ_unit r (toSSet.obj K) (pt0 K)
  exact (PuncturedCellRetraction.bijective_mapπ_iff_of_eq' _ _ _).1 h

lemma singularCubicalEquiv_natural' {T T' : TopCat.{u}} (f : T ⟶ T') {t : T} {t' : T'}
    (h : f t = t') (h' : (TopCat.toSSet.map f).app _ (y0 t) = y0 t')
    (a : π (TopCat.toSSet.obj T) r (y0 t)) :
    singularCubicalEquiv (mapπ (TopCat.toSSet.map f) h' a) =
      hgMap f.hom h (singularCubicalEquiv a) := by
  subst h
  rw [singularCubicalEquiv_naturality]
  induction (singularCubicalEquiv a) using Quotient.inductionOn with | h p => rfl

lemma mapπ_congr {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] {x : X _⦋0⦌}
    {y : Y _⦋0⦌} {f g : X ⟶ Y} (hfg : f = g) (hf : f.app _ x = y) (hg : g.app _ x = y)
    (a : π X r x) : mapπ f hf a = mapπ g hg a := by subst hfg; rfl

lemma pt0_naturality {K L : PtSSet.{u}} (f : K ⟶ L) : (toSSet.map f).app _ (pt0 K) = pt0 L :=
  (f.app (op ⦋0⦌)).map_point

/-- **Naturality of `Ψ`.** -/
theorem psi_natural {K L : PtSSet.{u}} [SSet.KanComplex (toSSet.obj K)]
    [SSet.KanComplex (toSSet.obj L)] (f : K ⟶ L) (a : π (toSSet.obj K) r (pt0 K)) :
    psi r L (mapπ (toSSet.map f) (pt0_naturality f) a) = hπMap r (rmap f) (psi r K a) := by
  unfold psi
  rw [mapπ_comp]
  rw [mapπ_congr r (unitT_naturality f) _ (by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, unit_pt0]
    exact congrArg y0 (realBase_naturality f)), ← mapπ_comp (unitT K)
    (TopCat.toSSet.map (TopCat.ofHom (rmap f).f)) (unit_pt0 K)
    (congrArg y0 (realBase_naturality f))]
  exact singularCubicalEquiv_natural' r _ (realBase_naturality f) _ _

/-! ### Sequential colimits -/

section Colim

variable (D : ℕ ⥤ PtSSet.{u}) [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))]

instance kanComplex_colim : SSet.KanComplex (toSSet.obj (colimit D)) :=
  kanComplex_of_isColimit (G := D ⋙ toSSet) (fun i => inferInstanceAs
    (SSet.KanComplex (toSSet.obj (D.obj i))))
    (isColimitOfPreserves toSSet (colimit.isColimit D))

/-- The down functor `ULift ℕ ⥤ ℕ` (the filtered-colimit theorem is stated for index categories
in the universe of the simplicial sets). -/
abbrev downF : ULift.{u} ℕ ⥤ ℕ := (show Monotone (ULift.down : ULift.{u} ℕ → ℕ) from
  fun _ _ h => h).functor

instance : (downF.{u}).Final := by
  rw [Monotone.final_functor_iff]
  exact fun j => ⟨⟨j⟩, le_refl j⟩

/-- The reindexed diagram of underlying simplicial sets. -/
abbrev DU : ULift.{u} ℕ ⥤ SSet.{u} := downF ⋙ D ⋙ toSSet

instance (j : ULift.{u} ℕ) : SSet.KanComplex ((DU D).obj j) :=
  inferInstanceAs (SSet.KanComplex (toSSet.obj (D.obj j.down)))

omit [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))] in
lemma hx : ∀ ⦃j k : ULift.{u} ℕ⦄ (u : j ⟶ k),
    ((DU D).map u).app _ (pt0 (D.obj j.down)) = pt0 (D.obj k.down) :=
  fun _ _ u => pt0_naturality (D.map (downF.map u))

/-- The comparison `colim (toSSet ∘ D ∘ down) → toSSet (colim D)`. -/
noncomputable abbrev post : colimit (DU D) ⟶ toSSet.obj (colimit D) :=
  colimit.pre (D ⋙ toSSet) downF ≫ colimit.post D toSSet

instance : IsIso (post D) := by
  have : IsIso (colimit.pre (D ⋙ toSSet) (downF.{u})) := Functor.Final.colimit_pre_isIso _
  infer_instance

omit [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))] in
lemma ι_post (j : ULift.{u} ℕ) :
    colimit.ι (DU D) j ≫ post D = toSSet.map (colimit.ι D j.down) := by
  rw [colimit.ι_pre_assoc]
  exact colimit.ι_post D toSSet j.down

omit [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))] in
lemma post_xInf :
    (post D).app _ (xInf (DU D) (fun j => pt0 (D.obj j.down))) = pt0 (colimit D) := by
  unfold xInf
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ι_post]
  exact pt0_naturality _

lemma mapπ_post_bijective :
    haveI := kanComplex_colim D
    Function.Bijective (mapπ (n := r) (post D) (post_xInf D)) := by
  haveI := kanComplex_colim D
  have hb : ((inv (post D)).app _ (pt0 (colimit D))) = xInf (DU D) (fun j => pt0 (D.obj j.down)) := by
    rw [← post_xInf D, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id]; rfl
  have hl : ∀ c, mapπ (inv (post D)) hb (mapπ (n := r) (post D) (post_xInf D) c) = c := by
    intro c
    rw [mapπ_comp, mapπ_congr r (IsIso.hom_inv_id (post D)) _ rfl, mapπ_id]
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · have := congrArg (mapπ (inv (post D)) hb) h
    rwa [hl, hl] at this
  · refine ⟨mapπ (inv (post D)) hb a, ?_⟩
    rw [mapπ_comp, mapπ_congr r (IsIso.inv_hom_id (post D)) _ rfl, mapπ_id]

/-- **Simplicial stage representatives**. -/
theorem simp_exists_stage_rep (a : π (toSSet.obj (colimit D)) r (pt0 (colimit D))) :
    haveI := kanComplex_colim D
    ∃ (j : ℕ) (b : π (toSSet.obj (D.obj j)) r (pt0 (D.obj j))),
      mapπ (toSSet.map (colimit.ι D j)) (pt0_naturality _) b = a := by
  haveI := kanComplex_colim D
  obtain ⟨a', rfl⟩ := (mapπ_post_bijective r D).2 a
  obtain ⟨j, b, hb'⟩ := Types.jointly_surjective_of_isColimit
    (isColimit_πCocone (DU D) (fun j => pt0 (D.obj j.down)) (hx D) r) a'
  let b0 : π (toSSet.obj (D.obj j.down)) r (pt0 (D.obj j.down)) := b
  refine ⟨j.down, b0, ?_⟩
  rw [← hb']
  change _ = mapπ (post D) _ (mapπ (colimit.ι (DU D) j) _ b0)
  rw [mapπ_comp]
  exact mapπ_congr r (ι_post D j).symm _ _ b0

/-- **Simplicial later-stage equality**. -/
theorem simp_exists_stage_eq {j : ℕ} (b b' : π (toSSet.obj (D.obj j)) r (pt0 (D.obj j)))
    (h : haveI := kanComplex_colim D
      mapπ (toSSet.map (colimit.ι D j)) (pt0_naturality _) b =
        mapπ (toSSet.map (colimit.ι D j)) (pt0_naturality _) b') :
    ∃ (k : ℕ) (hjk : j ≤ k), mapπ (toSSet.map (D.map (homOfLE hjk))) (pt0_naturality _) b =
      mapπ (toSSet.map (D.map (homOfLE hjk))) (pt0_naturality _) b' := by
  haveI := kanComplex_colim D
  have e : ∀ c : π (toSSet.obj (D.obj j)) r (pt0 (D.obj j)),
      mapπ (toSSet.map (colimit.ι D j)) (pt0_naturality _) c =
        mapπ (post D) (post_xInf D) (mapπ (colimit.ι (DU D) (ULift.up j))
          (ι_x_eq (DU D) (fun j => pt0 (D.obj j.down)) (hx D) _) c) := by
    intro c
    rw [mapπ_comp]
    exact mapπ_congr r (ι_post D (ULift.up j)).symm _ _ c
  rw [e, e] at h
  have h2 := (mapπ_post_bijective r D).1 h
  obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimit_πCocone (DU D) (fun j => pt0 (D.obj j.down)) (hx D) r) b b').1 h2
  exact ⟨k.down, (leOfHom u : (ULift.up j : ULift.{u} ℕ) ≤ k), hu⟩

/-- **Cubical stage representatives** for `π_r |colim D|`. -/
theorem exists_stage_rep (y : hπ r (rp (colimit D))) :
    ∃ (j : ℕ) (z : hπ r (rp (D.obj j))), hπMap r (rmap (colimit.ι D j)) z = y := by
  haveI := kanComplex_colim D
  obtain ⟨a, rfl⟩ := (psi_bijective r (colimit D)).2 y
  obtain ⟨j, b, rfl⟩ := simp_exists_stage_rep r D a
  exact ⟨j, psi r _ b, (psi_natural r _ b).symm⟩

/-- **Cubical later-stage equality** for `π_r |colim D|`. -/
theorem exists_stage_eq {j : ℕ} (z z' : hπ r (rp (D.obj j)))
    (h : hπMap r (rmap (colimit.ι D j)) z = hπMap r (rmap (colimit.ι D j)) z') :
    ∃ (k : ℕ) (hjk : j ≤ k), hπMap r (rmap (D.map (homOfLE hjk))) z =
      hπMap r (rmap (D.map (homOfLE hjk))) z' := by
  haveI := kanComplex_colim D
  obtain ⟨b, rfl⟩ := (psi_bijective r (D.obj j)).2 z
  obtain ⟨b', rfl⟩ := (psi_bijective r (D.obj j)).2 z'
  rw [← psi_natural, ← psi_natural] at h
  obtain ⟨k, hjk, hk⟩ := simp_exists_stage_eq r D b b' ((psi_bijective r _).1 h)
  refine ⟨k, hjk, ?_⟩
  rw [← psi_natural, ← psi_natural, hk]

end Colim

end StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import Mathlib.Algebra.Category.Grp.Colimits
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable homotopy groups of sequential colimits of level-monic diagrams

* the filtered-realization lemmas `realized_colimit_w`, `compact_factor_stage`,
  `compact_factor_stage_from`, `loop_factor_stage`, `loop_homotopy_descends`, `homotopyGroup_factor_stage`,
  `homotopyGroup_eq_eventually`;
* **`factor_stage`**, **`eq_eventually`**: the same for an arbitrary colimit cocone and arbitrary target basepoints;
* for a diagram `D : ℕ ⥤ Spectrum` with level-monic transitions and a colimit cocone `c`:
  **`stable_surj`** (every class of `π_q(c.pt)` comes from a stage) and **`stable_eventually`** (classes of a stage
  with equal images in `π_q(c.pt)` agree at a later stage): `π_q` of the colimit is the colimit of the `π_q`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped Topology.Homotopy unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.SeqColimPi

section Port

set_option linter.unusedSectionVars false

universe u v

variable {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ SSet.{u})

theorem realized_colimit_w {j k : J} (a : j ⟶ k) (z : |F.obj j|) :
    SSet.toTop.map (colimit.ι F k) (SSet.toTop.map (F.map a) z) =
      SSet.toTop.map (colimit.ι F j) z := by
  have h := congrArg (fun m ↦ SSet.toTop.map m z) (colimit.w F a)
  simpa only [Functor.map_comp, TopCat.comp_app] using h

theorem compact_factor_stage {T : Type v} [TopologicalSpace T] [CompactSpace T]
    (f : C(T, |colimit F|)) :
    ∃ (j : J) (g : C(T, |F.obj j|)),
      ∀ t, SSet.toTop.map (colimit.ι F j) (g t) = f t := by
  obtain ⟨A, hA, g, hg⟩ := CompactFactor.compact_factor f
  obtain ⟨j, a, ha⟩ := KanCx.exists_factor F (A : SSet.{u}) A.ι
  refine ⟨j, (SSet.toTop.map a).hom.comp g, fun t ↦ ?_⟩
  change SSet.toTop.map (colimit.ι F j) (SSet.toTop.map a (g t)) = f t
  rw [← hg t, ← ha, Functor.map_comp]
  rfl

theorem compact_factor_stage_from (j₀ : J)
    {T : Type v} [TopologicalSpace T] [CompactSpace T] (f : C(T, |colimit F|)) :
    ∃ (j : J) (_ : j₀ ⟶ j) (g : C(T, |F.obj j|)),
      ∀ t, SSet.toTop.map (colimit.ι F j) (g t) = f t := by
  obtain ⟨j, g, hg⟩ := compact_factor_stage F f
  obtain ⟨k, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs j₀ j
  refine ⟨k, a, (SSet.toTop.map (F.map b)).hom.comp g, fun t ↦ ?_⟩
  change SSet.toTop.map (colimit.ι F k) (SSet.toTop.map (F.map b) (g t)) = f t
  have h := congrArg (fun m ↦ SSet.toTop.map m (g t)) (colimit.w F b)
  simpa only [Functor.map_comp, TopCat.comp_app] using h.trans (hg t)

theorem loop_factor_stage (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    (p : Ω^ N (|colimit F|) (SSet.toTop.map (colimit.ι F j₀) x₀)) :
    ∃ (j : J) (a : j₀ ⟶ j)
      (q : Ω^ N (|F.obj j|) (SSet.toTop.map (F.map a) x₀)),
      ∀ t, SSet.toTop.map (colimit.ι F j) (q t) = p t := by
  obtain ⟨j, a, g, hg⟩ := compact_factor_stage_from F j₀ p.1
  have := PuncturedCellRetraction.mono_colimit_ι F hF j
  have hi := (ClosedMono.isClosedEmbedding_toTop_map (colimit.ι F j)).injective
  refine ⟨j, a, ⟨g, fun t ht ↦ ?_⟩, hg⟩
  apply hi
  rw [hg t, p.2 t ht]
  have h := congrArg (fun m ↦ SSet.toTop.map m x₀) (colimit.w F a)
  simpa only [Functor.map_comp, TopCat.comp_app] using h.symm

theorem loop_homotopy_descends
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    {p q : Ω^ N (|F.obj j₀|) x₀}
    (h : GenLoop.Homotopic
      (basedLoopMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl p)
      (basedLoopMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl q)) :
    ∃ (j : J) (a : j₀ ⟶ j), GenLoop.Homotopic
      (basedLoopMap (SSet.toTop.map (F.map a)).hom rfl p)
      (basedLoopMap (SSet.toTop.map (F.map a)).hom rfl q) := by
  obtain ⟨H⟩ := h
  obtain ⟨j, a, g, hg⟩ := compact_factor_stage_from F j₀ H.toContinuousMap
  have := PuncturedCellRetraction.mono_colimit_ι F hF j
  have hi := (ClosedMono.isClosedEmbedding_toTop_map (colimit.ι F j)).injective
  have hw (z : |F.obj j₀|) :
      SSet.toTop.map (colimit.ι F j) (SSet.toTop.map (F.map a) z) =
        SSet.toTop.map (colimit.ι F j₀) z := by
    have h := congrArg (fun m ↦ SSet.toTop.map m z) (colimit.w F a)
    simpa only [Functor.map_comp, TopCat.comp_app] using h
  refine ⟨j, a, ⟨{
    toFun := g
    continuous_toFun := g.continuous
    map_zero_left := fun t ↦ ?_
    map_one_left := fun t ↦ ?_
    prop' := fun s t ht ↦ ?_ }⟩⟩
  · apply hi
    exact (hg (0, t)).trans ((H.map_zero_left t).trans (hw (p t)).symm)
  · apply hi
    exact (hg (1, t)).trans ((H.map_one_left t).trans (hw (q t)).symm)
  · apply hi
    exact (hg (s, t)).trans ((H.prop' s t ht).trans (hw (p t)).symm)

theorem homotopyGroup_factor_stage
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    (p : HomotopyGroup N (|colimit F|) (SSet.toTop.map (colimit.ι F j₀) x₀)) :
    ∃ (j : J) (a : j₀ ⟶ j)
      (q : HomotopyGroup N (|F.obj j|) (SSet.toTop.map (F.map a) x₀)),
      basedHomotopyGroupMap (SSet.toTop.map (colimit.ι F j)).hom
        (realized_colimit_w F a x₀) q = p := by
  induction p using Quotient.inductionOn with | h p => ?_
  obtain ⟨j, a, q, hq⟩ := loop_factor_stage F hF j₀ x₀ p
  refine ⟨j, a, Quotient.mk _ q, ?_⟩
  change Quotient.mk _ (basedLoopMap _ _ q) = Quotient.mk _ p
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  exact ContinuousMap.ext hq

theorem homotopyGroup_eq_eventually
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    {p q : HomotopyGroup N (|F.obj j₀|) x₀}
    (h : basedHomotopyGroupMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl p =
      basedHomotopyGroupMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl q) :
    ∃ (j : J) (a : j₀ ⟶ j),
      basedHomotopyGroupMap (SSet.toTop.map (F.map a)).hom rfl p =
        basedHomotopyGroupMap (SSet.toTop.map (F.map a)).hom rfl q := by
  induction p using Quotient.inductionOn with | h p => ?_
  induction q using Quotient.inductionOn with | h q => ?_
  obtain ⟨j, a, ha⟩ := loop_homotopy_descends F hF j₀ x₀ (Quotient.exact h)
  exact ⟨j, a, Quotient.sound ha⟩


end Port

/-! ### Arbitrary colimit cocones and target basepoints -/

section Space

variable {F : ℕ ⥤ SSet.{0}} (hF : ∀ ⦃i j : ℕ⦄ (f : i ⟶ j), Mono (F.map f)) {c : Cocone F} (hc : IsColimit c)

omit hF in
theorem real_w {j k : ℕ} (a : j ⟶ k) (z : |F.obj j|) :
    SSet.toTop.map (c.ι.app k) (SSet.toTop.map (F.map a) z) = SSet.toTop.map (c.ι.app j) z := by
  have h := congrArg (fun m ↦ SSet.toTop.map m z) (c.w a)
  simp only [Functor.map_comp, TopCat.comp_app] at h
  exact h

include hc in
omit hF in
theorem real_inv (j : ℕ) (z : |F.obj j|) :
    SSet.toTop.map ((colimit.isColimit F).coconePointUniqueUpToIso hc).inv (SSet.toTop.map (c.ι.app j) z) =
      SSet.toTop.map (colimit.ι F j) z := by
  have := congrArg (fun m => SSet.toTop.map m z)
    ((colimit.isColimit F).comp_coconePointUniqueUpToIso_inv hc j)
  simp only [Functor.map_comp, TopCat.comp_app] at this
  exact this

include hc in
omit hF in
theorem real_hom (j : ℕ) (z : |F.obj j|) :
    SSet.toTop.map (c.ι.app j) z =
      SSet.toTop.map ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom (SSet.toTop.map (colimit.ι F j) z) := by
  have := congrArg (fun m => SSet.toTop.map m z)
    ((colimit.isColimit F).comp_coconePointUniqueUpToIso_hom hc j)
  simp only [Functor.map_comp, TopCat.comp_app] at this
  exact this.symm

include hc in
omit hF in
theorem real_hom_inv (w : |c.pt|) :
    SSet.toTop.map ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom
      (SSet.toTop.map ((colimit.isColimit F).coconePointUniqueUpToIso hc).inv w) = w := by
  have := congrArg (fun m => SSet.toTop.map m w)
    ((colimit.isColimit F).coconePointUniqueUpToIso hc).inv_hom_id
  simp only [Functor.map_comp, TopCat.comp_app] at this
  rw [this, CategoryTheory.Functor.map_id]
  rfl

include hF hc in
/-- **Every class of the colimit comes from a stage** (arbitrary cocone, arbitrary target basepoint). -/
theorem factor_stage (j₀ : ℕ) (x₀ : |F.obj j₀|) {N : Type} {y : |c.pt|}
    (hy : SSet.toTop.map (c.ι.app j₀) x₀ = y) (p : HomotopyGroup N (|c.pt|) y) :
    ∃ (j : ℕ) (a : j₀ ⟶ j) (q : HomotopyGroup N (|F.obj j|) (SSet.toTop.map (F.map a) x₀))
      (h : SSet.toTop.map (c.ι.app j) (SSet.toTop.map (F.map a) x₀) = y),
      basedHomotopyGroupMap (SSet.toTop.map (c.ι.app j)).hom h q = p := by
  subst hy
  obtain ⟨j, a, q, hq⟩ := homotopyGroup_factor_stage F hF j₀ x₀
    (basedHomotopyGroupMap (SSet.toTop.map ((colimit.isColimit F).coconePointUniqueUpToIso hc).inv).hom
      (real_inv hc j₀ x₀) p)
  refine ⟨j, a, q, real_w a x₀, ?_⟩
  have hg : SSet.toTop.map ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom
      (SSet.toTop.map (colimit.ι F j₀) x₀) = SSet.toTop.map (c.ι.app j₀) x₀ := (real_hom hc j₀ x₀).symm
  rw [basedHomotopyGroupMap_eq_comp _ _ _ (real_hom hc j) (real_w a x₀) (realized_colimit_w F a x₀) hg q, hq,
    ← basedHomotopyGroupMap_eq_comp (ContinuousMap.id _) _ _ (fun z => (real_hom_inv hc z).symm) rfl
      (real_inv hc j₀ x₀) hg p]
  exact basedHomotopyGroupMap_eq_self _ (fun _ => rfl) rfl p

include hF hc in
/-- **Classes with equal images in the colimit agree at a later stage.** -/
theorem eq_eventually (j₀ : ℕ) (x₀ : |F.obj j₀|) {N : Type} {y : |c.pt|}
    (hy : SSet.toTop.map (c.ι.app j₀) x₀ = y) {p q : HomotopyGroup N (|F.obj j₀|) x₀}
    (h : basedHomotopyGroupMap (SSet.toTop.map (c.ι.app j₀)).hom hy p =
      basedHomotopyGroupMap (SSet.toTop.map (c.ι.app j₀)).hom hy q) :
    ∃ (j : ℕ) (a : j₀ ⟶ j), basedHomotopyGroupMap (SSet.toTop.map (F.map a)).hom rfl p =
        basedHomotopyGroupMap (SSet.toTop.map (F.map a)).hom rfl q := by
  subst hy
  apply homotopyGroup_eq_eventually F hF j₀ x₀
  have key : ∀ r : HomotopyGroup N (|F.obj j₀|) x₀,
      basedHomotopyGroupMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl r =
      basedHomotopyGroupMap (SSet.toTop.map ((colimit.isColimit F).coconePointUniqueUpToIso hc).inv).hom
        (real_inv hc j₀ x₀) (basedHomotopyGroupMap (SSet.toTop.map (c.ι.app j₀)).hom rfl r) :=
    fun r => basedHomotopyGroupMap_eq_comp _ _ _ (fun z => (real_inv hc j₀ z).symm) rfl rfl (real_inv hc j₀ x₀) r
  rw [key, key, h]

end Space

/-! ### Stable homotopy groups of the colimit -/

section Spec

open StableAdams.GammaSpaceHomotopyTheory.Spectrum

variable {D : ℕ ⥤ Spectrum.{0}}
  (hD : ∀ (n : ℕ) ⦃i j : ℕ⦄ (f : i ⟶ j), Mono (PtSSet.toSSet.map ((D.map f).f n)))
  {c : Cocone D} (hc : IsColimit c)

include hc in
/-- The level-`n` simplicial cocone is a colimit. -/
def lvlHc (n : ℕ) : IsColimit (PtSSet.toSSet.mapCocone ((Spectrum.level n).mapCocone c)) :=
  isColimitOfPreserves PtSSet.toSSet (isColimitOfPreserves (Spectrum.level n) hc)

theorem stableHomotopyGroupMap_ι {E E' : Spectrum.{0}} (f : E ⟶ E') (q : ℤ) (k : ℕ)
    (z : HomotopyGroup (Fin (stableS0 q + k + 2)) (|PtSSet.toSSet.obj (E.E (stableN0 q + k))|)
      (E.rb (stableN0 q + k))) :
    Spectrum.stableHomotopyGroupMap f q (colimit.ι (E.stableDiagram q) k (Additive.ofMul z)) =
      colimit.ι (E'.stableDiagram q) k
        (Additive.ofMul (Spectrum.levelHom f (stableN0 q + k) (stableS0 q + k) z)) := by
  unfold Spectrum.stableHomotopyGroupMap
  have := ConcreteCategory.congr_hom (ι_colimMap (Spectrum.stableDiagramMap f q) k) (Additive.ofMul z)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
  exact this

include hD hc in
/-- **Every class of `π_q(colim D)` comes from a stage.** -/
theorem stable_surj (q : ℤ) (y : c.pt.stableHomotopyGroup q) :
    ∃ (j : ℕ) (x : (D.obj j).stableHomotopyGroup q), Spectrum.stableHomotopyGroupMap (c.ι.app j) q x = y := by
  have := StableHomotopyFiniteProducts.forget_pres.{0}
  obtain ⟨k, z, rfl⟩ := Concrete.colimit_exists_rep (c.pt.stableDiagram q) y
  obtain ⟨j, a, w, h, hw⟩ := factor_stage (F := (D ⋙ Spectrum.level (stableN0 q + k)) ⋙ PtSSet.toSSet)
    (fun i j f => hD _ f) (lvlHc hc (stableN0 q + k)) 0 ((D.obj 0).rb (stableN0 q + k))
    (realBase_naturality ((c.ι.app 0).f (stableN0 q + k)))
    (Additive.toMul z : HomotopyGroup (Fin (stableS0 q + k + 2))
      (|PtSSet.toSSet.obj (c.pt.E (stableN0 q + k))|) (c.pt.rb (stableN0 q + k)))
  let w' : HomotopyGroup (Fin (stableS0 q + k + 2)) (|PtSSet.toSSet.obj ((D.obj j).E (stableN0 q + k))|)
      ((D.obj j).rb (stableN0 q + k)) :=
    basedHomotopyGroupMap (ContinuousMap.id _) (realBase_naturality ((D.map a).f (stableN0 q + k))) w
  refine ⟨j, colimit.ι ((D.obj j).stableDiagram q) k (Additive.ofMul w'), ?_⟩
  rw [stableHomotopyGroupMap_ι]
  congr 1
  change Additive.ofMul (basedHomotopyGroupMap _ _ w') = z
  have e := (basedHomotopyGroupMap_eq_comp
    (SSet.toTop.map (PtSSet.toSSet.map ((c.ι.app j).f (stableN0 q + k)))).hom
    (SSet.toTop.map (PtSSet.toSSet.map ((c.ι.app j).f (stableN0 q + k)))).hom (ContinuousMap.id _)
    (fun _ => rfl) h (realBase_naturality ((D.map a).f (stableN0 q + k)))
    (realBase_naturality ((c.ι.app j).f (stableN0 q + k))) w).symm.trans hw
  exact congrArg Additive.ofMul e

include hD hc in
/-- **Classes of a stage with equal images in `π_q(colim D)` agree at a later stage.** -/
theorem stable_eventually (q : ℤ) (j₀ : ℕ) (x y : (D.obj j₀).stableHomotopyGroup q)
    (h : Spectrum.stableHomotopyGroupMap (c.ι.app j₀) q x = Spectrum.stableHomotopyGroupMap (c.ι.app j₀) q y) :
    ∃ (j : ℕ) (a : j₀ ⟶ j), Spectrum.stableHomotopyGroupMap (D.map a) q x = Spectrum.stableHomotopyGroupMap (D.map a) q y := by
  have := StableHomotopyFiniteProducts.forget_pres.{0}
  obtain ⟨kx, x', rfl⟩ := Concrete.colimit_exists_rep ((D.obj j₀).stableDiagram q) x
  obtain ⟨ky, y', rfl⟩ := Concrete.colimit_exists_rep ((D.obj j₀).stableDiagram q) y
  let k := max kx ky
  have ex : colimit.ι ((D.obj j₀).stableDiagram q) kx x' = colimit.ι ((D.obj j₀).stableDiagram q) k
      (((D.obj j₀).stableDiagram q).map (homOfLE (le_max_left kx ky)) x') := by
    rw [← ConcreteCategory.comp_apply, colimit.w]
  have ey : colimit.ι ((D.obj j₀).stableDiagram q) ky y' = colimit.ι ((D.obj j₀).stableDiagram q) k
      (((D.obj j₀).stableDiagram q).map (homOfLE (le_max_right kx ky)) y') := by
    rw [← ConcreteCategory.comp_apply, colimit.w]
  rw [ex, ey] at h ⊢
  generalize ((D.obj j₀).stableDiagram q).map (homOfLE (le_max_left kx ky)) x' = X at h ⊢
  generalize ((D.obj j₀).stableDiagram q).map (homOfLE (le_max_right kx ky)) y' = Y at h ⊢
  have nat : ∀ {E E' : Spectrum.{0}} (f : E ⟶ E') (m : ℕ) (Z : (E.stableDiagram q).obj m),
      Spectrum.stableHomotopyGroupMap f q (colimit.ι (E.stableDiagram q) m Z) =
        colimit.ι (E'.stableDiagram q) m ((Spectrum.stableDiagramMap f q).app m Z) := fun f m Z => by
    unfold Spectrum.stableHomotopyGroupMap
    have := ConcreteCategory.congr_hom (ι_colimMap (Spectrum.stableDiagramMap f q) m) Z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
    exact this
  rw [nat, nat] at h
  obtain ⟨k', f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq (c.pt.stableDiagram q) _ _ h
  have hfg' : f = g := Subsingleton.elim _ _
  subst hfg'
  have nf : ∀ Z : ((D.obj j₀).stableDiagram q).obj k, (c.pt.stableDiagram q).map f
      ((Spectrum.stableDiagramMap (c.ι.app j₀) q).app k Z) =
      (Spectrum.stableDiagramMap (c.ι.app j₀) q).app k' (((D.obj j₀).stableDiagram q).map f Z) := fun Z => by
    have := ConcreteCategory.congr_hom ((Spectrum.stableDiagramMap (c.ι.app j₀) q).naturality f) Z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
    exact this.symm
  rw [nf, nf] at hfg
  set n' := stableN0 q + k'
  set X' := ((D.obj j₀).stableDiagram q).map f X
  set Y' := ((D.obj j₀).stableDiagram q).map f Y
  have key : basedHomotopyGroupMap (SSet.toTop.map (PtSSet.toSSet.map ((c.ι.app j₀).f n'))).hom
      (realBase_naturality ((c.ι.app j₀).f n')) (Additive.toMul X') =
      basedHomotopyGroupMap (SSet.toTop.map (PtSSet.toSSet.map ((c.ι.app j₀).f n'))).hom
      (realBase_naturality ((c.ι.app j₀).f n')) (Additive.toMul Y') :=
    congrArg Additive.toMul hfg
  obtain ⟨j, a, ha⟩ := eq_eventually (F := (D ⋙ Spectrum.level n') ⋙ PtSSet.toSSet)
    (fun i j f => hD _ f) (lvlHc hc n') j₀ ((D.obj j₀).rb n')
    (realBase_naturality ((c.ι.app j₀).f n')) key
  refine ⟨j, a, ?_⟩
  rw [nat, nat]
  have stepX : ∀ W : ((D.obj j₀).stableDiagram q).obj k,
      colimit.ι ((D.obj j).stableDiagram q) k ((Spectrum.stableDiagramMap (D.map a) q).app k W) =
      colimit.ι ((D.obj j).stableDiagram q) k'
        ((Spectrum.stableDiagramMap (D.map a) q).app k' (((D.obj j₀).stableDiagram q).map f W)) := fun W => by
    have h1 := ConcreteCategory.congr_hom ((Spectrum.stableDiagramMap (D.map a) q).naturality f) W
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
    have h2 := ConcreteCategory.congr_hom (colimit.w ((D.obj j).stableDiagram q) f)
      ((Spectrum.stableDiagramMap (D.map a) q).app k W)
    rw [ConcreteCategory.comp_apply] at h2
    rw [h1]
    exact h2.symm
  rw [stepX, stepX]
  congr 1
  have tX := basedHomotopyGroupMap_eq_comp (realMap (D.map a) n').f (ContinuousMap.id _) (realMap (D.map a) n').f
    (fun _ => rfl) (realMap (D.map a) n').map_pt rfl (realMap (D.map a) n').map_pt (Additive.toMul X')
  have tY := basedHomotopyGroupMap_eq_comp (realMap (D.map a) n').f (ContinuousMap.id _) (realMap (D.map a) n').f
    (fun _ => rfl) (realMap (D.map a) n').map_pt rfl (realMap (D.map a) n').map_pt (Additive.toMul Y')
  change Additive.ofMul (basedHomotopyGroupMap _ _ (Additive.toMul X')) =
    Additive.ofMul (basedHomotopyGroupMap _ _ (Additive.toMul Y'))
  exact (congrArg Additive.ofMul tX).trans ((congrArg (fun t => Additive.ofMul
    (basedHomotopyGroupMap (ContinuousMap.id _) (realMap (D.map a) n').map_pt t)) ha).trans
    (congrArg Additive.ofMul tY).symm)

end Spec

end StableAdams.AlgebraicPermutativeCategories.RankLocal.SeqColimPi

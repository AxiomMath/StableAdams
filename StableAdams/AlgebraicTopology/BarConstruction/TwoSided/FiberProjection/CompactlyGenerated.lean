module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.CompactlyGenerated
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.ChangeOfBaseComparison
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.FiberProjection.CGWH
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The projection of a `KBar` two-sided bar off a fibre factor: Serre rows and fibres

The projection of a two-sided bar off a fibre factor in the `KBar` convention, with no compact
generation assumed on the fibre factor `F` (the fibres are identified with its `k`-ification). Let
`G` act on `F` and `X₀` (`KRightAction`), diagonally on `F × X₀`, and on the left on `Y`.

* `ofLevel₂_levelMap`: the terminal-vertex formula of a corrected map;
* `kExtraProj`: the projection `B(F × X₀, G, Y) → B(X₀, G, Y)`; `kproj_ofLevel₂`;
* **`isSerreFibration_kprojLevel`**: every level map is a Serre fibration;
* **`kfibHomeo`**: the actual fibre over **every** point `b` is homeomorphic to `k F`;
* **`kfibProj_fiberMapOver`**, **`weq_kfiberMapOver`**: an operator `θ` acts on fibres by the first-vertex label, through the
  `k`-ified action `kactC γ : k F → k F`; when every `kactC γ` is a weak homotopy equivalence, so is every fibre map.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KCorr

universe u

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar.KB

section Terminal

variable {X G Y X' G' Y' : Type u}
  [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  [TopologicalSpace X'] [TopologicalSpace G'] [TopologicalSpace Y'] [Monoid G']
  {α : KRightAction X G} {β : KLeftAction G Y} {α' : KRightAction X' G'} {β' : KLeftAction G' Y'}

/-- **The terminal-vertex formula** of a `KBar` corrected map. -/
theorem ofLevel₂_levelMap (D : KCorrData α β α' β') {n : ℕ} (x : X) (g : Fin n → G) (y : Y) :
    α'.ofLevel₂ β' (D.functor.levelMap n (α.toLevel₂ β (x, g, y))) =
      (D.φ x, fun i => D.ψ (α.act x (KRightAction.pprod g i.castSucc)) (g i),
        D.Q (α.act x (KRightAction.pprod g (Fin.last n))) y) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · change D.φ (α.act x (KRightAction.pprod g 0)) = D.φ x
    rw [KRightAction.pprod_zero, α.act_one]
  · change (show X' × (G' × Y') from D.functor.morMap
      (((α.toLevel₂ β (x, g, y)).map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2.1 = _
    rw [KRightAction.toLevel₂_map'_succ]
    rfl
  · change D.Q (α.act x (KRightAction.pprod g (Fin.last n)))
        (β.act (KRightAction.spprod g (Fin.last n)) y) = _
    rw [KRightAction.spprod_last, β.one_act]

end Terminal

variable {F X₀ G Y : Type u} [TopologicalSpace F] [TopologicalSpace X₀] [TopologicalSpace G] [Monoid G]
  [TopologicalSpace Y] {αF : KRightAction F G} {α₀ : KRightAction X₀ G} {α : KRightAction (F × X₀) G}
  {β : KLeftAction G Y} (hα : ∀ p g, α.act p g = (αF.act p.1 g, α₀.act p.2 g))

/-- **The projection off the fibre factor** as a `KBar` corrected map. -/
def kExtraProj : KCorrData α β α₀ β where
  φ p := p.2
  ψ _ g := g
  Q _ y := y
  continuous_φ := continuous_snd
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint p g := by rw [hα]
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

/-- The projection on the `n`-th level. -/
abbrev kprojLevel (n : ℕ) : C((α.twoSidedCat β).Level n, (α₀.twoSidedCat β).Level n) :=
  ⟨(kExtraProj (β := β) hα).functor.levelMap n, (kExtraProj (β := β) hα).functor.continuous_levelMap n⟩

theorem kproj_ofLevel₂ (n : ℕ) (E : (α.twoSidedCat β).Level n) :
    α₀.ofLevel₂ β ((kExtraProj (β := β) hα).functor.levelMap n E) =
      ((α.ofLevel₂ β E).1.2, (α.ofLevel₂ β E).2.1, (α.ofLevel₂ β E).2.2) := by
  have h := ofLevel₂_levelMap (kExtraProj (β := β) hα) (α.ofLevel₂ β E).1 (α.ofLevel₂ β E).2.1
    (α.ofLevel₂ β E).2.2
  have e : α.toLevel₂ β ((α.ofLevel₂ β E).1, (α.ofLevel₂ β E).2.1, (α.ofLevel₂ β E).2.2) = E :=
    α.toLevel₂_ofLevel₂ β E
  rw [e] at h
  exact h

theorem kproj_toLevel₂ (n : ℕ) (p : (F × X₀) × (Fin n → G) × Y) :
    α₀.ofLevel₂ β ((kExtraProj (β := β) hα).functor.levelMap n (α.toLevel₂ β p)) = (p.1.2, p.2.1, p.2.2) := by
  rw [kproj_ofLevel₂, α.ofLevel₂_toLevel₂]

theorem klevel_ext₀ {n : ℕ} {E E' : (α₀.twoSidedCat β).Level n} (h : α₀.ofLevel₂ β E = α₀.ofLevel₂ β E') :
    E = E' :=
  (α₀.levelHomeomorph₂ β n).injective h

theorem klevel_ext {n : ℕ} {E E' : (α.twoSidedCat β).Level n} (h : α.ofLevel₂ β E = α.ofLevel₂ β E') : E = E' :=
  (α.levelHomeomorph₂ β n).injective h

theorem kcontinuous_ofLevel₂_plain {A : Type u} [TopologicalSpace A] {H : Type u} [TopologicalSpace H] [Monoid H]
    {B : Type u} [TopologicalSpace B] (γ : KRightAction A H) (δ : KLeftAction H B) (n : ℕ) :
    Continuous fun E : (γ.twoSidedCat δ).Level n => γ.ofLevel₂ δ E :=
  continuous_kspace_val.comp (γ.continuous_ofLevel₂ δ)

/-- **The rows are Serre fibrations.** -/
theorem isSerreFibration_kprojLevel (n : ℕ) : IsSerreFibration (kprojLevel (β := β) hα n) := by
  intro m g H hH
  let c : Cube m × unitInterval → (F × X₀) × (Fin n → G) × Y := fun z =>
    (((α.ofLevel₂ β (g z.1)).1.1, (α₀.ofLevel₂ β (H z)).1), (α₀.ofLevel₂ β (H z)).2.1, (α₀.ofLevel₂ β (H z)).2.2)
  have h1 : Continuous fun z : Cube m × unitInterval => α.ofLevel₂ β (g z.1) :=
    (kcontinuous_ofLevel₂_plain α β n).comp (g.continuous.comp continuous_fst)
  have h2 : Continuous fun z : Cube m × unitInterval => α₀.ofLevel₂ β (H z) :=
    (kcontinuous_ofLevel₂_plain α₀ β n).comp H.continuous
  have hc : Continuous c :=
    ((continuous_fst.comp (continuous_fst.comp h1)).prodMk (continuous_fst.comp h2)).prodMk
      ((continuous_fst.comp (continuous_snd.comp h2)).prodMk (continuous_snd.comp (continuous_snd.comp h2)))
  refine ⟨⟨fun z => α.toLevel₂ β (c z), (α.continuous_toLevel₂ β).comp (continuous_kspace_of_compact hc)⟩,
    fun x => ?_, ?_⟩
  · change α.toLevel₂ β (c (x, 0)) = g x
    have hx : α₀.ofLevel₂ β (H (x, 0)) = ((α.ofLevel₂ β (g x)).1.2, (α.ofLevel₂ β (g x)).2.1,
        (α.ofLevel₂ β (g x)).2.2) := by
      rw [hH x]; exact kproj_ofLevel₂ hα n (g x)
    have hcx : c (x, 0) = α.ofLevel₂ β (g x) := by
      change (((α.ofLevel₂ β (g x)).1.1, (α₀.ofLevel₂ β (H (x, 0))).1), (α₀.ofLevel₂ β (H (x, 0))).2.1,
        (α₀.ofLevel₂ β (H (x, 0))).2.2) = _
      rw [hx]
    rw [hcx, α.toLevel₂_ofLevel₂]
  · ext z
    apply klevel_ext₀
    change α₀.ofLevel₂ β ((kExtraProj (β := β) hα).functor.levelMap n (α.toLevel₂ β (c z))) = _
    rw [kproj_toLevel₂]

/-! ### The actual fibres -/

section Fibre

variable (n : ℕ) (b : (α₀.twoSidedCat β).Level n)

/-- The insertion of `k F` into the fibre over `b`. -/
def kfibIncl : C(KSpace F, fiber (kprojLevel (β := β) hα n) b) where
  toFun v := ⟨α.toLevel₂ β (((show F from v), (α₀.ofLevel₂ β b).1), (α₀.ofLevel₂ β b).2.1,
    (α₀.ofLevel₂ β b).2.2), by
    apply klevel_ext₀
    change α₀.ofLevel₂ β ((kExtraProj (β := β) hα).functor.levelMap n (α.toLevel₂ β _)) = _
    rw [kproj_toLevel₂]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((α.continuous_toLevel₂ β).comp
      ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace F) ((F × X₀) × (Fin n → G) × Y) _).1 ?_)) _
    exact (continuous_kspace_val.prodMk continuous_const).prodMk continuous_const

/-- The fibre coordinate, into `k F`. -/
def kfibProj : C(fiber (kprojLevel (β := β) hα n) b, KSpace F) where
  toFun E := show KSpace F from (α.ofLevel₂ β E.1).1.1
  continuous_toFun := by
    have h : Continuous fun p : KSpace ((F × X₀) × (Fin n → G) × Y) =>
        (show KSpace F from (show (F × X₀) × (Fin n → G) × Y from p).1.1) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace ((F × X₀) × (Fin n → G) × Y)) F _).1
        (continuous_fst.comp (continuous_fst.comp continuous_kspace_val))
    exact h.comp ((α.continuous_ofLevel₂ β).comp continuous_subtype_val)

theorem kfibProj_kfibIncl (v : KSpace F) : kfibProj hα n b (kfibIncl hα n b v) = v := by
  change (α.ofLevel₂ β (α.toLevel₂ β _)).1.1 = (show F from v)
  rw [α.ofLevel₂_toLevel₂]

theorem kfibIncl_kfibProj (E : fiber (kprojLevel (β := β) hα n) b) :
    kfibIncl hα n b (kfibProj hα n b E) = E := by
  apply Subtype.ext
  apply klevel_ext
  have hE : α₀.ofLevel₂ β b = ((α.ofLevel₂ β E.1).1.2, (α.ofLevel₂ β E.1).2.1, (α.ofLevel₂ β E.1).2.2) := by
    rw [← kproj_ofLevel₂ hα n E.1]
    exact congrArg (α₀.ofLevel₂ β) E.2.symm
  change α.ofLevel₂ β (α.toLevel₂ β (((α.ofLevel₂ β E.1).1.1, (α₀.ofLevel₂ β b).1), (α₀.ofLevel₂ β b).2.1,
    (α₀.ofLevel₂ β b).2.2)) = _
  rw [α.ofLevel₂_toLevel₂, hE]

/-- **The actual fibre over every point is `k F`.** -/
def kfibHomeo : fiber (kprojLevel (β := β) hα n) b ≃ₜ KSpace F where
  toFun := kfibProj hα n b
  invFun := kfibIncl hα n b
  left_inv := kfibIncl_kfibProj hα n b
  right_inv := kfibProj_kfibIncl hα n b
  continuous_toFun := (kfibProj hα n b).continuous
  continuous_invFun := (kfibIncl hα n b).continuous

end Fibre

/-! ### Operators on fibres -/

section Operators

variable {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)

abbrev kopTot : C((α.twoSidedCat β).Level n, (α.twoSidedCat β).Level m) :=
  ⟨(α.twoSidedCat β).levelMap θ, (α.twoSidedCat β).continuous_levelMap θ⟩

abbrev kopBase : C((α₀.twoSidedCat β).Level n, (α₀.twoSidedCat β).Level m) :=
  ⟨(α₀.twoSidedCat β).levelMap θ, (α₀.twoSidedCat β).continuous_levelMap θ⟩

theorem kop_square : (kprojLevel (β := β) hα m).comp (kopTot (α := α) (β := β) θ) =
    (kopBase (α₀ := α₀) (β := β) θ).comp (kprojLevel hα n) := rfl

/-- The `k`-ified action of one label on `F`. -/
def kactC (γ : G) : C(KSpace F, KSpace F) :=
  ⟨fun v => show KSpace F from αF.act (show F from v) γ, by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace F) F _).1 ?_
    exact αF.continuous_act.comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace F) (F × G) _).1
      (continuous_kspace_val.prodMk continuous_const))⟩

abbrev kopLabel (b : (α₀.twoSidedCat β).Level n) : G :=
  KRightAction.pprod (α₀.ofLevel₂ β b).2.1 (θ.toOrderHom 0)

/-- **On fibres, `θ^*` is the `k`-ified action of the first-vertex label.** -/
theorem kfibProj_fiberMapOver (b : (α₀.twoSidedCat β).Level n) (E : fiber (kprojLevel (β := β) hα n) b) :
    kfibProj hα m _ (fiberMapOver (kopTot θ) (kopBase θ) (kop_square hα θ) b E) =
      kactC (αF := αF) (kopLabel θ b) (kfibProj hα n b E) := by
  have hE := kfibIncl_kfibProj hα n b E
  set v := kfibProj hα n b E
  rw [← hE]
  change (α.ofLevel₂ β ((α.twoSidedCat β).levelMap θ (α.toLevel₂ β (((show F from v), (α₀.ofLevel₂ β b).1),
    (α₀.ofLevel₂ β b).2.1, (α₀.ofLevel₂ β b).2.2)))).1.1 = αF.act (show F from v) (kopLabel θ b)
  rw [KRightAction.ofLevel₂_levelMap]
  change (α.act ((show F from v), (α₀.ofLevel₂ β b).1)
    (KRightAction.pprod (α₀.ofLevel₂ β b).2.1 (θ.toOrderHom 0))).1 = _
  rw [hα]

/-- **Every operator induces weak maps of actual fibres over every point.** -/
theorem weq_kfiberMapOver (hF : ∀ γ : G, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (kactC (αF := αF) γ))
    (b : (α₀.twoSidedCat β).Level n) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (fiberMapOver (kopTot θ) (kopBase θ) (kop_square hα θ) b) := by
  have e : fiberMapOver (kopTot θ) (kopBase θ) (kop_square hα θ) b =
      ((kfibHomeo hα m (kopBase θ b)).symm : C(KSpace F, _)).comp
        ((kactC (αF := αF) (kopLabel θ b)).comp (kfibHomeo hα n b : C(_, KSpace F))) := by
    ext E
    change _ = (kfibIncl hα m _ (kactC (αF := αF) (kopLabel θ b) (kfibProj hα n b E))).1
    rw [← kfibProj_fiberMapOver hα θ b E, kfibIncl_kfibProj]
  rw [e]
  exact (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _).comp
    ((hF _).comp (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _))

end Operators

end StableAdams.SectionedFibrationClassification.CBar.KB

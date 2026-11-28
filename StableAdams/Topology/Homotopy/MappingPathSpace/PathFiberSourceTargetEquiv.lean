module

public import StableAdams.Topology.Homotopy.Path.AdjointCoherence
public import StableAdams.Topology.Homotopy.MappingPathSpace.TrackChange
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Mapping-path fibers under source and target homotopy equivalences

For `f : X → Y`, `y₀ : Y` and homotopy-equivalence data `a : X' → X`, `c`, `η : ca ≃ 1`, with the
improved counit `ε : ac ≃ 1`, the map `A : P(fa; y₀) → P(f; y₀)`, `(x', γ) ↦ (a x', γ)` is a
homotopy equivalence with inverse `G (x, γ) = (c x, (f ε_x) * γ)`; the inverse homotopies move the
source point along `ε` resp. `η` and are based for based data.

For based homotopy-equivalence data `b : (Y', y₀') → (Y, y₀)`, `d`, `η`, `ε` and any `f' : X' → Y'`,
the map `B : P(f'; y₀') → P(bf'; y₀)`, `(x', γ') ↦ (x', bγ')` is a homotopy equivalence with
inverse `J (x', γ) = (x', η̄_{f'x'} * (dγ))`; the inverse homotopies fix `x'` and all endpoints, and
fix the base point when `f'` is based.

No HEP, CW, well-pointedness or connectedness hypothesis is used.
-/

open unitInterval Set

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

open PathFamily PathFamilyHomotopy

variable {Q Q' X X' Y Y' : Type*} [TopologicalSpace Q] [TopologicalSpace Q'] [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']

/-! ### Auxiliary path-family operations -/

namespace PathFamily

/-- Retype a path family along pointwise equalities of its endpoint functions. -/
def recast {y₀ y₁ w₀ w₁ : Q → Y} (α : PathFamily Q Y y₀ y₁) (h₀ : ∀ p, y₀ p = w₀ p)
    (h₁ : ∀ p, y₁ p = w₁ p) : PathFamily Q Y w₀ w₁ where
  ev := α.ev
  source p := (α.source p).trans (h₀ p)
  target p := (α.target p).trans (h₁ p)

/-- Postcomposition `q ↦ g ∘ ρ_q` by a fixed map. -/
def postcomp (g : C(X, Y)) {u v : Q → X} (ρ : PathFamily Q X u v) :
    PathFamily Q Y (fun q => g (u q)) (fun q => g (v q)) where
  ev := ⟨fun x => g (ρ.ev x), by fun_prop⟩
  source q := congrArg g (ρ.source q)
  target q := congrArg g (ρ.target q)

/-- Pull a family on `Q` back to `I × Q` along the second projection. -/
def sndPull {y₀ y₁ : Q → Y} (γ : PathFamily Q Y y₀ y₁) :
    PathFamily (I × Q) Y (fun w => y₀ w.2) (fun w => y₁ w.2) where
  ev := ⟨fun x => γ.ev (x.1.2, x.2), by fun_prop⟩
  source w := γ.source w.2
  target w := γ.target w.2

/-- Concatenations agree pointwise when their pieces do, across different parameter spaces. -/
theorem trans_ev_eq {y₀ y₁ y₂ : Q → Y} {w₀ w₁ w₂ : Q' → Y} {α : PathFamily Q Y y₀ y₁}
    {β : PathFamily Q Y y₁ y₂} {α' : PathFamily Q' Y w₀ w₁} {β' : PathFamily Q' Y w₁ w₂}
    {z : Q} {z' : Q'} (hα : ∀ t, α.ev (z, t) = α'.ev (z', t))
    (hβ : ∀ t, β.ev (z, t) = β'.ev (z', t)) (t : I) :
    (α.trans β).ev (z, t) = (α'.trans β').ev (z', t) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h, trans_ev_of_le _ _ _ h, hα]
  · rw [trans_ev_of_ge _ _ _ (by linarith), trans_ev_of_ge _ _ _ (by linarith), hβ]

/-- A map applied to a concatenation is the concatenation of the mapped pieces. -/
theorem map_trans_ev (g : C(X, Y)) {u₀ u₁ u₂ : Q → X} (α : PathFamily Q X u₀ u₁)
    (β : PathFamily Q X u₁ u₂) (z : Q) (t : I) :
    g ((α.trans β).ev (z, t)) = ((α.postcomp g).trans (β.postcomp g)).ev (z, t) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h, trans_ev_of_le _ _ _ h]; rfl
  · rw [trans_ev_of_ge _ _ _ (by linarith), trans_ev_of_ge _ _ _ (by linarith)]; rfl

end PathFamily

namespace PathFamilyHomotopy

/-- Path reversal of a homotopy: `α ≃ β` gives `ᾱ ≃ β̄`. -/
def symmCongr {y₀ y₁ : Q → Y} {α β : PathFamily Q Y y₀ y₁} (H : PathFamilyHomotopy α β) :
    PathFamilyHomotopy α.symm β.symm where
  ev := ⟨fun x => H.ev (x.1, σ x.2.1, x.2.2), by fun_prop⟩
  start p t := H.start p (σ t)
  finish p t := H.finish p (σ t)
  source p s := by simp [H.target]
  target p s := by simp [H.source]

theorem ConstOn.symmCongr {y₀ y₁ : Q → Y} {α β : PathFamily Q Y y₀ y₁}
    {H : PathFamilyHomotopy α β} {L : Set Q} {c : Q → Y} (hH : H.ConstOn L c) :
    H.symmCongr.ConstOn L c :=
  fun p hp _ _ => hH p hp _ _

end PathFamilyHomotopy

/-! ### Elements and homotopies of path fibers -/

section FiberTools

variable {f : C(X, Y)} {y₀ : Y}

theorem pathFiber_eq_base {x₀ : X} (h : f x₀ = y₀) {z : pathFiber f y₀} (h₁ : z.1.1 = x₀)
    (h₂ : ∀ t, z.1.2 t = y₀) : z = pathFiberBase f h :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

theorem pathFiberHomotopy_base {x₀ : X} (h : f x₀ = y₀) (b : C(Q, X))
    {α β : PathFamily Q Y (fun q => f (b q)) (fun _ => y₀)} (H : PathFamilyHomotopy α β) {q : Q}
    (hb : b q = x₀) (hH : H.ConstOn {q} (fun _ => y₀)) (s : I) :
    pathFiberHomotopy b H (s, q) = pathFiberBase f h :=
  pathFiber_eq_base h hb fun t => hH q rfl t s

/-- A concatenation of homotopies fixing a point fixes that point. -/
theorem homotopy_trans_apply_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f₀ f₁ f₂ : C(A, B)} (F : f₀.Homotopy f₁) (G : f₁.Homotopy f₂) {a : A} {b : B}
    (hF : ∀ s, F (s, a) = b) (hG : ∀ s, G (s, a) = b) (s : I) : F.trans G (s, a) = b := by
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

end FiberTools

/-! ### The tail slide -/

section Slide

/-- The tail clock `(s, t) ↦ s + (1 - s) t`. -/
def tailClock : C(I × I, I) := ⟨fun w => projI (w.1 + (1 - w.1) * w.2), by fun_prop⟩

theorem tailClock_zero_left (t : I) : tailClock (0, t) = t := projI_eq (by simp)

theorem tailClock_one_left (t : I) : tailClock (1, t) = 1 := projI_eq (by simp)

theorem tailClock_zero_right (s : I) : tailClock (s, 0) = s := projI_eq (by simp)

theorem tailClock_one_right (s : I) : tailClock (s, 1) = 1 := projI_eq (by simp)

variable (f : C(X, Y)) (y₀ : Y)

/-- The tail family `((s, q), t) ↦ f ρ_q (s + (1 - s) t)` from `f ρ_q(s)` to `f (v q)`. -/
def slideFamily {u v : Q → X} (ρ : PathFamily Q X u v) :
    PathFamily (I × Q) Y (fun w => f (ρ.ev (w.2, w.1))) (fun w => f (v w.2)) where
  ev := ⟨fun x => f (ρ.ev (x.1.2, tailClock (x.1.1, x.2))), by fun_prop⟩
  source w := by simp only [ContinuousMap.coe_mk, tailClock_zero_right]
  target w := by simp only [ContinuousMap.coe_mk, tailClock_one_right, ρ.target]

/-- The moving-point homotopy: at time `s` the point is `ρ_q(s)` and the path is
`t ↦ f ρ_q(s + (1 - s) t)` followed by `γ_q`. It runs from `(u q, (f ρ_q) * γ_q)` to
`(v q, const * γ_q)`. -/
def fiberSlideHomotopy {u v : Q → X} (ρ : PathFamily Q X u v)
    (γ : PathFamily Q Y (fun q => f (v q)) (fun _ => y₀)) :
    ContinuousMap.Homotopy
      (pathFiberMk f y₀ ⟨u, ρ.continuous_source⟩ ((ρ.postcomp f).trans γ))
      (pathFiberMk f y₀ ⟨v, ρ.continuous_target⟩ ((PathFamily.const _ γ.continuous_source).trans γ))
    where
  toContinuousMap := pathFiberMk f y₀ ⟨fun w => ρ.ev (w.2, w.1), by fun_prop⟩
    ((slideFamily f ρ).trans γ.sndPull)
  map_zero_left q := Subtype.ext (Prod.ext (ρ.source q) (ContinuousMap.ext fun t => by
    change ((slideFamily f ρ).trans γ.sndPull).ev ((0, q), t) = ((ρ.postcomp f).trans γ).ev (q, t)
    refine trans_ev_eq (fun t => ?_) (fun _ => ?_) t
    · change f (ρ.ev (q, tailClock (0, t))) = f (ρ.ev (q, t))
      rw [tailClock_zero_left]
    · rfl))
  map_one_left q := Subtype.ext (Prod.ext (ρ.target q) (ContinuousMap.ext fun t => by
    change ((slideFamily f ρ).trans γ.sndPull).ev ((1, q), t) =
      ((PathFamily.const _ γ.continuous_source).trans γ).ev (q, t)
    refine trans_ev_eq (fun t => ?_) (fun _ => ?_) t
    · change f (ρ.ev (q, tailClock (1, t))) = f (v q)
      rw [tailClock_one_left, ρ.target]
    · rfl))

theorem fiberSlideHomotopy_fst {u v : Q → X} (ρ : PathFamily Q X u v)
    (γ : PathFamily Q Y (fun q => f (v q)) (fun _ => y₀)) (s : I) (q : Q) :
    (fiberSlideHomotopy f y₀ ρ γ (s, q)).1.1 = ρ.ev (q, s) := rfl

theorem fiberSlideHomotopy_base {u v : Q → X} (ρ : PathFamily Q X u v)
    (γ : PathFamily Q Y (fun q => f (v q)) (fun _ => y₀)) {x₀ : X} (h : f x₀ = y₀) {q : Q}
    (hρ : ∀ t, ρ.ev (q, t) = x₀) (hγ : ∀ t, γ.ev (q, t) = y₀) (s : I) :
    fiberSlideHomotopy f y₀ ρ γ (s, q) = pathFiberBase f h := by
  refine pathFiber_eq_base h (hρ s) fun t => ?_
  change ((slideFamily f ρ).trans γ.sndPull).ev ((s, q), t) = y₀
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ ht]
    change f (ρ.ev (q, _)) = y₀
    rw [hρ, h]
  · rw [trans_ev_of_ge _ _ _ (by linarith)]
    exact hγ _

end Slide

/-! ### Source homotopy equivalences -/

section Source

variable (f : C(X, Y)) (y₀ : Y)

/-- `A : P(fa; y₀) → P(f; y₀)`, `(x', γ) ↦ (a x', γ)`. -/
def sourceMap (a : C(X', X)) : C(pathFiber (f.comp a) y₀, pathFiber f y₀) :=
  pathFiberMk f y₀ (a.comp (pathFiberPt (f.comp a) y₀)) (pathFiberFamily (f.comp a) y₀)

theorem sourceMap_apply (a : C(X', X)) (q : pathFiber (f.comp a) y₀) :
    (sourceMap f y₀ a q).1 = (a q.1.1, q.1.2) := rfl

variable (D : HtpyEquivData X' X)

/-- The improved counit track `x ↦ ε_x` over `P(f; y₀)`, from `a c x` to `x`. -/
def counitTrack : PathFamily (pathFiber f y₀) X (fun q => D.e (D.c q.1.1)) (fun q => q.1.1) where
  ev := ⟨fun w => D.improvedCounit (w.2, w.1.1.1), by fun_prop⟩
  source _ := D.improvedCounit.apply_zero _
  target _ := D.improvedCounit.apply_one _

/-- The unit track `x' ↦ η_{x'}` over `P(fa; y₀)`, from `c a x'` to `x'`. -/
def unitTrack : PathFamily (pathFiber (f.comp D.e) y₀) X' (fun q => D.c (D.e q.1.1))
    (fun q => q.1.1) where
  ev := ⟨fun w => D.η (w.2, w.1.1.1), by fun_prop⟩
  source _ := D.η.apply_zero _
  target _ := D.η.apply_one _

/-- The inverse `G : P(f; y₀) → P(fa; y₀)`, `(x, γ) ↦ (c x, (f ε_x) * γ)`. -/
def sourceInv : C(pathFiber f y₀, pathFiber (f.comp D.e) y₀) :=
  pathFiberMk (f.comp D.e) y₀ (D.c.comp (pathFiberPt f y₀))
    (((counitTrack f y₀ D).postcomp f).trans (pathFiberFamily f y₀))

theorem sourceInv_fst (q : pathFiber f y₀) : (sourceInv f y₀ D q).1.1 = D.c q.1.1 := rfl

theorem sourceInv_path (q : pathFiber f y₀) (t : I) :
    (sourceInv f y₀ D q).1.2 t =
      (((counitTrack f y₀ D).postcomp f).trans (pathFiberFamily f y₀)).ev (q, t) := rfl

theorem sourceMap_comp_sourceInv :
    (sourceMap f y₀ D.e).comp (sourceInv f y₀ D) =
      pathFiberMk f y₀ ⟨fun q => D.e (D.c q.1.1), (counitTrack f y₀ D).continuous_source⟩
        (((counitTrack f y₀ D).postcomp f).trans (pathFiberFamily f y₀)) := rfl

/-- The homotopy `A G ≃ 1`: slide the point along `ε_x`, then delete the constant prefix. -/
def sourceMapInvHomotopy :
    ContinuousMap.Homotopy ((sourceMap f y₀ D.e).comp (sourceInv f y₀ D))
      (ContinuousMap.id (pathFiber f y₀)) :=
  ((fiberSlideHomotopy f y₀ (counitTrack f y₀ D) (pathFiberFamily f y₀)).trans
      (pathFiberHomotopy (pathFiberPt f y₀) (leftUnitor (pathFiberFamily f y₀)))).cast
    (sourceMap_comp_sourceInv f y₀ D).symm (pathFiberMk_family f y₀)

/-- The triangle `ε_{a x'} ≃ a η_{x'}` postcomposed with `f`, over `P(fa; y₀)`. -/
def sourceTriangle :
    PathFamilyHomotopy (D.counitAlong.pullMap (pathFiberPt (f.comp D.e) y₀) f)
      (D.eUnit.pullMap (pathFiberPt (f.comp D.e) y₀) f) :=
  D.triangle.pullMap (pathFiberPt (f.comp D.e) y₀) f

theorem sourceInv_comp_sourceMap :
    (sourceInv f y₀ D).comp (sourceMap f y₀ D.e) =
      pathFiberMk (f.comp D.e) y₀ (D.c.comp (D.e.comp (pathFiberPt (f.comp D.e) y₀)))
        ((D.counitAlong.pullMap (pathFiberPt (f.comp D.e) y₀) f).trans
          (pathFiberFamily (f.comp D.e) y₀)) := rfl

/-- The homotopy `G A ≃ 1`: hold the point `c a x'` and use the triangle, slide the point along
`η_{x'}`, then delete the constant prefix. -/
def sourceInvMapHomotopy :
    ContinuousMap.Homotopy ((sourceInv f y₀ D).comp (sourceMap f y₀ D.e))
      (ContinuousMap.id (pathFiber (f.comp D.e) y₀)) :=
  ((pathFiberHomotopy (D.c.comp (D.e.comp (pathFiberPt (f.comp D.e) y₀)))
      ((sourceTriangle f y₀ D).transCongr (refl (pathFiberFamily (f.comp D.e) y₀)))).trans
    ((fiberSlideHomotopy (f.comp D.e) y₀ (unitTrack f y₀ D) (pathFiberFamily (f.comp D.e) y₀)).trans
      (pathFiberHomotopy (pathFiberPt (f.comp D.e) y₀)
        (leftUnitor (pathFiberFamily (f.comp D.e) y₀))))).cast
    (sourceInv_comp_sourceMap f y₀ D).symm (pathFiberMk_family (f.comp D.e) y₀)

/-- `A` with its explicit inverse `G` and inverse homotopies. -/
def sourceData : HtpyEquivData (pathFiber (f.comp D.e) y₀) (pathFiber f y₀) where
  e := sourceMap f y₀ D.e
  c := sourceInv f y₀ D
  η := sourceInvMapHomotopy f y₀ D
  ε := sourceMapInvHomotopy f y₀ D

/-! #### The based case -/

section Based

variable {x₀' : X'} {x₀ : X} (D : BasedHtpyEquivData X' X x₀' x₀) {f y₀} (hf : f x₀ = y₀)

theorem BasedHtpyEquivData.e_base : D.e x₀' = x₀ := D.e_mem x₀' rfl

theorem BasedHtpyEquivData.c_base : D.c x₀ = x₀' := D.c_mem x₀ rfl

theorem BasedHtpyEquivData.improvedCounit_base (t : I) :
    D.toHtpyEquivData.improvedCounit (t, x₀) = x₀ :=
  (RelHtpyEquivData.improve D).ε_const x₀ rfl t

include hf in
theorem source_comp_base : (f.comp D.e) x₀' = y₀ := by
  rw [ContinuousMap.comp_apply, D.e_base, hf]

theorem sourceMap_base :
    sourceMap f y₀ D.e (pathFiberBase (f.comp D.e) (source_comp_base D hf)) =
      pathFiberBase f hf :=
  pathFiber_eq_base hf D.e_base fun _ => rfl

theorem counitTrack_constOn :
    ((counitTrack f y₀ D.toHtpyEquivData).postcomp f).ConstOn {pathFiberBase f hf}
      (fun _ => y₀) := by
  rintro q rfl t
  change f (D.toHtpyEquivData.improvedCounit (t, x₀)) = y₀
  rw [D.improvedCounit_base, hf]

theorem sourceInv_base :
    sourceInv f y₀ D.toHtpyEquivData (pathFiberBase f hf) =
      pathFiberBase (f.comp D.e) (source_comp_base D hf) :=
  pathFiber_eq_base _ D.c_base fun t =>
    ((counitTrack_constOn D hf).trans (pathFiberFamily_constOn hf)) _ rfl t

/-- Based clause: `A G ≃ 1` fixes the base point `(x₀, const_{y₀})`. -/
theorem sourceMapInvHomotopy_base (s : I) :
    sourceMapInvHomotopy f y₀ D.toHtpyEquivData (s, pathFiberBase f hf) = pathFiberBase f hf :=
  homotopy_trans_apply_eq _ _
    (fun s => fiberSlideHomotopy_base f y₀ _ _ hf (fun t => D.improvedCounit_base t) (fun _ => rfl) s)
    (fun s => pathFiberHomotopy_base hf _ _ rfl
      (ConstOn.leftUnitor (pathFiberFamily_constOn hf)) s) s

theorem sourceTriangle_constOn :
    (sourceTriangle f y₀ D.toHtpyEquivData).ConstOn
      {pathFiberBase (f.comp D.e) (source_comp_base D hf)} (fun _ => y₀) := by
  rintro q rfl t s
  change f (D.triangle.ev (x₀', t, s)) = y₀
  rw [BasedHtpyEquivData.triangle_based D t s, hf]

/-- Based clause: `G A ≃ 1` fixes the base point `(x₀', const_{y₀})`. -/
theorem sourceInvMapHomotopy_base (s : I) :
    sourceInvMapHomotopy f y₀ D.toHtpyEquivData
        (s, pathFiberBase (f.comp D.e) (source_comp_base D hf)) =
      pathFiberBase (f.comp D.e) (source_comp_base D hf) := by
  have hγ := pathFiberFamily_constOn (source_comp_base D hf)
  refine homotopy_trans_apply_eq _ _ (fun s => pathFiberHomotopy_base _
    (D.c.comp (D.e.comp (pathFiberPt (f.comp D.e) y₀))) _
    (show D.c (D.e x₀') = x₀' by rw [D.e_base, D.c_base])
    ((sourceTriangle_constOn D hf).transCongr (ConstOn.refl hγ)) s) (fun s => ?_) s
  exact homotopy_trans_apply_eq _ _
    (fun s => fiberSlideHomotopy_base _ y₀ _ _ _ (fun t => D.η_const x₀' rfl t) (fun _ => rfl) s)
    (fun s => pathFiberHomotopy_base _ _ _ rfl (ConstOn.leftUnitor hγ) s) s

/-- Based `mapping-path-source-homotopy-equivalence`: based maps and based homotopies. -/
def sourceBasedData :
    BasedHtpyEquivData (pathFiber (f.comp D.e) y₀) (pathFiber f y₀)
      (pathFiberBase (f.comp D.e) (source_comp_base D hf)) (pathFiberBase f hf) where
  toHtpyEquivData := sourceData f y₀ D.toHtpyEquivData
  e_mem a ha := by
    rw [Set.mem_singleton_iff] at ha ⊢; subst ha; exact sourceMap_base D hf
  c_mem b hb := by
    rw [Set.mem_singleton_iff] at hb ⊢; subst hb; exact sourceInv_base D hf
  η_const a ha t := by
    rw [Set.mem_singleton_iff] at ha; subst ha; exact sourceInvMapHomotopy_base D hf t
  ε_const b hb t := by
    rw [Set.mem_singleton_iff] at hb; subst hb; exact sourceMapInvHomotopy_base D hf t

end Based

end Source

/-! ### Based target homotopy equivalences -/

section Target

/-- `B : P(f'; y₀') → P(bf'; y₀)`, `(x', γ') ↦ (x', bγ')`, for `b y₀' = y₀`. -/
def targetMap {y₀' : Y'} {y₀ : Y} (f' : C(X', Y')) (b : C(Y', Y)) (hb : b y₀' = y₀) :
    C(pathFiber f' y₀', pathFiber (b.comp f') y₀) :=
  pathFiberMk (b.comp f') y₀ (pathFiberPt f' y₀')
    (((pathFiberFamily f' y₀').postcomp b).recast (fun _ => rfl) (fun _ => hb))

theorem targetMap_apply {y₀' : Y'} {y₀ : Y} (f' : C(X', Y')) (b : C(Y', Y)) (hb : b y₀' = y₀)
    (q : pathFiber f' y₀') : (targetMap f' b hb q).1 = (q.1.1, b.comp q.1.2) := rfl

variable {y₀' : Y'} {y₀ : Y} (f' : C(X', Y')) (D : BasedHtpyEquivData Y' Y y₀' y₀)

/-- The unit track `η_{f'x'}` over `P(bf'; y₀)`, from `d b f' x'` to `f' x'`. -/
abbrev targetUnitTrack :
    PathFamily (pathFiber (D.e.comp f') y₀) Y' (fun q => D.c (D.e (f' q.1.1)))
      (fun q => f' q.1.1) :=
  homotopyTrack D.η (f'.comp (pathFiberPt (D.e.comp f') y₀))

/-- The family `d γ` over `P(bf'; y₀)`, from `d b f' x'` to `y₀'`. -/
abbrev targetInvTail :
    PathFamily (pathFiber (D.e.comp f') y₀) Y' (fun q => D.c (D.e (f' q.1.1))) (fun _ => y₀') :=
  ((pathFiberFamily (D.e.comp f') y₀).postcomp D.c).recast (fun _ => rfl) (fun _ => D.c_base)

/-- The inverse `J : P(bf'; y₀) → P(f'; y₀')`, `(x', γ) ↦ (x', η̄_{f'x'} * (dγ))`. -/
def targetInv : C(pathFiber (D.e.comp f') y₀, pathFiber f' y₀') :=
  pathFiberMk f' y₀' (pathFiberPt (D.e.comp f') y₀)
    ((targetUnitTrack f' D).symm.trans (targetInvTail f' D))

theorem targetInv_fst (q : pathFiber (D.e.comp f') y₀) : (targetInv f' D q).1.1 = q.1.1 := rfl

theorem targetInv_path (q : pathFiber (D.e.comp f') y₀) (t : I) :
    (targetInv f' D q).1.2 t = ((targetUnitTrack f' D).symm.trans (targetInvTail f' D)).ev (q, t) :=
  rfl

/-! #### `J B ≃ 1` -/

/-- `η_{f'x'}` over `P(f'; y₀')`. -/
abbrev targetUnitTrack₁ :
    PathFamily (pathFiber f' y₀') Y' (fun q => D.c (D.e (f' q.1.1))) (fun q => f' q.1.1) :=
  homotopyTrack D.η (f'.comp (pathFiberPt f' y₀'))

/-- `d b γ'` over `P(f'; y₀')`. -/
abbrev targetDB :
    PathFamily (pathFiber f' y₀') Y' (fun q => D.c (D.e (f' q.1.1))) (fun _ => y₀') :=
  ((pathFiberFamily f' y₀').postcomp (D.c.comp D.e)).recast (fun _ => rfl)
    (fun _ => by rw [ContinuousMap.comp_apply, D.e_base, D.c_base])

theorem targetInv_comp_targetMap :
    (targetInv f' D).comp (targetMap f' D.e D.e_base) =
      pathFiberMk f' y₀' (pathFiberPt f' y₀')
        ((targetUnitTrack₁ f' D).symm.trans (targetDB f' D)) := rfl

/-- Naturality of `η` along `γ'`, with the constant terminal unit track:
`(d b γ') * const ≃ η_{f'x'} * γ'`. -/
def targetUnitSquare :
    PathFamilyHomotopy
      ((targetDB f' D).trans (PathFamily.const _ (targetDB f' D).continuous_target))
      ((targetUnitTrack₁ f' D).trans (pathFiberFamily f' y₀')) :=
  ofEv (naturality (F := ⟨fun w => D.c (D.e w.2), by fun_prop⟩)
      (G := ⟨fun w => w.2, by fun_prop⟩) ⟨fun w => D.η (w.2.2, w.2.1), by fun_prop⟩
      (fun _ x => D.η.apply_zero x) (fun _ x => D.η.apply_one x) (pathFiberFamily f' y₀'))
    (trans_ev_congr (fun _ _ => rfl) (fun _ t => (D.η_const y₀' rfl t).symm))
    (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl))

/-- The path-level homotopy `η̄_{f'x'} * (d b γ') ≃ γ'`. -/
def targetInvMapFamily :
    PathFamilyHomotopy ((targetUnitTrack₁ f' D).symm.trans (targetDB f' D))
      (pathFiberFamily f' y₀') :=
  ((PathFamilyHomotopy.refl _).transCongr
      ((rightUnitor _).symm.trans (targetUnitSquare f' D))).trans <|
    (assoc _ _ _).symm.trans <|
      ((symmTrans _).transCongr (PathFamilyHomotopy.refl _)).trans (leftUnitor _)

/-- The homotopy `J B ≃ 1`, keeping `x'` and all path endpoints fixed. -/
def targetInvMapHomotopy :
    ContinuousMap.Homotopy ((targetInv f' D).comp (targetMap f' D.e D.e_base))
      (ContinuousMap.id (pathFiber f' y₀')) :=
  (pathFiberHomotopy (pathFiberPt f' y₀') (targetInvMapFamily f' D)).cast
    (targetInv_comp_targetMap f' D).symm (pathFiberMk_family f' y₀')

theorem targetInvMapHomotopy_fst (s : I) (q : pathFiber f' y₀') :
    (targetInvMapHomotopy f' D (s, q)).1.1 = q.1.1 := rfl

/-! #### `B J ≃ 1` -/

/-- `b η_{f'x'}` over `P(bf'; y₀)`. -/
abbrev targetBUnit :
    PathFamily (pathFiber (D.e.comp f') y₀) Y (fun q => D.e (D.c (D.e (f' q.1.1))))
      (fun q => D.e (f' q.1.1)) :=
  (targetUnitTrack f' D).postcomp D.e

/-- The improved counit track `ε_{bf'x'}` over `P(bf'; y₀)`. -/
abbrev targetCounitTrack :
    PathFamily (pathFiber (D.e.comp f') y₀) Y (fun q => D.e (D.c (D.e (f' q.1.1))))
      (fun q => D.e (f' q.1.1)) :=
  homotopyTrack D.toHtpyEquivData.improvedCounit (D.e.comp (f'.comp (pathFiberPt _ _)))

/-- `b d γ` over `P(bf'; y₀)`. -/
abbrev targetBD :
    PathFamily (pathFiber (D.e.comp f') y₀) Y (fun q => D.e (D.c (D.e (f' q.1.1)))) (fun _ => y₀) :=
  ((pathFiberFamily (D.e.comp f') y₀).postcomp (D.e.comp D.c)).recast (fun _ => rfl)
    (fun _ => by rw [ContinuousMap.comp_apply, D.c_base, D.e_base])

theorem targetMap_comp_targetInv :
    (targetMap f' D.e D.e_base).comp (targetInv f' D) =
      pathFiberMk (D.e.comp f') y₀ (pathFiberPt (D.e.comp f') y₀)
        ((targetBUnit f' D).symm.trans (targetBD f' D)) := by
  refine ContinuousMap.ext fun q => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  refine (map_trans_ev D.e _ _ q t).trans (trans_ev_eq (fun _ => ?_) (fun _ => ?_) t) <;> rfl

/-- The triangle `ε_{bf'x'} ≃ b η_{f'x'}` over `P(bf'; y₀)`. -/
def targetTriangle : PathFamilyHomotopy (targetCounitTrack f' D) (targetBUnit f' D) :=
  ofEv (D.triangle.pullMap (f'.comp (pathFiberPt (D.e.comp f') y₀)) (ContinuousMap.id Y))
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Naturality of `ε` along `γ`, with the constant terminal counit track:
`(b d γ) * const ≃ ε_{bf'x'} * γ`. -/
def targetCounitSquare :
    PathFamilyHomotopy
      ((targetBD f' D).trans (PathFamily.const _ (targetBD f' D).continuous_target))
      ((targetCounitTrack f' D).trans (pathFiberFamily (D.e.comp f') y₀)) :=
  ofEv (naturality (F := ⟨fun w => D.e (D.c w.2), by fun_prop⟩)
      (G := ⟨fun w => w.2, by fun_prop⟩)
      ⟨fun w => D.toHtpyEquivData.improvedCounit (w.2.2, w.2.1), by fun_prop⟩
      (fun _ x => D.toHtpyEquivData.improvedCounit.apply_zero x)
      (fun _ x => D.toHtpyEquivData.improvedCounit.apply_one x)
      (pathFiberFamily (D.e.comp f') y₀))
    (trans_ev_congr (fun _ _ => rfl) (fun _ t => (D.improvedCounit_base t).symm))
    (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl))

/-- The path-level homotopy `(b η_{f'x'})‾ * (b d γ) ≃ γ`. -/
def targetMapInvFamily :
    PathFamilyHomotopy ((targetBUnit f' D).symm.trans (targetBD f' D))
      (pathFiberFamily (D.e.comp f') y₀) :=
  ((targetTriangle f' D).symm.symmCongr.transCongr
      ((rightUnitor _).symm.trans (targetCounitSquare f' D))).trans <|
    (assoc _ _ _).symm.trans <|
      ((symmTrans _).transCongr (PathFamilyHomotopy.refl _)).trans (leftUnitor _)

/-- The homotopy `B J ≃ 1`, keeping `x'` and all path endpoints fixed. -/
def targetMapInvHomotopy :
    ContinuousMap.Homotopy ((targetMap f' D.e D.e_base).comp (targetInv f' D))
      (ContinuousMap.id (pathFiber (D.e.comp f') y₀)) :=
  (pathFiberHomotopy (pathFiberPt (D.e.comp f') y₀) (targetMapInvFamily f' D)).cast
    (targetMap_comp_targetInv f' D).symm (pathFiberMk_family (D.e.comp f') y₀)

theorem targetMapInvHomotopy_fst (s : I) (q : pathFiber (D.e.comp f') y₀) :
    (targetMapInvHomotopy f' D (s, q)).1.1 = q.1.1 := rfl

/-- `B` with its explicit inverse `J` and inverse homotopies. -/
def targetData : HtpyEquivData (pathFiber f' y₀') (pathFiber (D.e.comp f') y₀) where
  e := targetMap f' D.e D.e_base
  c := targetInv f' D
  η := targetInvMapHomotopy f' D
  ε := targetMapInvHomotopy f' D

/-! #### Based `f'` -/

section Based

variable {f'} {x₀' : X'} (hf : f' x₀' = y₀')

include hf in
theorem target_comp_base : (D.e.comp f') x₀' = y₀ := by
  rw [ContinuousMap.comp_apply, hf, D.e_base]

theorem targetMap_base :
    targetMap f' D.e D.e_base (pathFiberBase f' hf) =
      pathFiberBase (D.e.comp f') (target_comp_base D hf) :=
  pathFiber_eq_base _ rfl fun _ => D.e_base

theorem targetUnitTrack_constOn :
    (targetUnitTrack f' D).ConstOn {pathFiberBase (D.e.comp f') (target_comp_base D hf)}
      (fun _ => y₀') := by
  rintro q rfl t
  change D.η (t, f' x₀') = y₀'
  rw [hf]; exact D.η_const y₀' rfl t

theorem targetInv_base :
    targetInv f' D (pathFiberBase (D.e.comp f') (target_comp_base D hf)) = pathFiberBase f' hf :=
  pathFiber_eq_base hf rfl fun t =>
    PathFamily.ConstOn.trans (targetUnitTrack_constOn D hf).symm
      (fun q hq t => by rcases hq; exact D.c_base) _ rfl t

/-- Based clause: `J B ≃ 1` fixes the chosen constant-path point. -/
theorem targetInvMapHomotopy_base (s : I) :
    targetInvMapHomotopy f' D (s, pathFiberBase f' hf) = pathFiberBase f' hf := by
  have hη : (targetUnitTrack₁ f' D).ConstOn {pathFiberBase f' hf} (fun _ => y₀') := by
    rintro q rfl t
    change D.η (t, f' x₀') = y₀'
    rw [hf]; exact D.η_const y₀' rfl t
  have hdb : (targetDB f' D).ConstOn {pathFiberBase f' hf} (fun _ => y₀') := by
    rintro q rfl t
    change D.c (D.e y₀') = y₀'
    rw [D.e_base, D.c_base]
  have hγ := pathFiberFamily_constOn (y₀ := y₀') hf
  have hsq : (targetUnitSquare f' D).ConstOn {pathFiberBase f' hf} (fun _ => y₀') :=
    ConstOn.ofEv (ConstOn.naturality (fun q hq t => by rcases hq; exact hf.symm)
      (fun q hq t => by
        rcases hq
        change D.η (t, f' x₀') = y₀'
        rw [hf]; exact D.η_const y₀' rfl t)) _ _
  have hK : (targetInvMapFamily f' D).ConstOn {pathFiberBase f' hf} (fun _ => y₀') :=
    ((ConstOn.refl hη.symm).transCongr ((ConstOn.rightUnitor hdb).symm.trans hsq)).trans <|
      (ConstOn.assoc hη.symm hη hγ).symm.trans <|
      ((ConstOn.symmTrans hη).transCongr (ConstOn.refl hγ)).trans (ConstOn.leftUnitor hγ)
  exact pathFiberHomotopy_base hf _ _ rfl hK s

/-- Based clause: `B J ≃ 1` fixes the chosen constant-path point. -/
theorem targetMapInvHomotopy_base (s : I) :
    targetMapInvHomotopy f' D (s, pathFiberBase (D.e.comp f') (target_comp_base D hf)) =
      pathFiberBase (D.e.comp f') (target_comp_base D hf) := by
  set z := pathFiberBase (D.e.comp f') (target_comp_base D hf)
  have htri : (targetTriangle f' D).ConstOn {z} (fun _ => y₀) := by
    rintro q rfl t s
    change D.triangle.ev (f' x₀', t, s) = y₀
    rw [hf]; exact BasedHtpyEquivData.triangle_based D t s
  have hε : (targetCounitTrack f' D).ConstOn {z} (fun _ => y₀) := by
    rintro q rfl t
    change D.toHtpyEquivData.improvedCounit (t, D.e (f' x₀')) = y₀
    rw [hf, D.e_base]; exact D.improvedCounit_base t
  have hbd : (targetBD f' D).ConstOn {z} (fun _ => y₀) := by
    rintro q rfl t
    change D.e (D.c y₀) = y₀
    rw [D.c_base, D.e_base]
  have hγ := pathFiberFamily_constOn (target_comp_base D hf)
  have hsq : (targetCounitSquare f' D).ConstOn {z} (fun _ => y₀) :=
    ConstOn.ofEv (ConstOn.naturality
      (fun q hq t => by rcases hq; exact (target_comp_base D hf).symm)
      (fun q hq t => by
        rcases hq
        change D.toHtpyEquivData.improvedCounit (t, D.e (f' x₀')) = y₀
        rw [hf, D.e_base]; exact D.improvedCounit_base t)) _ _
  have hK : (targetMapInvFamily f' D).ConstOn {z} (fun _ => y₀) :=
    ((ConstOn.symmCongr (ConstOn.symm htri)).transCongr
        ((ConstOn.rightUnitor hbd).symm.trans hsq)).trans <|
      (ConstOn.assoc hε.symm hε hγ).symm.trans <|
      ((ConstOn.symmTrans hε).transCongr (ConstOn.refl hγ)).trans (ConstOn.leftUnitor hγ)
  exact pathFiberHomotopy_base (target_comp_base D hf) (pathFiberPt (D.e.comp f') y₀)
    (targetMapInvFamily f' D) rfl hK s

/-- Based `mapping-path-target-homotopy-equivalence`: for based `f'`, `B` and `J` are based and
both inverse homotopies fix the chosen constant-path point. -/
def targetBasedData :
    BasedHtpyEquivData (pathFiber f' y₀') (pathFiber (D.e.comp f') y₀) (pathFiberBase f' hf)
      (pathFiberBase (D.e.comp f') (target_comp_base D hf)) where
  toHtpyEquivData := targetData f' D
  e_mem a ha := by
    rw [Set.mem_singleton_iff] at ha ⊢; subst ha; exact targetMap_base D hf
  c_mem b hb := by
    rw [Set.mem_singleton_iff] at hb ⊢; subst hb; exact targetInv_base D hf
  η_const a ha t := by
    rw [Set.mem_singleton_iff] at ha; subst ha; exact targetInvMapHomotopy_base D hf t
  ε_const b hb t := by
    rw [Set.mem_singleton_iff] at hb; subst hb; exact targetMapInvHomotopy_base D hf t

end Based

end Target

end StableAdams.ArithmeticFractureSquare.PathModels

end

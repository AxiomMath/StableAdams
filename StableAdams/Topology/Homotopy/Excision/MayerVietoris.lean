module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeSuspension
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeTransposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative Mayer–Vietoris sequence of homotopy groups

Exact connecting maps with their suspension sign, on the actual public cube groups.

A strict pointed square `A → C`, `A ⊆ B`, `B → D`, `C ⊆ D` with `A`, `C` the actual subspaces of
`B = X`, `D = Y` is the same thing as a based map of pairs `g : (X, A, a) → (Y, C, c)`: the
square is `g ∘ i = h ∘ f` literally, with `f = g|_A` (`g.subspaceMap`), `i : A ⊆ X`, `h : C ⊆ Y`.
The pushout property of the square is never used (the argument only uses the pair sequences and
the stated excision hypotheses), so the main statements hold for every such square.

For `d = n + 3 ≥ 3`, with `e_d = g_* : π_d(X, A) → π_d(Y, C)` bijective and `e_{d+1}` surjective,
and `δ = ∂ ∘ e_d⁻¹ ∘ j_D` (`mvDelta`), the sequence (written additively, the groups being abelian)

`A_d --(i_*, -f_*)--> B_d ⊕ C_d --(g_* + h_*)--> D_d --δ--> A_{d-1} --(i_*, -f_*)--> B_{d-1} ⊕ C_{d-1}`

is exact at the three middle positions (`mv_exact_BC`, `mv_exact_D`, `mv_exact_A`); `δ` is
natural under strict maps of squares (`mvDelta_natural`); and
under the suspended excision hypothesis `δ_Σ ∘ S_abs = -(ΣA ⊆ ΣX)_* ∘ S_abs ∘ δ`
(`mvDelta_suspension`), where `S_abs` on `A_{d-1}` lands in `π_d(Σ A)` and is read in the
suspended subspace `Σ A ⊆ Σ X` (`suspSub`) through the actual inclusion `suspIncl` (the
convention of `ordered-absolute-relative-suspension`, `bdHom_comp_sRelHom`).
-/

open scoped unitInterval Topology Topology.Homotopy

universe u v u' v'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp
open CategoryTheory

section Square

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {C : Set Y} {a : A} {c : C}

/-- `i_* : π_(m+1) A → π_(m+1) X`, the inclusion of the actual subspace. -/
abbrev iA (m : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) :=
  RelHomotopyGroup.iStarHom m X A a

/-- `f_* : π_(m+1) A → π_(m+1) C` for `f = g|_A`. -/
abbrev fA (m : ℕ) (g : BasedPairMap A C a c) : π_ (m + 1) A a →* π_ (m + 1) C c :=
  HomotopyGroup.mapHom g.subspaceMap g.subspaceMap_basepoint

/-- `g_* : π_(m+1) X → π_(m+1) Y`. -/
abbrev gX (m : ℕ) (g : BasedPairMap A C a c) : π_ (m + 1) X (a : X) →* π_ (m + 1) Y (c : Y) :=
  HomotopyGroup.mapHom g.toContinuousMap g.map_basepoint'

/-- **`(i_*, -f_*) : A_{m+2} → B_{m+2} ⊕ C_{m+2}`** (additively; `m + 2 ≥ 2`). -/
def mvPhi (m : ℕ) (g : BasedPairMap A C a c) :
    Additive (π_ (m + 2) A a) →+ Additive (π_ (m + 2) X (a : X)) × Additive (π_ (m + 2) C c) :=
  (MonoidHom.toAdditive (iA (m + 1) X A a)).prod (-(MonoidHom.toAdditive (fA (m + 1) g)))

/-- **`g_* + h_* : B_{m+2} ⊕ C_{m+2} → D_{m+2}`**. -/
def mvPsi (m : ℕ) (g : BasedPairMap A C a c) :
    Additive (π_ (m + 2) X (a : X)) × Additive (π_ (m + 2) C c) →+ Additive (π_ (m + 2) Y (c : Y)) :=
  (MonoidHom.toAdditive (gX (m + 1) g)).coprod (MonoidHom.toAdditive (iA (m + 1) Y C c))

theorem mvPhi_apply (m : ℕ) (g : BasedPairMap A C a c) (x : Additive (π_ (m + 2) A a)) :
    mvPhi m g x = (Additive.ofMul (iA (m + 1) X A a x.toMul),
      -Additive.ofMul (fA (m + 1) g x.toMul)) := rfl

theorem mvPsi_apply (m : ℕ) (g : BasedPairMap A C a c)
    (y : Additive (π_ (m + 2) X (a : X)) × Additive (π_ (m + 2) C c)) :
    mvPsi m g y = Additive.ofMul (gX (m + 1) g y.1.toMul) + Additive.ofMul (iA (m + 1) Y C c y.2.toMul) :=
  rfl

/-- The pair map `e_{n+3} = g_*` on relative groups. -/
abbrev eRel (n : ℕ) (g : BasedPairMap A C a c) := RelHomotopyGroup.mapHom (n + 1) g

/-- **The connecting map** `δ = ∂ ∘ e_d⁻¹ ∘ j_D : π_(n+3) Y → π_(n+2) A`, for `e_d` bijective. -/
def mvDeltaHom (n : ℕ) (g : BasedPairMap A C a c) (he : Function.Bijective (eRel n g)) :
    π_ (n + 3) Y (c : Y) →* π_ (n + 2) A a :=
  (RelHomotopyGroup.bdHom (n + 1) X A a).comp
    ((MulEquiv.ofBijective (eRel n g) he).symm.toMonoidHom.comp
      (RelHomotopyGroup.jStarHom (n + 1) Y C c))

/-- `δ`, additively. -/
def mvDelta (n : ℕ) (g : BasedPairMap A C a c) (he : Function.Bijective (eRel n g)) :
    Additive (π_ (n + 3) Y (c : Y)) →+ Additive (π_ (n + 2) A a) :=
  MonoidHom.toAdditive (mvDeltaHom n g he)

theorem mvDeltaHom_apply (n : ℕ) (g : BasedPairMap A C a c) (he : Function.Bijective (eRel n g))
    (z : π_ (n + 3) Y (c : Y)) :
    mvDeltaHom n g he z = RelHomotopyGroup.bdHom (n + 1) X A a
      ((MulEquiv.ofBijective (eRel n g) he).symm (RelHomotopyGroup.jStarHom (n + 1) Y C c z)) :=
  rfl

/-! ### The commutation identities used below -/

/-- The strict square: `g_* i_* = h_* f_*`. -/
theorem gX_iA (m : ℕ) (g : BasedPairMap A C a c) (x : π_ (m + 1) A a) :
    gX m g (iA m X A a x) = iA m Y C c (fA m g x) :=
  DFunLike.congr_fun (RelHomotopyGroup.mapHom_comp_iStarHom m g) x

theorem jD_gX (n : ℕ) (g : BasedPairMap A C a c) (x : π_ (n + 2) X (a : X)) :
    RelHomotopyGroup.jStarHom n Y C c (gX (n + 1) g x) =
      RelHomotopyGroup.mapHom n g (RelHomotopyGroup.jStarHom n X A a x) :=
  (DFunLike.congr_fun (RelHomotopyGroup.mapHom_comp_jStarHom n g) x).symm

theorem bd_e (n : ℕ) (g : BasedPairMap A C a c) (r : π_rel (n + 2) X A a) :
    RelHomotopyGroup.bdHom n Y C c (RelHomotopyGroup.mapHom n g r) =
      fA n g (RelHomotopyGroup.bdHom n X A a r) :=
  DFunLike.congr_fun (RelHomotopyGroup.bdHom_comp_mapHom n g) r

theorem j_i (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) (x : π_ (n + 2) A a) :
    RelHomotopyGroup.jStarHom n X A a (iA (n + 1) X A a x) = 1 :=
  ((RelHomotopyGroup.mulExact_iStarHom_jStarHom n X A a) _).2 ⟨x, rfl⟩

theorem bd_j (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) (x : π_ (n + 2) X (a : X)) :
    RelHomotopyGroup.bdHom n X A a (RelHomotopyGroup.jStarHom n X A a x) = 1 :=
  ((RelHomotopyGroup.mulExact_jStarHom_bdHom n X A a) _).2 ⟨x, rfl⟩

theorem i_bd (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) (x : π_rel (n + 2) X A a) :
    iA n X A a (RelHomotopyGroup.bdHom n X A a x) = 1 :=
  ((RelHomotopyGroup.mulExact_bdHom_iStarHom n X A a) _).2 ⟨x, rfl⟩

theorem e_symm_eq_iff {n : ℕ} {g : BasedPairMap A C a c} (he : Function.Bijective (eRel n g))
    (z : π_rel (n + 3) Y C c) (r : π_rel (n + 3) X A a) :
    (MulEquiv.ofBijective (eRel n g) he).symm z = r ↔ eRel n g r = z := by
  rw [MulEquiv.symm_apply_eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-! ### Exactness -/

/-- **Exactness at `B_d ⊕ C_d`** (uses `e_d` injective and `e_{d+1}` surjective). -/
theorem mv_exact_BC (n : ℕ) (g : BasedPairMap A C a c)
    (he : Function.Bijective (eRel n g))
    (he' : Function.Surjective (RelHomotopyGroup.mapHom (n + 2) g)) :
    Function.Exact (mvPhi (n + 1) g) (mvPsi (n + 1) g) := by
  rintro ⟨b, c'⟩
  constructor
  · intro h
    -- `g_* b · h_* c' = 1`
    have h1 : gX (n + 2) g b.toMul * iA (n + 2) Y C c c'.toMul = 1 := by
      have := congrArg Additive.toMul h
      simpa [mvPsi_apply] using this
    -- `j_D (g_* b) = 1`
    have h2 : RelHomotopyGroup.jStarHom (n + 1) Y C c (gX (n + 2) g b.toMul) = 1 := by
      have := congrArg (RelHomotopyGroup.jStarHom (n + 1) Y C c) h1
      rwa [map_mul, j_i, mul_one, map_one] at this
    rw [jD_gX] at h2
    have h3 : RelHomotopyGroup.jStarHom (n + 1) X A a b.toMul = 1 :=
      he.1 (h2.trans (map_one _).symm)
    obtain ⟨a₁, ha₁⟩ := ((RelHomotopyGroup.mulExact_iStarHom_jStarHom (n + 1) X A a) _).1 h3
    -- `h_* (f_* a₁ · c') = 1`
    have h4 : iA (n + 2) Y C c (fA (n + 2) g a₁ * c'.toMul) = 1 := by
      rw [map_mul, ← gX_iA, ha₁, h1]
    obtain ⟨s, hs⟩ := ((RelHomotopyGroup.mulExact_bdHom_iStarHom (n + 2) Y C c) _).1 h4
    obtain ⟨r, rfl⟩ := he' s
    refine ⟨Additive.ofMul (a₁ * (RelHomotopyGroup.bdHom (n + 2) X A a r)⁻¹), ?_⟩
    rw [mvPhi_apply]
    refine Prod.ext ?_ ?_
    · change Additive.ofMul (iA (n + 2) X A a (a₁ * _)) = b
      rw [map_mul, map_inv, i_bd, inv_one, mul_one, ha₁]
      rfl
    · change -Additive.ofMul (fA (n + 2) g (a₁ * _)) = c'
      rw [bd_e] at hs
      rw [map_mul, map_inv, hs, mul_inv_rev, mul_comm _ (fA (n + 2) g a₁)⁻¹, mul_inv_cancel_left,
        ofMul_inv, neg_neg]
      rfl
  · rintro ⟨x, hx⟩
    rw [← hx, mvPhi_apply, mvPsi_apply]
    change Additive.ofMul (gX (n + 2) g (iA (n + 2) X A a x.toMul)) +
      Additive.ofMul (iA (n + 2) Y C c (fA (n + 2) g x.toMul)⁻¹) = 0
    rw [gX_iA, map_inv, ofMul_inv, add_neg_cancel]

/-- **Exactness at `D_d`**. -/
theorem mv_exact_D (n : ℕ) (g : BasedPairMap A C a c) (he : Function.Bijective (eRel n g)) :
    Function.Exact (mvPsi (n + 1) g) (mvDelta n g he) := by
  intro z
  constructor
  · intro h
    have h1 : mvDeltaHom n g he z.toMul = 1 := congrArg Additive.toMul h
    rw [mvDeltaHom_apply] at h1
    obtain ⟨b, hb⟩ := ((RelHomotopyGroup.mulExact_jStarHom_bdHom (n + 1) X A a) _).1 h1
    rw [eq_comm, e_symm_eq_iff, ← jD_gX] at hb
    have h2 : RelHomotopyGroup.jStarHom (n + 1) Y C c (z.toMul * (gX (n + 2) g b)⁻¹) = 1 := by
      rw [map_mul, map_inv, hb, mul_inv_cancel]
    obtain ⟨c', hc'⟩ := ((RelHomotopyGroup.mulExact_iStarHom_jStarHom (n + 1) Y C c) _).1 h2
    refine ⟨(Additive.ofMul b, Additive.ofMul c'), ?_⟩
    rw [mvPsi_apply]
    change Additive.ofMul (gX (n + 2) g b * iA (n + 2) Y C c c') = z
    rw [hc', mul_comm, inv_mul_cancel_right]
    rfl
  · rintro ⟨⟨b, c'⟩, rfl⟩
    rw [mvPsi_apply, map_add]
    change Additive.ofMul (mvDeltaHom n g he (gX (n + 2) g b.toMul)) +
      Additive.ofMul (mvDeltaHom n g he (iA (n + 2) Y C c c'.toMul)) = 0
    rw [mvDeltaHom_apply, mvDeltaHom_apply, j_i, map_one, map_one, ofMul_one, add_zero, jD_gX]
    have : (MulEquiv.ofBijective (eRel n g) he).symm
        (eRel n g (RelHomotopyGroup.jStarHom (n + 1) X A a b.toMul)) =
          RelHomotopyGroup.jStarHom (n + 1) X A a b.toMul :=
      (MulEquiv.ofBijective (eRel n g) he).symm_apply_apply _
    rw [this, bd_j]
    rfl

/-- **Exactness at `A_{d-1}`**. -/
theorem mv_exact_A (n : ℕ) (g : BasedPairMap A C a c) (he : Function.Bijective (eRel n g)) :
    Function.Exact (mvDelta n g he) (mvPhi n g) := by
  intro x
  constructor
  · intro h
    rw [mvPhi_apply, Prod.ext_iff] at h
    have hi : iA (n + 1) X A a x.toMul = 1 := congrArg Additive.toMul h.1
    have hf : fA (n + 1) g x.toMul = 1 := by
      have := congrArg Additive.toMul (neg_eq_zero.1 h.2)
      exact this
    obtain ⟨r, hr⟩ := ((RelHomotopyGroup.mulExact_bdHom_iStarHom (n + 1) X A a) _).1 hi
    have h1 : RelHomotopyGroup.bdHom (n + 1) Y C c (eRel n g r) = 1 := by
      rw [bd_e, hr, hf]
    obtain ⟨z, hz⟩ := ((RelHomotopyGroup.mulExact_jStarHom_bdHom (n + 1) Y C c) _).1 h1
    refine ⟨Additive.ofMul z, ?_⟩
    change Additive.ofMul (mvDeltaHom n g he z) = x
    rw [mvDeltaHom_apply, (e_symm_eq_iff he _ r).2 hz.symm, hr]
    rfl
  · rintro ⟨z, rfl⟩
    rw [mvPhi_apply]
    change (Additive.ofMul (iA (n + 1) X A a (mvDeltaHom n g he z.toMul)),
      -Additive.ofMul (fA (n + 1) g (mvDeltaHom n g he z.toMul))) = 0
    rw [mvDeltaHom_apply, i_bd, ← bd_e]
    have : eRel n g ((MulEquiv.ofBijective (eRel n g) he).symm
        (RelHomotopyGroup.jStarHom (n + 1) Y C c z.toMul)) =
          RelHomotopyGroup.jStarHom (n + 1) Y C c z.toMul :=
      (MulEquiv.ofBijective (eRel n g) he).apply_symm_apply _
    rw [this, bd_j]
    rfl

end Square

/-! ### Naturality under strict maps of squares -/

section Natural

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {C : Set Y} {a : A} {c : C}
  {X' : Type u'} {Y' : Type v'} [TopologicalSpace X'] [TopologicalSpace Y']
  {A' : Set X'} {C' : Set Y'} {a' : A'} {c' : C'}
  (g : BasedPairMap A C a c) (g' : BasedPairMap A' C' a' c')
  (FB : BasedPairMap A A' a a') (FD : BasedPairMap C C' c c')

/-- **Naturality of `δ`** (cancellation of the bijective pair maps). -/
theorem mvDelta_natural (n : ℕ) (hsq : g'.comp FB = FD.comp g)
    (he : Function.Bijective (eRel n g)) (he' : Function.Bijective (eRel n g')) :
    (MonoidHom.toAdditive (fA (n + 1) FB)).comp (mvDelta n g he) =
      (mvDelta n g' he').comp (MonoidHom.toAdditive (gX (n + 2) FD)) := by
  refine AddMonoidHom.ext fun z => ?_
  change Additive.ofMul (fA (n + 1) FB (mvDeltaHom n g he z.toMul)) =
    Additive.ofMul (mvDeltaHom n g' he' (gX (n + 2) FD z.toMul))
  congr 1
  set w := (MulEquiv.ofBijective (eRel n g) he).symm
    (RelHomotopyGroup.jStarHom (n + 1) Y C c z.toMul) with hw
  have hew : eRel n g w = RelHomotopyGroup.jStarHom (n + 1) Y C c z.toMul :=
    (MulEquiv.ofBijective (eRel n g) he).apply_symm_apply _
  have hcomp : eRel n g' (RelHomotopyGroup.mapHom (n + 1) FB w) =
      RelHomotopyGroup.mapHom (n + 1) FD (eRel n g w) := by
    change RelHomotopyGroup.mapHom (n + 1) g' (RelHomotopyGroup.mapHom (n + 1) FB w) =
      RelHomotopyGroup.mapHom (n + 1) FD (RelHomotopyGroup.mapHom (n + 1) g w)
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, RelHomotopyGroup.mapHom_comp,
      RelHomotopyGroup.mapHom_comp, hsq]
  rw [mvDeltaHom_apply, mvDeltaHom_apply, ← hw, ← bd_e, jD_gX, ← hew, ← hcomp]
  congr 1
  exact ((MulEquiv.ofBijective (eRel n g') he').symm_apply_apply _).symm

end Natural

/-! ### The suspension sign -/

section Suspension

variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {C : Set Y} {a : A} {c : C}

/-- `(Σ A ⊆ Σ X)_* ∘ S_abs : π_(n+2) A → π_(n+3) (Σ A ⊆ Σ X)`. -/
def sAbsSub (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) :
    π_ (n + 2) A a →* π_ (n + 3) (suspSub A (a : X)) (suspPt a) :=
  (HomotopyGroup.mapHom (suspIncl A a) (suspIncl_pt A a)).comp (sAbsHom (x₀ := a) (n + 1))

/-- **The suspension sign**: if the suspended pair map `Σ g` is bijective in relative degree
`n + 4`, then `δ_Σ ∘ S_abs = (S_abs ∘ δ)⁻¹`, i.e. `δ_Σ S_abs = -S_abs δ` additively. -/
theorem mvDelta_suspension (n : ℕ) (g : BasedPairMap A C a c)
    (he : Function.Bijective (eRel n g))
    (heS : Function.Bijective (eRel (n + 1) (suspPairMap g))) (z : π_ (n + 3) Y (c : Y)) :
    mvDeltaHom (n + 1) (suspPairMap g) heS (sAbsHom (x₀ := (c : Y)) (n + 2) z) =
      (sAbsSub n X A a (mvDeltaHom n g he z))⁻¹ := by
  set w := (MulEquiv.ofBijective (eRel n g) he).symm
    (RelHomotopyGroup.jStarHom (n + 1) Y C c z) with hw
  have hew : eRel n g w = RelHomotopyGroup.jStarHom (n + 1) Y C c z :=
    (MulEquiv.ofBijective (eRel n g) he).apply_symm_apply _
  -- `j S_abs z = (S_rel j z)⁻¹`
  have hj : RelHomotopyGroup.jStarHom (n + 2) (Susp (c : Y)) (suspSub C (c : Y)) (suspPt c)
      (sAbsHom (x₀ := (c : Y)) (n + 2) z) =
        (sRelHom (a := c) (n + 1) (RelHomotopyGroup.jStarHom (n + 1) Y C c z))⁻¹ :=
    jStar_sAbs_eq_inv (A := C) (a := c) (n + 2) z
  -- `e_Σ S_rel = S_rel e`
  have hnat : eRel (n + 1) (suspPairMap g) (sRelHom (a := a) (n + 1) w) =
      sRelHom (a := c) (n + 1) (eRel n g w) :=
    DFunLike.congr_fun (sRelHom_natural (n + 1) g) w
  have hsymm : (MulEquiv.ofBijective (eRel (n + 1) (suspPairMap g)) heS).symm
      (RelHomotopyGroup.jStarHom (n + 2) (Susp (c : Y)) (suspSub C (c : Y)) (suspPt c)
        (sAbsHom (x₀ := (c : Y)) (n + 2) z)) = (sRelHom (a := a) (n + 1) w)⁻¹ := by
    rw [MulEquiv.symm_apply_eq, MulEquiv.ofBijective_apply, map_inv, hnat, hew, hj]
  have hL : mvDeltaHom (n + 1) (suspPairMap g) heS (sAbsHom (x₀ := (c : Y)) (n + 2) z) =
      RelHomotopyGroup.bdHom (n + 2) (Susp (a : X)) (suspSub A (a : X)) (suspPt a)
        ((MulEquiv.ofBijective (eRel (n + 1) (suspPairMap g)) heS).symm
          (RelHomotopyGroup.jStarHom (n + 2) (Susp (c : Y)) (suspSub C (c : Y)) (suspPt c)
            (sAbsHom (x₀ := (c : Y)) (n + 2) z))) := rfl
  rw [hL, hsymm, map_inv, mvDeltaHom_apply, ← hw]
  congr 1
  exact DFunLike.congr_fun (bdHom_comp_sRelHom (A := A) (a := a) (n + 1)) w

/-- The suspension sign, additively: `δ_Σ S_abs = -S_abs δ`. -/
theorem mvDelta_suspension_additive (n : ℕ) (g : BasedPairMap A C a c)
    (he : Function.Bijective (eRel n g))
    (heS : Function.Bijective (eRel (n + 1) (suspPairMap g))) (z : π_ (n + 3) Y (c : Y)) :
    mvDelta (n + 1) (suspPairMap g) heS (Additive.ofMul (sAbsHom (x₀ := (c : Y)) (n + 2) z)) =
      -Additive.ofMul (sAbsSub n X A a (mvDelta n g he (Additive.ofMul z)).toMul) := by
  rw [← ofMul_inv]
  exact congrArg Additive.ofMul (mvDelta_suspension n g he heS z)

end Suspension

end StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV

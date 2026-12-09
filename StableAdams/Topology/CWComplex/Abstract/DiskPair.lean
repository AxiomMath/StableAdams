module

public import Mathlib.Topology.CWComplex.Abstract.Basic

@[expose] public section

/-!
# The disk pair as a categorical relative CW complex

The boundary inclusion `∂𝔻 n ⟶ 𝔻 n` carries a `TopCat.RelativeCWComplex` structure: its skeletal
tower is `∂𝔻 n` in degrees `≤ n` and `𝔻 n` above, realized as subspaces of `𝔻 n`; one `n`-cell is
attached at step `n` and no cells at the other steps. For `n = 0`, `∂𝔻 0` is empty and `𝔻 0` is a
point: a zero-cell.
-/

open CategoryTheory Limits HomotopicalAlgebra Topology Set TopCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

section DiskPair

variable (n : ℕ)

/-- The `k`-th skeleton of the disk pair, as a subset of `𝔻 n`: the boundary for `k ≤ n`, and
everything for `k > n`. -/
def diskStageSet (k : ℕ) : Set (𝔻 n : TopCat.{u}) :=
  {x | k ≤ n → x ∈ range (diskBoundaryInclusion.{u} n)}

theorem diskStageSet_mono {k l : ℕ} (h : k ≤ l) :
    diskStageSet.{u} n k ⊆ diskStageSet.{u} n l :=
  fun _ hx hl => hx (h.trans hl)

/-- The skeletal tower of the disk pair. -/
def diskStage : ℕ ⥤ TopCat.{u} where
  obj k := TopCat.of (diskStageSet.{u} n k)
  map {_ _} h := TopCat.ofHom
    ⟨Set.inclusion (diskStageSet_mono n (leOfHom h)), continuous_inclusion _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusions of the skeleta into `𝔻 n`. -/
def diskStageIncl : diskStage.{u} n ⟶ (Functor.const ℕ).obj (𝔻 n) where
  app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  naturality _ _ _ := rfl

theorem diskStage_cocone_app (s : Cocone (diskStage.{u} n)) {k l : ℕ} (h : k ≤ l)
    (x : diskStageSet.{u} n k) :
    s.ι.app l ⟨x.1, diskStageSet_mono n h x.2⟩ = s.ι.app k x :=
  ConcreteCategory.congr_hom (s.w (homOfLE h)) x

/-- `𝔻 n` is the colimit of the skeletal tower. -/
def diskStageIsColimit : IsColimit (Cocone.mk (𝔻 n) (diskStageIncl.{u} n)) where
  desc s := TopCat.ofHom ((s.ι.app (n + 1)).hom.comp
    ⟨fun x => ⟨x, fun h => absurd h (Nat.not_succ_le_self n)⟩, by fun_prop⟩)
  fac s k := by
    ext x
    exact (diskStage_cocone_app n s (le_max_left (n + 1) k) ⟨x.1, _⟩).symm.trans
      (diskStage_cocone_app n s (le_max_right (n + 1) k) x)
  uniq s m hm := by
    ext x
    exact ConcreteCategory.congr_hom (hm (n + 1))
      ⟨x, fun h => absurd h (Nat.not_succ_le_self n)⟩

/-- In degrees `k ≤ n` the skeleton is the boundary. -/
def boundaryHomeo (k : ℕ) (hk : k ≤ n) : diskStageSet.{u} n k ≃ₜ (∂𝔻 n : TopCat.{u}) where
  toFun x := ULift.up ⟨x.1.down.1, by
    obtain ⟨z, hz⟩ := x.2 hk
    rw [← hz]
    exact z.down.2⟩
  invFun z := ⟨diskBoundaryInclusion n z, fun _ => ⟨z, rfl⟩⟩
  left_inv _ := rfl
  right_inv z := rfl
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)
  continuous_invFun := (diskBoundaryInclusion n).hom.continuous.subtype_mk _

/-- In degrees `k > n` the skeleton is the whole disk. -/
def fullHomeo (k : ℕ) (hk : n < k) : diskStageSet.{u} n k ≃ₜ (𝔻 n : TopCat.{u}) where
  toFun x := x.1
  invFun x := ⟨x, fun h => absurd h (not_le.2 hk)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- No cells are attached at a step `k ≠ n`. -/
def diskNoCells (k : ℕ) (hk : k ≠ n) :
    AttachCells.{u} (RelativeCWComplex.basicCell k)
      ((diskStage.{u} n).map (homOfLE (Order.le_succ k))) := by
  have hsub : diskStageSet.{u} n (Order.succ k) ⊆ diskStageSet.{u} n k := by
    intro x hx hkn
    exact hx (by rw [Order.succ_eq_add_one]; omega)
  have : IsIso ((diskStage.{u} n).map (homOfLE (Order.le_succ k))) :=
    ⟨⟨TopCat.ofHom ⟨Set.inclusion hsub, continuous_inclusion _⟩, rfl, rfl⟩⟩
  let e : TopCat.{u} := TopCat.of PEmpty.{u + 1}
  let toAny : ∀ T : TopCat.{u}, e ⟶ T := fun T => TopCat.ofHom ⟨fun z => z.elim, by fun_prop⟩
  have : IsIso (𝟙 e) := IsIso.id e
  have hext : ∀ {T : TopCat.{u}} (f g : e ⟶ T), f = g := fun f g => by ext z; exact z.elim
  exact
    { ι := PEmpty.{u + 1}
      π := fun z => z.elim
      cofan₁ := Cofan.mk e fun z => z.elim
      cofan₂ := Cofan.mk e fun z => z.elim
      isColimit₁ := Cofan.IsColimit.mk _ (fun s => toAny s.pt) (fun _ z => z.elim)
        (fun _ _ _ => hext _ _)
      isColimit₂ := Cofan.IsColimit.mk _ (fun s => toAny s.pt) (fun _ z => z.elim)
        (fun _ _ _ => hext _ _)
      m := 𝟙 e
      hm := fun z => z.elim
      g₁ := toAny _
      g₂ := toAny _
      isPushout := IsPushout.of_vert_isIso ⟨hext _ _⟩ }

/-- One `n`-cell is attached at step `n`. -/
def diskOneCell (k : ℕ) (hk : k = n) :
    AttachCells.{u} (RelativeCWComplex.basicCell k)
      ((diskStage.{u} n).map (homOfLE (Order.le_succ k))) := by
  subst hk
  exact
    { ι := PUnit.{u + 1}
      π := fun _ => ()
      cofan₁ := Cofan.mk (∂𝔻 k) fun _ : PUnit.{u + 1} => (Iso.refl (∂𝔻 k : TopCat.{u})).hom
      cofan₂ := Cofan.mk (𝔻 k) fun _ : PUnit.{u + 1} => (Iso.refl (𝔻 k : TopCat.{u})).hom
      isColimit₁ := Cofan.isColimitMkOfUnique (Iso.refl (∂𝔻 k : TopCat.{u})) _
      isColimit₂ := Cofan.isColimitMkOfUnique (Iso.refl (𝔻 k : TopCat.{u})) _
      m := diskBoundaryInclusion k
      hm := fun _ => rfl
      g₁ := (TopCat.isoOfHomeo (boundaryHomeo.{u} k k le_rfl)).inv
      g₂ := (TopCat.isoOfHomeo (fullHomeo.{u} k (Order.succ k)
        (Order.lt_succ_of_not_isMax (not_isMax k)))).inv
      isPushout := IsPushout.of_horiz_isIso ⟨rfl⟩ }

/-- **The disk pair is a relative CW complex**: `∂𝔻 n ⟶ 𝔻 n` with one `n`-cell (a zero-cell
attached to the empty space when `n = 0`). -/
def diskPairRelCW : TopCat.RelativeCWComplex.{u} (diskBoundaryInclusion.{u} n) where
  F := diskStage.{u} n
  isoBot := TopCat.isoOfHomeo (boundaryHomeo.{u} n 0 (Nat.zero_le n))
  incl := diskStageIncl.{u} n
  isColimit := diskStageIsColimit.{u} n
  fac := rfl
  attachCells k _ := if hk : k = n then diskOneCell n k hk else diskNoCells n k hk

end DiskPair

end StableAdams.ArithmeticFractureSquare.CWCat

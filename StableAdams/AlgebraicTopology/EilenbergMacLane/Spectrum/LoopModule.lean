module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelModule
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial loop module of an `HM` level and the curried structure map

For `K = ∇(HM)(N)`, the simplicial loop object `Ωₛ K = M(C, K)` (`PtSSet.loop`) is a simplicial abelian group under
pointwise addition of its natural families (`famAdd`, …): faces and degeneracies are restrictions, and the base point
is the constant family. **`loopModule M N`** is this simplicial `ℤ`-module, with `U (loopModule M N)` literally the
underlying simplicial set of `Ωₛ K`. The actual curried structure map `curry σ_N : ∇(HM)(N) → Ωₛ ∇(HM)(N + 1)` is
additive, giving **`curryMod M N : levelModule M N ⟶ loopModule M (N + 1)`** with `Umap (curryMod M N)` the actual
`toSSet.map (curryEquiv (nablaStruct N))` (**`umap_curryMod`**).
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel PtSSet

variable (M : Type) [AddCommGroup M] (N : ℕ)

/-- The `HM` level as a pointed simplicial set. -/
abbrev LK : PtSSet.{0} := (gammaSpace M).nablaLevel N

variable {M N} {m : SimplexCategory}

/-- A point of a level, as a vector. -/
abbrev asVec {k : SimplexCategoryᵒᵖ} (x : (LK M N).obj k) : Vec M ((sphere N).obj k) := x

/-- Pointwise sum of families. -/
def famAdd (φ ψ : MapFam ptCircle (LK M N) m) : MapFam ptCircle (LK M N) m where
  app k α := ⟨fun a => asVec ((φ.app k α).toFun a) + asVec ((ψ.app k α).toFun a), by
    change asVec ((φ.app k α).toFun _) + asVec ((ψ.app k α).toFun _) = (0 : Vec M _)
    rw [(φ.app k α).map_point, (ψ.app k α).map_point]
    exact add_zero (0 : Vec M _)⟩
  nat θ α a := by
    change asVec ((φ.app _ _).toFun _) + asVec ((ψ.app _ _).toFun _) =
      push ((sphere N).map θ) (asVec ((φ.app _ α).toFun a) + asVec ((ψ.app _ α).toFun a))
    rw [push_add]
    exact congrArg₂ (· + ·) (φ.nat θ α a) (ψ.nat θ α a)

/-- Pointwise negative. -/
def famNeg (φ : MapFam ptCircle (LK M N) m) : MapFam ptCircle (LK M N) m where
  app k α := ⟨fun a => -asVec ((φ.app k α).toFun a), by
    change -asVec ((φ.app k α).toFun _) = (0 : Vec M _)
    rw [(φ.app k α).map_point]
    exact neg_zero⟩
  nat θ α a := by
    change -asVec ((φ.app _ _).toFun _) = push ((sphere N).map θ) (-asVec ((φ.app _ α).toFun a))
    rw [show ∀ x : Vec M _, push ((sphere N).map θ) (-x) = -push ((sphere N).map θ) x from
      fun x => map_neg (pushHom (M := M) ((sphere N).map θ)) x]
    exact congrArg Neg.neg (φ.nat θ α a)

/-- The underlying function of a family. -/
def famFun (φ : MapFam ptCircle (LK M N) m) :
    ∀ (k : SimplexCategoryᵒᵖ) (_ : k.unop ⟶ m) (_ : ptCircle.obj k), Vec M ((sphere N).obj k) :=
  fun k α a => asVec ((φ.app k α).toFun a)

theorem famFun_injective : Function.Injective (famFun (M := M) (N := N) (m := m)) := by
  intro φ ψ h
  apply MapFam.ext
  funext k α
  exact Pointed.Hom.ext (funext fun a => congrFun (congrFun (congrFun h k) α) a)

instance : Add (MapFam ptCircle (LK M N) m) := ⟨famAdd⟩
instance : Zero (MapFam ptCircle (LK M N) m) := ⟨MapFam.const m⟩
instance : Neg (MapFam ptCircle (LK M N) m) := ⟨famNeg⟩
instance : Sub (MapFam ptCircle (LK M N) m) := ⟨fun φ ψ => φ + -ψ⟩
instance : SMul ℕ (MapFam ptCircle (LK M N) m) := ⟨fun n φ => Nat.rec 0 (fun _ ψ => ψ + φ) n⟩
instance : SMul ℤ (MapFam ptCircle (LK M N) m) :=
  ⟨fun z φ => match z with
    | Int.ofNat n => n • φ
    | Int.negSucc n => -((n + 1) • φ)⟩

theorem famFun_zero : famFun (0 : MapFam ptCircle (LK M N) m) = 0 := rfl
theorem famFun_add (φ ψ : MapFam ptCircle (LK M N) m) : famFun (φ + ψ) = famFun φ + famFun ψ := rfl
theorem famFun_neg (φ : MapFam ptCircle (LK M N) m) : famFun (-φ) = -famFun φ := rfl
theorem famFun_sub (φ ψ : MapFam ptCircle (LK M N) m) : famFun (φ - ψ) = famFun φ - famFun ψ := by
  rw [sub_eq_add_neg]; rfl
theorem famFun_nsmul (φ : MapFam ptCircle (LK M N) m) (n : ℕ) : famFun (n • φ) = n • famFun φ := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, ← ih]; rfl
theorem famFun_zsmul (φ : MapFam ptCircle (LK M N) m) (z : ℤ) : famFun (z • φ) = z • famFun φ := by
  rcases z with n | n
  · change famFun (n • φ) = _
    rw [famFun_nsmul, Int.ofNat_eq_natCast, natCast_zsmul]
  · change famFun (-((n + 1) • φ)) = _
    rw [famFun_neg, famFun_nsmul, negSucc_zsmul]

instance famAddCommGroup : AddCommGroup (MapFam ptCircle (LK M N) m) :=
  Function.Injective.addCommGroup famFun famFun_injective famFun_zero famFun_add famFun_neg famFun_sub
    famFun_nsmul famFun_zsmul

/-- Restriction is additive. -/
def restrictHom {m m' : SimplexCategory} (ρ : m' ⟶ m) :
    MapFam ptCircle (LK M N) m →+ MapFam ptCircle (LK M N) m' where
  toFun := MapFam.restrict ρ
  map_zero' := rfl
  map_add' _ _ := rfl

variable (M N)

/-- **The simplicial loop module** `Ωₛ ∇(HM)(N)`. -/
def loopModule : SimplicialObject (ModuleCat.{0} ℤ) where
  obj m := ModuleCat.of ℤ (MapFam ptCircle (LK M N) m.unop)
  map ρ := ModuleCat.ofHom (restrictHom ρ.unop).toIntLinearMap
  map_id m := by
    ext φ : 2
    exact congrArg Pointed.Hom.toFun ((loop (LK M N)).map_id m) |> congrFun <| φ
  map_comp ρ ρ' := by
    ext φ : 2
    exact congrArg Pointed.Hom.toFun ((loop (LK M N)).map_comp ρ ρ') |> congrFun <| φ

/-- `U (loopModule M N)` is the underlying simplicial set of `Ωₛ ∇(HM)(N)`. -/
theorem U_loopModule : U (loopModule M N) = PtSSet.toSSet.obj (loop (LK M N)) := rfl

/-- The curried structure map is additive. -/
def curryHom (m : SimplexCategoryᵒᵖ) :
    Vec M ((sphere N).obj m) →+ MapFam ptCircle (LK M (N + 1)) m.unop where
  toFun b := ((curryEquiv ((gammaSpace M).nablaStruct N)).app m).toFun b
  map_zero' := ((curryEquiv ((gammaSpace M).nablaStruct N)).app m).map_point
  map_add' b b' := by
    apply famFun_injective
    funext k α a
    change push (FinPt.smashLeft (circle.obj k) a.down ((sphere N).obj k)) (push ((sphere N).map α.op) (b + b')) =
      push (FinPt.smashLeft (circle.obj k) a.down ((sphere N).obj k)) (push ((sphere N).map α.op) b) +
      push (FinPt.smashLeft (circle.obj k) a.down ((sphere N).obj k)) (push ((sphere N).map α.op) b')
    rw [push_add, push_add]

/-- **The curried structure map as a map of simplicial modules.** -/
def curryMod : levelModule M N ⟶ loopModule M (N + 1) where
  app m := ModuleCat.ofHom (curryHom M N m).toIntLinearMap
  naturality m m' ρ := by
    ext b : 2
    exact congrFun (congrArg Pointed.Hom.toFun
      ((curryEquiv ((gammaSpace M).nablaStruct N)).naturality ρ)) b

/-- **`Umap (curryMod M N)` is the actual curried structure map.** -/
theorem umap_curryMod :
    Umap (curryMod M N) = PtSSet.toSSet.map (curryEquiv ((gammaSpace M).nablaStruct N)) := rfl

end StableAdams.ConnectiveComplexKTheory.HZ

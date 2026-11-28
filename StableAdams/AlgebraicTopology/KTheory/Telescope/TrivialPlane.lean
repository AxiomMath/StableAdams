module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.GeneralLinearBarCoproduct
public import StableAdams.Topology.Grassmannian.DirectSum.RightUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stage-zero map, trivial planes, and the unit normalizations of the rank

**Telescope**:

* `jT : M = Σ n, G∞(n) → T`, the stage-zero map;
* `trivPlane n : G∞(n)`, the trivial `n`-plane (iterated prepend-line stabilization of the zero
  plane `zeroG`);
* `buBase`: the chosen basepoint of `BU_st`, the zero plane.

**Rank**, with the actual rank `rankHom` of `KGeom`:

* `kgPt r m`: the `m`-simplex of `KGeom(𝟏)` in the rank-`r` summand (constant bar labels), via
  `kgeomOneIso`;
* **`rank_kgPt`**: its rank is `r`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The stage-zero map and trivial planes -/

/-- **The stage-zero map** `j : M → T`. -/
abbrev jT (p : Σ n, Ginf n) : Tel := stgT 0 p

/-- **The trivial `n`-plane**: the prepend-line stabilization of the zero plane, iterated `n` times. -/
def trivPlane (n : ℕ) : Ginf n := Nat.rec (motive := fun n => Ginf n) zeroG (fun _ P => sInf P) n

theorem trivPlane_succ (n : ℕ) : trivPlane (n + 1) = sInf (trivPlane n) := rfl

/-- The chosen basepoint of `BU_st`: the zero plane. -/
abbrev buBase : BUst := stgS 0 zeroG

/-! ### The unit normalizations of the actual rank of `KGeom` -/

/-- The constant bar simplex. -/
def constBar (r m : ℕ) : singBar (UG (Fin r)) _⦋m⦌ := mkBar (fun _ _ => 1) continuous_const

/-- The `m`-simplex of `KGeom(𝟏)` in the rank-`r` summand. -/
def kgPt (r m : ℕ) : (KGeom.obj.obj (FinPt.of 1)).obj (op ⦋m⦌) :=
  kgeomOneIso.inv.app (op ⦋m⦌) (⟨r, constBar r m⟩ : (sigmaSSet fun n => singBar (UG (Fin n))).obj (op ⦋m⦌))

theorem kgeomOneIso_kgPt (r m : ℕ) :
    kgeomOneIso.hom.app (op ⦋m⦌) (kgPt r m) = ⟨r, constBar r m⟩ :=
  congrArg (fun f => f.app (op ⦋m⦌) (⟨r, constBar r m⟩ : (sigmaSSet fun n => singBar (UG (Fin n))).obj (op ⦋m⦌)))
    kgeomOneIso.inv_hom_id

/-- **The rank of the rank-`r` simplex is `r`.** -/
theorem rank_kgPt (r m : ℕ) : (((rankHom.hom.app (FinPt.of 1)).app (op ⦋m⦌)).toFun (kgPt r m)).1 1 = r := by
  rw [rank_kgeomOne, kgeomOneIso_kgPt]

end StableAdams.ConnectiveComplexKTheory.KGeom

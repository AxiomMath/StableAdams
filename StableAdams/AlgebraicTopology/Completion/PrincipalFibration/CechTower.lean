module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Čech tower of a map

Fix a map of simplicial sets `q : E ⟶ B` and vertices `e₀ ↦ b₀`. A *pointed space over `B`*
(`Ov q e₀`) is a simplicial set `V` with a map `p : V ⟶ B` and a vertex `v₀ ↦ b₀`.

* `FP q p`: the fibre product `E ×_B V` (pairs with equal images in `B`), with its projections
  `FPfst`, `FPsnd` and functoriality `FPmap` in maps over `B`;
* `Ov.fp`: `E ×_B V` as a pointed space over `B` (through the second projection);
* `CechX k W`: the iterated fibre product `E ×_B ⋯ ×_B E ×_B V` (`k` copies of `E`), with
  `CechX (k+1) W = CechX k (E ×_B W)`; `CXmap k`: its functoriality in maps over `B`.

For `W = E` (over `B` through `q`) these are the terms `E^{×_B (k+1)}` of the Čech nerve of `q`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open SSet

variable {E B : SSet.{u}} (q : E ⟶ B)

/-- The fibre product `E ×_B V`. -/
def FP {V : SSet.{u}} (p : V ⟶ B) : SSet.{u} where
  obj n := {x : E.obj n × V.obj n // q.app n x.1 = p.app n x.2}
  map θ := TypeCat.ofHom fun x => ⟨(E.map θ x.1.1, V.map θ x.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, x.2]⟩
  map_id n := by
    ext x <;> simp
  map_comp θ θ' := by
    ext x <;> simp

variable {q}

/-- The first projection `E ×_B V ⟶ E`. -/
def FPfst {V : SSet.{u}} (p : V ⟶ B) : FP q p ⟶ E where
  app _ := TypeCat.ofHom fun x => x.1.1
  naturality _ _ _ := rfl

/-- The second projection `E ×_B V ⟶ V`. -/
def FPsnd {V : SSet.{u}} (p : V ⟶ B) : FP q p ⟶ V where
  app _ := TypeCat.ofHom fun x => x.1.2
  naturality _ _ _ := rfl

lemma FPfst_q {V : SSet.{u}} (p : V ⟶ B) : FPfst (q := q) p ≫ q = FPsnd p ≫ p := by
  ext n x
  exact x.2

/-- Functoriality of `E ×_B −` in maps over `B`. -/
def FPmap {V V' : SSet.{u}} {p : V ⟶ B} {p' : V' ⟶ B} (h : V ⟶ V') (hh : h ≫ p' = p) :
    FP q p ⟶ FP q p' where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1, h.app n x.1.2), by
    have hx : q.app n x.1.1 = p.app n x.1.2 := x.2
    rw [hx]
    exact (congrArg (fun f => f.app n x.1.2) hh).symm⟩
  naturality n n' θ := by
    ext x
    refine Subtype.ext (Prod.ext rfl ?_)
    change h.app n' (V.map θ x.1.2) = V'.map θ (h.app n x.1.2)
    exact NatTrans.naturality_apply h θ x.1.2

@[simp] lemma FPmap_snd {V V' : SSet.{u}} {p : V ⟶ B} {p' : V' ⟶ B} (h : V ⟶ V')
    (hh : h ≫ p' = p) : FPmap (q := q) h hh ≫ FPsnd p' = FPsnd p ≫ h := rfl

@[simp] lemma FPmap_fst {V V' : SSet.{u}} {p : V ⟶ B} {p' : V' ⟶ B} (h : V ⟶ V')
    (hh : h ≫ p' = p) : FPmap (q := q) h hh ≫ FPfst p' = FPfst p := rfl

lemma FPmap_comp {V V' V'' : SSet.{u}} {p : V ⟶ B} {p' : V' ⟶ B} {p'' : V'' ⟶ B} (h : V ⟶ V')
    (hh : h ≫ p' = p) (h' : V' ⟶ V'') (hh' : h' ≫ p'' = p') :
    FPmap (q := q) (h ≫ h') (by rw [Category.assoc, hh', hh]) = FPmap h hh ≫ FPmap h' hh' := rfl

lemma FPmap_id {V : SSet.{u}} (p : V ⟶ B) : FPmap (q := q) (𝟙 V) (Category.id_comp p) = 𝟙 _ := rfl

variable (q) (e₀ : E _⦋0⦌)

/-- A pointed space over `B`, with basepoint over `q e₀`. -/
structure Ov where
  /-- The space. -/
  V : SSet.{u}
  /-- Its map to `B`. -/
  p : V ⟶ B
  /-- Its basepoint. -/
  v₀ : V _⦋0⦌
  /-- The basepoint lies over `q e₀`. -/
  hv : p.app _ v₀ = q.app _ e₀

variable {q e₀}

/-- Maps of pointed spaces over `B`. -/
structure Ov.Hom (W W' : Ov q e₀) where
  /-- The map. -/
  h : W.V ⟶ W'.V
  /-- It lies over `B`. -/
  hp : h ≫ W'.p = W.p
  /-- It is pointed. -/
  hb : h.app _ W.v₀ = W'.v₀

/-- `E ×_B W`, pointed by `(e₀, w₀)` and over `B` through the second projection. -/
def Ov.fp (W : Ov q e₀) : Ov q e₀ where
  V := FP q W.p
  p := FPsnd W.p ≫ W.p
  v₀ := ⟨(e₀, W.v₀), W.hv.symm⟩
  hv := W.hv

/-- The second projection as a map over `B`. -/
def Ov.sndHom (W : Ov q e₀) : Ov.Hom W.fp W where
  h := FPsnd W.p
  hp := rfl
  hb := rfl

/-- Functoriality of `E ×_B −` on pointed maps over `B`. -/
def Ov.fpHom {W W' : Ov q e₀} (g : Ov.Hom W W') : Ov.Hom W.fp W'.fp where
  h := FPmap g.h g.hp
  hp := by
    change FPmap (q := q) g.h g.hp ≫ FPsnd W'.p ≫ W'.p = FPsnd W.p ≫ W.p
    rw [← Category.assoc, FPmap_snd, Category.assoc, g.hp]
  hb := Subtype.ext (Prod.ext rfl g.hb)

/-- **The iterated fibre product** `E ×_B ⋯ ×_B E ×_B W`. -/
def CechX (k : ℕ) (W : Ov q e₀) : Ov q e₀ :=
  match k with
  | 0 => W
  | k + 1 => CechX k W.fp

/-- Functoriality of the iterated fibre product. -/
def CXmap (k : ℕ) {W W' : Ov q e₀} (g : Ov.Hom W W') : Ov.Hom (CechX k W) (CechX k W') :=
  match k with
  | 0 => g
  | k + 1 => CXmap k (Ov.fpHom g)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

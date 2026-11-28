module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubset
public import StableAdams.Topology.CWComplex.Classical.CGWHProduct
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid principalization model: coordinates, `F`, and the target diagram

* `Rig n`: the rigid-subset category of partial identities on `{0, …, n}` (`StableAdams.SectionedFibrationClassification.RigidSubset`),
  with degree `|S \ {0}|`; `zero = {0}`; `retr0 S : S ⟶ {0}`, `incl0 S : {0} ⟶ S`.
* `Crd S = {i : Fin n // i + 1 ∈ S}`: the nonzero coordinates of `S`.
* `CWFactors n`: pointed Hausdorff CW complexes `Y i` with zero-cell basepoints (singleton subcomplexes).
* `Fobj S = k(∏_{i ∈ S \ {0}} Y i)` (`StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.P`, the actual CGWH product with
  its product CW structure); `Fmap f` inserts basepoints in the coordinates outside the support of `f`;
  **`Ffun : Rig n ⥤ TopCat`**. `ptF S` is the basepoint of `Fobj S`, and `Fobj zero` is a
  subsingleton.
* For `E : Rig n ⥤ TopCat`, `pr E S = E(S ⟶ {0}) : E S → B`, `sec E S = E({0} ⟶ S)`, `B = E {0}`;
  `pr_sec`: `pr ∘ sec = 1` by the rigid relation `{0} ⟶ S ⟶ {0} = 1`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-- The rigid-subset category on `{0, …, n}`. -/
abbrev Rig (n : ℕ) := RigidSubset (Fin (n + 1)) 0

variable {n : ℕ}

/-- The nonzero coordinates of `S`. -/
abbrev Crd (S : Rig n) := {i : Fin n // i.succ ∈ S.carrier}

instance (S : Rig n) : Fintype (Crd S) := Subtype.fintype _

/-- The basepoint object `{0}`. -/
def zero (n : ℕ) : Rig n := ⟨{0}, Finset.mem_singleton_self 0⟩

theorem zero_subset (S : Rig n) : (zero n).carrier ⊆ S.carrier := by
  intro x hx; rw [Finset.mem_singleton.1 hx]; exact S.base_mem

/-- The retraction `S ⟶ {0}`. -/
def retr0 (S : Rig n) : S ⟶ zero n := RigidSubset.retr (zero_subset S)

/-- The inclusion `{0} ⟶ S`. -/
def incl0 (S : Rig n) : zero n ⟶ S := RigidSubset.incl (zero_subset S)

theorem incl0_retr0 (S : Rig n) : incl0 S ≫ retr0 S = 𝟙 (zero n) :=
  RigidSubset.hom_ext (by simp [incl0, retr0, RigidSubset.incl, RigidSubset.retr, zero])

theorem retr0_eq {S T : Rig n} (f : S ⟶ T) : f ≫ retr0 T = retr0 S :=
  RigidSubset.hom_ext (by
    simp only [RigidSubset.comp_supp, retr0, RigidSubset.retr, zero]
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨f.base_mem, rfl⟩)

theorem isEmpty_crd_zero : IsEmpty (Crd (zero n)) :=
  ⟨fun j => by
    have h := j.2
    simp only [zero, Finset.mem_singleton] at h
    exact Fin.succ_ne_zero _ h⟩

/-! ### The CW factors -/

/-- **The coordinate factors**: pointed Hausdorff CW complexes with zero-cell basepoints. -/
structure CWFactors (n : ℕ) where
  /-- the factors -/
  Y : Fin n → Type u
  [top : ∀ i, TopologicalSpace (Y i)]
  [t2 : ∀ i, T2Space (Y i)]
  [cw : ∀ i, Topology.CWComplex (univ : Set (Y i))]
  /-- the basepoints -/
  y₀ : ∀ i, Y i
  /-- the basepoint as a zero-cell subcomplex -/
  pt : ∀ i, Topology.CWComplex.Subcomplex (univ : Set (Y i))
  hpt : ∀ i, (pt i : Set (Y i)) = {y₀ i}

attribute [instance] CWFactors.top CWFactors.t2 CWFactors.cw

variable (Yf : CWFactors.{u} n)

/-- **`F(S) = k(∏_{i ∈ S \ {0}} Y i)`**, the actual CGWH product with its product CW structure. -/
abbrev Fobj (S : Rig n) : Type u := P (fun j : Crd S => Yf.Y j.1)

/-- The basepoint of `F(S)`. -/
def ptF (S : Rig n) : Fobj Yf S := fun j => Yf.y₀ j.1

instance : Subsingleton (Fobj Yf (zero n)) :=
  ⟨fun _ _ => funext fun j => (isEmpty_crd_zero.false j).elim⟩

/-- The coordinates of `F(S)`. -/
def coord {S : Rig n} (x : Fobj Yf S) (j : Crd S) : Yf.Y j.1 := toPi x j

theorem continuous_coord {S : Rig n} (j : Crd S) : Continuous fun x : Fobj Yf S => coord Yf x j :=
  (continuous_apply j).comp (StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace _)

/-- Maps into `F(S)` from compactly generated spaces are continuous iff all coordinates are. -/
theorem continuous_toF {Z : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z] {S : Rig n}
    (g : Z → Fobj Yf S) (hg : ∀ j, Continuous fun z => coord Yf (g z) j) : Continuous g :=
  StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (Y := ∀ j : Crd S, Yf.Y j.1) g (continuous_pi hg)

/-- **The action of a rigid map on `F`**: keep the coordinates in the support, insert basepoints
elsewhere. -/
def Fmap {S T : Rig n} (f : S ⟶ T) (x : Fobj Yf S) : Fobj Yf T := fun j =>
  if h : j.1.succ ∈ f.supp then coord Yf x ⟨j.1, f.le_src h⟩ else Yf.y₀ j.1

theorem coord_Fmap {S T : Rig n} (f : S ⟶ T) (x : Fobj Yf S) (j : Crd T) :
    coord Yf (Fmap Yf f x) j =
      if h : j.1.succ ∈ f.supp then coord Yf x ⟨j.1, f.le_src h⟩ else Yf.y₀ j.1 := rfl

theorem continuous_Fmap {S T : Rig n} (f : S ⟶ T) : Continuous (Fmap Yf f) := by
  refine continuous_toF Yf _ fun j => ?_
  simp only [coord_Fmap]
  split_ifs
  · exact continuous_coord Yf _
  · exact continuous_const

theorem Fmap_id (S : Rig n) (x : Fobj Yf S) : Fmap Yf (𝟙 S) x = x := by
  funext j
  show coord Yf (Fmap Yf (𝟙 S) x) j = coord Yf x j
  rw [coord_Fmap, dite_eq_left (by exact j.2)]

theorem Fmap_comp {S T W : Rig n} (f : S ⟶ T) (g : T ⟶ W) (x : Fobj Yf S) :
    Fmap Yf (f ≫ g) x = Fmap Yf g (Fmap Yf f x) := by
  funext j
  show coord Yf (Fmap Yf (f ≫ g) x) j = coord Yf (Fmap Yf g (Fmap Yf f x)) j
  simp only [coord_Fmap, RigidSubset.comp_supp, Finset.mem_inter]
  by_cases h1 : j.1.succ ∈ g.supp
  · by_cases h2 : j.1.succ ∈ f.supp
    · rw [dite_eq_left ⟨h2, h1⟩, dite_eq_left h1, dite_eq_left h2]
    · rw [dite_eq_right (fun h => h2 h.1), dite_eq_left h1, dite_eq_right h2]
  · rw [dite_eq_right (fun h => h1 h.2), dite_eq_right h1]

/-- **The coordinate product diagram `F : Rig n ⥤ TopCat`.** -/
def Ffun : Rig n ⥤ TopCat.{u} where
  obj S := TopCat.of (Fobj Yf S)
  map f := TopCat.ofHom ⟨Fmap Yf f, continuous_Fmap Yf f⟩
  map_id S := by ext x; exact Fmap_id Yf S x
  map_comp f g := by ext x; exact Fmap_comp Yf f g x

theorem Fmap_ptF {S T : Rig n} (f : S ⟶ T) : Fmap Yf f (ptF Yf S) = ptF Yf T := by
  funext j
  show coord Yf (Fmap Yf f (ptF Yf S)) j = Yf.y₀ j.1
  rw [coord_Fmap]; split_ifs <;> rfl

/-! ### The target diagram -/

variable (E : Rig n ⥤ TopCat.{u})

/-- The base `B = E({0})`. -/
abbrev Bse : TopCat.{u} := E.obj (zero n)

/-- The retraction `E(S) → B`. -/
def pr (S : Rig n) : C(E.obj S, Bse E) := (E.map (retr0 S)).hom

/-- The section `B → E(S)`. -/
def sec (S : Rig n) : C(Bse E, E.obj S) := (E.map (incl0 S)).hom

theorem pr_sec (S : Rig n) (b : Bse E) : pr E S (sec E S b) = b := by
  show (E.map (retr0 S)) ((E.map (incl0 S)) b) = b
  rw [← ConcreteCategory.comp_apply, ← E.map_comp, incl0_retr0, E.map_id]; rfl

theorem pr_map {S T : Rig n} (f : S ⟶ T) (e : E.obj S) : pr E T (E.map f e) = pr E S e := by
  show (E.map (retr0 T)) ((E.map f) e) = (E.map (retr0 S)) e
  rw [← ConcreteCategory.comp_apply, ← E.map_comp, retr0_eq]

/-- The strict fibre `E(S)_b` (subspace topology). -/
abbrev Fib (S : Rig n) (b : Bse E) : Type u := {e : E.obj S // pr E S e = b}

/-- The basepoint of `E(S)_b`: the section value. -/
def secF (S : Rig n) (b : Bse E) : Fib E S b := ⟨sec E S b, pr_sec E S b⟩

end StableAdams.ConnectiveComplexKTheory.Principalization

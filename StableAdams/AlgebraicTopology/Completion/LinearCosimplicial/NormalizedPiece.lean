module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancy
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalized cosimplicial piece of a linear cosimplicial simplicial set

Let `L : LinearStructure R Z` be a linear structure on a cosimplicial simplicial set `Z`
(`StableAdams.ArithmeticFractureSquare.Reedy.LinearStructure`: simplicial modules `M n` with `U (M n) ≅ Z^n`, linear
codegeneracies and linear positive cofaces). For `m : ℕ`:

* `normS L m` (`N^{m+1}`): the simplicial submodule `⋂ᵢ ker sⁱ ⊆ M (m+1)`, i.e. the kernel of the
  linear matching map `L.matchingMapMod m : M (m+1) ⟶ M^{m+1}`;
* `mem_ker_matchingMapMod_iff`: an element of `M (m+1)` lies in `normS L m` iff all its
  codegeneracies vanish;
* **`normProj`**: the dual Dold–Kan projection `M (m+1) ⟶ normS L m`
  (`x ↦ (1 - d^{m+1} s^m) ⋯ (1 - d^1 s^0) x`), a retraction of the inclusion
  (`normι_normProj`); hence `normS L m` is a natural *linear* retract of `M (m+1)` and of every
  intermediate simplicial submodule (`subsingleton_homology_of_retract`).
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe v u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel

/-! ### Kernels of maps of simplicial modules -/

section Ker

variable {R : Type v} [Ring R] {G H : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ H)

lemma ker_stable {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : G.obj m)
    (hx : x ∈ LinearMap.ker (f.app m).hom) : (G.map θ).hom x ∈ LinearMap.ker (f.app n).hom := by
  rw [LinearMap.mem_ker] at hx ⊢
  have := congrArg (fun φ => φ.hom x) (f.naturality θ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [this, hx, map_zero]

/-- The kernel of a map of simplicial modules, as a simplicial module. -/
def kerObj : SimplicialObject (ModuleCat.{u} R) where
  obj n := ModuleCat.of R (LinearMap.ker (f.app n).hom)
  map θ := ModuleCat.ofHom ((G.map θ).hom.restrict fun x hx => ker_stable f θ x hx)
  map_id n := by
    ext x
    change (G.map (𝟙 n)).hom x.1 = x.1
    rw [G.map_id]; rfl
  map_comp θ θ' := by
    ext x
    change (G.map (θ ≫ θ')).hom x.1 = (G.map θ').hom ((G.map θ).hom x.1)
    rw [G.map_comp]; rfl

/-- The inclusion of the kernel. -/
def kerι : kerObj f ⟶ G where
  app n := ModuleCat.ofHom (LinearMap.ker (f.app n).hom).subtype
  naturality _ _ _ := rfl

@[simp] lemma kerι_app {n : SimplexCategoryᵒᵖ} (x : (kerObj f).obj n) :
    ((kerι f).app n).hom x = x.1 := rfl

@[simp] lemma kerObj_map_val {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : (kerObj f).obj m) :
    (((kerObj f).map θ).hom x).1 = (G.map θ).hom x.1 := rfl

/-- A map into `G` landing degreewise in the kernel factors through `kerObj f`. -/
def kerLift {K : SimplicialObject (ModuleCat.{u} R)} (g : K ⟶ G)
    (hg : ∀ n (x : K.obj n), (f.app n).hom ((g.app n).hom x) = 0) : K ⟶ kerObj f where
  app n := ModuleCat.ofHom ((g.app n).hom.codRestrict _ fun x => hg n x)
  naturality m n θ := by
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply (F := K ⋙ forget _) (G := G ⋙ forget _)
      (Functor.whiskerRight g (forget _)) θ x

@[simp] lemma kerLift_app_val {K : SimplicialObject (ModuleCat.{u} R)} (g : K ⟶ G)
    (hg : ∀ n (x : K.obj n), (f.app n).hom ((g.app n).hom x) = 0) {n : SimplexCategoryᵒᵖ}
    (x : K.obj n) : (((kerLift f g hg).app n).hom x).1 = (g.app n).hom x := rfl

end Ker

/-! ### Retracts and Moore homology -/

section Retract

variable {R : Type v} [Ring R]

/-- A retract of a simplicial module with vanishing Moore homology in degree `k` has vanishing
Moore homology in degree `k`. -/
theorem subsingleton_homology_of_retract {N Q : SimplicialObject (ModuleCat.{u} R)}
    (i : N ⟶ Q) (r : Q ⟶ N) (hir : i ≫ r = 𝟙 N) (k : ℕ)
    (h : Subsingleton ((moore Q).homology k)) : Subsingleton ((moore N).homology k) := by
  have hc : HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map i) k ≫
      HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map r) k = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, hir,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  refine ⟨fun a b => ?_⟩
  have ha := congrArg (fun φ => φ.hom a) hc
  have hb := congrArg (fun φ => φ.hom b) hc
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_coe,
    id_eq] at ha hb
  rw [← ha, ← hb]
  exact congrArg _ (Subsingleton.elim _ _)

/-- Moore homology vanishing transfers along an isomorphism of simplicial modules. -/
theorem subsingleton_homology_of_iso {N Q : SimplicialObject (ModuleCat.{u} R)} (e : N ≅ Q)
    (k : ℕ) (h : Subsingleton ((moore Q).homology k)) : Subsingleton ((moore N).homology k) :=
  subsingleton_homology_of_retract e.hom e.inv e.hom_inv_id k h

end Retract

/-! ### The normalized piece -/

section LinearStructure

variable {R : Type v} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)

/-- **The normalized cosimplicial piece** `N^{m+1} = ⋂ᵢ ker sⁱ ⊆ M (m+1)`: the kernel of the
linear matching map. -/
abbrev normS (m : ℕ) : SimplicialObject (ModuleCat.{u} R) := kerObj (L.matchingMapMod m)

/-- The inclusion `N^{m+1} ⟶ M (m+1)`. -/
abbrev normι (m : ℕ) : (normS L) m ⟶ L.M (m + 1) := kerι (L.matchingMapMod m)

lemma matchingMapMod_app_val (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M (m + 1)).obj p)
    (i : Fin (m + 1)) :
    (((L.matchingMapMod m).app p).hom x).1 i = L.sL m i.val i.isLt p x := rfl

/-- Membership in the kernel of the matching map: all codegeneracies vanish. -/
lemma mem_ker_matchingMapMod_iff (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M (m + 1)).obj p) :
    x ∈ LinearMap.ker ((L.matchingMapMod m).app p).hom ↔
      ∀ i (hi : i < m + 1), L.sL m i hi p x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i hi
    have := congrArg (fun y : L.matchingSub m p => y.1 ⟨i, hi⟩) h
    exact this
  · intro h
    apply Subtype.ext
    funext i
    exact h i.val i.isLt

/-! #### The fibre of the matching map -/

lemma E_inj_app {n : ℕ} {p : SimplexCategoryᵒᵖ} (x : (L.M n).obj p) :
    (L.e n).inv.app p ((L.e n).hom.app p x) = x :=
  congrArg (fun f => f.app p x) (L.e n).hom_inv_id

/-! #### The dual Dold–Kan projection -/

/-- `(1 - d^{r} s^{r-1}) ⋯ (1 - d^1 s^0)`, degreewise. -/
def projAux (m : ℕ) (p : SimplexCategoryᵒᵖ) (r : ℕ) :
    (L.M (m + 1)).obj p →ₗ[R] (L.M (m + 1)).obj p :=
  Nat.rec LinearMap.id (fun r ih => if h : r < m + 1 then
      (LinearMap.id - (L.dL m (r + 1) (by omega) (by omega) p).comp (L.sL m r h p)).comp ih
    else ih) r

lemma projAux_zero (m : ℕ) (p : SimplexCategoryᵒᵖ) : projAux L m p 0 = LinearMap.id := rfl

lemma projAux_succ_eq (m : ℕ) (p : SimplexCategoryᵒᵖ) (r : ℕ) :
    projAux L m p (r + 1) = if h : r < m + 1 then
      (LinearMap.id - (L.dL m (r + 1) (by omega) (by omega) p).comp (L.sL m r h p)).comp
        (projAux L m p r)
    else projAux L m p r := rfl

lemma projAux_succ (m : ℕ) (p : SimplexCategoryᵒᵖ) (r : ℕ) (h : r < m + 1)
    (x : (L.M (m + 1)).obj p) :
    (projAux L) m p (r + 1) x = (projAux L) m p r x -
      L.dL m (r + 1) (by omega) (by omega) p (L.sL m r h p ((projAux L) m p r x)) := by
  simp only [projAux_succ_eq, h, ↓reduceDIte]; rfl

lemma projAux_natural (m : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (x : (L.M (m + 1)).obj p)
    (r : ℕ) :
    (projAux L) m p' r (((L.M (m + 1)).map θ).hom x) =
      ((L.M (m + 1)).map θ).hom ((projAux L) m p r x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases h : r < m + 1
    · rw [projAux_succ _ _ _ _ h, projAux_succ _ _ _ _ h, ih, map_sub, L.sL_map, L.dL_map]
    · simp only [projAux_succ_eq, h, ↓reduceDIte, ih]

/-- After `r` steps all the codegeneracies `sⁱ`, `i < r`, vanish. -/
lemma sL_projAux (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M (m + 1)).obj p) :
    ∀ r (_ : r ≤ m + 1) j (hj : j < r), L.sL m j (by omega) p ((projAux L) m p r x) = 0 := by
  intro r
  induction r with
  | zero => intro _ j hj; omega
  | succ r ih =>
    intro hr j hj
    rw [projAux_succ _ _ _ _ (by omega), map_sub]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [L.sL_dL_lt k j r hj (by omega), L.sL_sL_lt k j r hj (by omega),
        ih (by omega) j hj, map_zero, map_zero, sub_zero]
    · rw [L.sL_dL_self, sub_self]

/-- On the normalized piece the projection is the identity. -/
lemma projAux_of_mem (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M (m + 1)).obj p)
    (hx : ∀ i (hi : i < m + 1), L.sL m i hi p x = 0) (r : ℕ) : (projAux L) m p r x = x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases h : r < m + 1
    · rw [projAux_succ _ _ _ _ h, ih, hx r h, map_zero, sub_zero]
    · simp only [projAux_succ_eq, h, ↓reduceDIte, ih]

/-- The projection as a map of simplicial modules `M (m+1) ⟶ M (m+1)`. -/
def projEnd (m : ℕ) : L.M (m + 1) ⟶ L.M (m + 1) where
  app p := ModuleCat.ofHom ((projAux L) m p (m + 1))
  naturality p p' θ := by
    ext x
    exact (projAux_natural L) m θ x (m + 1)

/-- **The dual Dold–Kan projection** `M (m+1) ⟶ N^{m+1}`. -/
def normProj (m : ℕ) : L.M (m + 1) ⟶ (normS L) m :=
  kerLift _ ((projEnd L) m) fun p x =>
    ((mem_ker_matchingMapMod_iff L) m p _).2 fun i hi => (sL_projAux L) m p x (m + 1) le_rfl i hi

/-- **`N^{m+1}` is a retract of `M (m+1)`.** -/
theorem normι_normProj (m : ℕ) : (normι L) m ≫ (normProj L) m = 𝟙 _ := by
  ext p x
  apply Subtype.ext
  exact (projAux_of_mem L) m p x.1 (((mem_ker_matchingMapMod_iff L) m p x.1).1 x.2) (m + 1)

/-- **The normalized piece is a retract of every simplicial submodule between it and
`M (m+1)`**: if `ι : N^{m+1} ⟶ Q` and `j : Q ⟶ M (m+1)` with `ι ≫ j = normι`, then
`j ≫ normProj` retracts `ι`. Consequently Moore-homology vanishing of `Q` in degree `k` gives
that of `N^{m+1}`. -/
theorem subsingleton_homology_normS_of {Q : SimplicialObject (ModuleCat.{u} R)} (m : ℕ)
    (ι : (normS L) m ⟶ Q) (j : Q ⟶ L.M (m + 1)) (hj : ι ≫ j = (normι L) m) (k : ℕ)
    (h : Subsingleton ((moore Q).homology k)) : Subsingleton ((moore ((normS L) m)).homology k) :=
  subsingleton_homology_of_retract ι (j ≫ (normProj L) m)
    (by rw [← Category.assoc, hj, normι_normProj]) k h

end LinearStructure

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

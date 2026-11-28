module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FiniteSubcomplexDiagram
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace Support
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {J I : Type} [SmallCategory J]
  (D : J ⥤ SymmetricSpectrum) (c : Cocone D) (p : I → ℕ × ℕ)
  (a : ∀ i, (Arrow.mk (arrI (p i))).left ⟶ c.pt)

def emptyTo (X : Obj D c p a) : empty D c p a X.base ⟶ X :=
  { base := 𝟙 X.base
    cells := Finset.empty_subset _
    comm := fun i => False.elim (Finset.notMem_empty _ i.property) }

def emptyMap {j k : J} (u : j ⟶ k) : empty D c p a j ⟶ empty D c p a k :=
  { base := u
    cells := Finset.empty_subset _
    comm := fun i => False.elim (Finset.notMem_empty _ i.property) }

variable (s : Cocone (diagram D c p a))

def baseCocone : Cocone D where
  pt := s.pt
  ι :=
    { app := fun j => baseIn D c p a (empty D c p a j) ≫ s.ι.app _
      naturality := fun j k u => by
        change D.map u ≫ baseIn D c p a (empty D c p a k) ≫ s.ι.app _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        calc
          _ = baseIn D c p a (empty D c p a j) ≫
              realizeMap D c p a (emptyMap D c p a u) ≫ s.ι.app _ := by
                rw [baseIn_map_assoc]; rfl
          _ = _ := congrArg (fun f => baseIn D c p a (empty D c p a j) ≫ f)
            (s.w (emptyMap D c p a u)) }

variable (hc : IsColimit c)

def baseDesc : c.pt ⟶ s.pt := hc.desc (baseCocone D c p a s)

theorem baseDesc_fac (X : Obj D c p a) :
    c.ι.app X.base ≫ baseDesc D c p a s hc = baseIn D c p a X ≫ s.ι.app X := by
  rw [baseDesc, hc.fac]
  change baseIn D c p a (empty D c p a X.base) ≫ s.ι.app _ = _
  rw [← s.w (emptyTo D c p a X)]
  change _ ≫ realizeMap D c p a (emptyTo D c p a X) ≫ _ = _
  rw [baseIn_map_assoc]
  change D.map (𝟙 _) ≫ _ ≫ _ = _
  simp

def singletonObj (i : I) (j : J)
    (b : (Arrow.mk (arrI (p i))).left ⟶ D.obj j)
    (hb : b ≫ c.ι.app j = a i) : Obj D c p a := by
  classical
  refine ⟨j, {i}, fun k => eqToHom (congrArg (Layer.source p)
    (Finset.mem_singleton.mp k.property)) ≫ b, ?_⟩
  rintro ⟨k, hk⟩
  have h : k = i := Finset.mem_singleton.mp hk
  subst k
  simpa using hb

variable [IsFiltered J]

def single (i : I) : Obj D c p a :=
  let h := attaching_map_factor hc (p i) (a i)
  singletonObj D c p a i h.choose h.choose_spec.choose h.choose_spec.choose_spec

theorem single_mem (i : I) : i ∈ (single D c p a hc i).cells := by
  classical
  exact Finset.mem_singleton_self i

include hc in
theorem cell_independent (X Y : Obj D c p a) (i : I) (hX : i ∈ X.cells)
    (hY : i ∈ Y.cells) :
    cellIn D c p a X ⟨i, hX⟩ ≫ s.ι.app X =
      cellIn D c p a Y ⟨i, hY⟩ ≫ s.ι.app Y := by
  let : IsFiltered (Obj D c p a) := isFiltered D c p a hc
  let Z := IsFiltered.max X Y
  let f := IsFiltered.leftToMax X Y
  let g := IsFiltered.rightToMax X Y
  calc
    _ = cellIn D c p a Z ⟨i, f.cells hX⟩ ≫ s.ι.app Z := by
      rw [← s.w f]
      exact cellIn_map_assoc D c p a f ⟨i, hX⟩ _
    _ = _ := by
      rw [← s.w g]
      exact (cellIn_map_assoc D c p a g ⟨i, hY⟩ _).symm

def cellDesc (i : I) : (Arrow.mk (arrI (p i))).right ⟶ s.pt :=
  cellIn D c p a (single D c p a hc i) ⟨i, single_mem D c p a hc i⟩ ≫ s.ι.app _

theorem cellDesc_fac (X : Obj D c p a) (i : X.cells) :
    cellDesc D c p a s hc i = cellIn D c p a X i ≫ s.ι.app X :=
  cell_independent D c p a s hc _ X i (single_mem D c p a hc i) i.property

theorem desc_condition (i : I) :
    arrI (p i) ≫ cellDesc D c p a s hc i = a i ≫ baseDesc D c p a s hc := by
  let X := single D c p a hc i
  let k : X.cells := ⟨i, single_mem D c p a hc i⟩
  calc
    _ = X.attach k ≫ baseIn D c p a X ≫ s.ι.app X := by
      change arrI (p i) ≫ cellIn D c p a X k ≫ _ = _
      rw [← Category.assoc, cell_condition D c p a X k, Category.assoc]
    _ = X.attach k ≫ c.ι.app X.base ≫ baseDesc D c p a s hc := by
      rw [baseDesc_fac]
    _ = _ := by rw [← Category.assoc, X.over]

def desc : Layer.obj c.pt p a ⟶ s.pt :=
  pushout.desc (Sigma.desc (cellDesc D c p a s hc)) (baseDesc D c p a s hc) (by
    apply Sigma.hom_ext
    intro i
    simp only [Layer.sumArrow, Layer.sumAttach, Sigma.ι_map_assoc, Sigma.ι_desc,
      Sigma.ι_desc_assoc]
    exact desc_condition D c p a s hc i)

@[simp, reassoc] theorem fullBase_desc :
    fullBase D c p a ≫ desc D c p a s hc = baseDesc D c p a s hc :=
  pushout.inr_desc _ _ _

@[simp, reassoc] theorem fullCell_desc (i : I) :
    fullCell D c p a i ≫ desc D c p a s hc = cellDesc D c p a s hc i := by
  simp only [fullCell, desc, Category.assoc, pushout.inl_desc, Sigma.ι_desc]

theorem desc_fac (X : Obj D c p a) :
    toFull D c p a X ≫ desc D c p a s hc = s.ι.app X := by
  apply realize_hom_ext D c p a
  · rw [baseIn_toFull_assoc, fullBase_desc, baseDesc_fac]
  · intro i
    rw [cellIn_toFull_assoc, fullCell_desc, cellDesc_fac]

def isColimit : IsColimit (cocone D c p a) where
  desc := fun s => desc D c p a s hc
  fac s X := desc_fac D c p a s hc X
  uniq s m hm := by
    apply pushout.hom_ext
    · apply Sigma.hom_ext
      intro i
      change fullCell D c p a i ≫ m = fullCell D c p a i ≫ desc D c p a s hc
      rw [fullCell_desc]
      let X := single D c p a hc i
      let k : X.cells := ⟨i, single_mem D c p a hc i⟩
      calc
        _ = cellIn D c p a X k ≫ toFull D c p a X ≫ m := by
          rw [cellIn_toFull_assoc]
        _ = cellIn D c p a X k ≫ s.ι.app X := by
          rw [show toFull D c p a X ≫ m = s.ι.app X from hm X]
        _ = _ := (cellDesc_fac D c p a s hc X k).symm
    · change fullBase D c p a ≫ m = fullBase D c p a ≫ desc D c p a s hc
      rw [fullBase_desc]
      apply hc.hom_ext
      intro j
      rw [baseDesc_fac D c p a s hc (empty D c p a j)]
      calc
        _ = baseIn D c p a (empty D c p a j) ≫ toFull D c p a (empty D c p a j) ≫ m := by
          rw [baseIn_toFull_assoc]
        _ = _ := by
          rw [show toFull D c p a (empty D c p a j) ≫ m =
            s.ι.app (empty D c p a j) from hm _]

end
end Support
end StableAdams.FiniteCellSpectra

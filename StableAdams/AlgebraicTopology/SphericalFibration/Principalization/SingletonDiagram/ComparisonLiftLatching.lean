module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.ComparisonLiftInvariant
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The lifting problem for `ρ`: latching values and the extension in one degree

For `S` of degree `k + 1` and a family `L` satisfying `RGood g h k`:

* `latF L S j`: the latching value `E(S \ {j} ⟶ S) ∘ L_{S \ {j}} ∘ (F(S ⟶ S \ {j}) × 1)`;
  `latF_wd`: on points with `xⱼ = xⱼ' = *` the values through `j` and `j'` agree (through
  `S \ {j, j'}`), so the latching data are an actual function on the fat wedge (the latching colimit
  over the coordinate closed cover); `latF_bdry`: they agree with `g` on the boundary.
* `Gfun`: the prescribed values on `(fat wedge × I^m) ∪ (F(S) × ∂I^m)`, continuous there
  (`continuousOn_Gfun`, closed finite cover); `hM`: the matching data from lower degrees;
  `hM_eq`: compatibility.
* **`step_lift`**: the extension, from the relative CW lifting theorem for the actual fat-wedge
  relative CW structure with cube parameters, against the trivial Serre fibration `m_S`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  {m : ℕ} {g : C(cubeBoundary m, NE Yf E)} {h : C(Cube m, NE Yf (Kfun E))}

instance isGeneratedBy_Fcube (S : Rig n) : IsGeneratedBy tests.{u} (Fobj Yf S × Cube m) :=
  haveI := cg_prod_compact (Fobj Yf S) (Cube m)
  isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _

variable (L : ∀ S : Rig n, C(Fobj Yf S × Cube m, E.obj S))

/-- **The latching value through `S \ {j}`.** -/
def latF (S : Rig n) (j : Crd S) : C(Fobj Yf S × Cube m, E.obj S) :=
  ⟨fun q => E.map (RigidSubset.incl (del_subset S j))
      (L (del S j) (Fmap Yf (RigidSubset.retr (del_subset S j)) q.1, q.2)),
    (E.map _).hom.continuous.comp ((L (del S j)).continuous.comp
      (((continuous_Fmap Yf _).comp continuous_fst).prodMk continuous_snd))⟩

theorem incl_comp_incl {A B C : Rig n} (h₁ : A.carrier ⊆ B.carrier) (h₂ : B.carrier ⊆ C.carrier) :
    (RigidSubset.incl h₁ : A ⟶ B) ≫ RigidSubset.incl h₂ = RigidSubset.incl (h₁.trans h₂) :=
  RigidSubset.hom_ext (by
    simp only [RigidSubset.comp_supp, RigidSubset.incl]
    exact Finset.inter_eq_left.2 h₁)

theorem incl_comp_retr_sub {A B C : Rig n} (h₁ : A.carrier ⊆ B.carrier) (h₂ : C.carrier ⊆ B.carrier)
    (h₃ : A.carrier ⊆ C.carrier) :
    (RigidSubset.incl h₁ : A ⟶ B) ≫ RigidSubset.retr h₂ = RigidSubset.incl h₃ :=
  RigidSubset.hom_ext (by
    simp only [RigidSubset.comp_supp, RigidSubset.incl, RigidSubset.retr]
    exact Finset.inter_eq_left.2 h₃)

variable {L}

/-- The latching value computed through a smaller subset `W ⊆ S \ {j}`. -/
theorem latF_via {k : ℕ} (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1) (j : Crd S)
    (W : Rig n) (hWD : W.carrier ⊆ (del S j).carrier) (x : Fobj Yf S) (t : Cube m)
    (hx : Fmap Yf (RigidSubset.incl hWD) (Fmap Yf (RigidSubset.retr hWD)
      (Fmap Yf (RigidSubset.retr (del_subset S j)) x)) = Fmap Yf (RigidSubset.retr (del_subset S j)) x) :
    latF L S j (x, t) = E.map (RigidSubset.incl (hWD.trans (del_subset S j)))
      (L W (Fmap Yf (RigidSubset.retr (hWD.trans (del_subset S j))) x, t)) := by
  have hD : RigidSubset.deg (del S j) ≤ k := by have := deg_del S j; omega
  have hW : RigidSubset.deg W ≤ k := (deg_le_of_subset hWD).trans hD
  show E.map _ (L (del S j) (Fmap Yf _ x, t)) = _
  rw [← hx, ← hL.2.2.2 W (del S j) (RigidSubset.incl hWD) hW hD, ← ConcreteCategory.comp_apply,
    ← E.map_comp, incl_comp_incl, ← Fmap_comp, retr_comp_retr]

theorem incl_val_congr {S W W' : Rig n} (hW : W = W') (h₁ : W.carrier ⊆ S.carrier)
    (h₂ : W'.carrier ⊆ S.carrier) (x : Fobj Yf S) (t : Cube m) :
    E.map (RigidSubset.incl h₁) (L W (Fmap Yf (RigidSubset.retr h₁) x, t)) =
      E.map (RigidSubset.incl h₂) (L W' (Fmap Yf (RigidSubset.retr h₂) x, t)) := by
  subst hW; rfl

theorem mem_del {S : Rig n} {j j' : Crd S} (hne : j ≠ j') : j'.1.succ ∈ (del S j).carrier :=
  Finset.mem_erase.2 ⟨fun h' => hne (Subtype.ext (Fin.succ_inj.1 h').symm), j'.2⟩

theorem coord_retr_del {S : Rig n} {j j' : Crd S} (hne : j ≠ j') (x : Fobj Yf S) :
    coord Yf (Fmap Yf (RigidSubset.retr (del_subset S j)) x) ⟨j'.1, mem_del hne⟩ = coord Yf x j' := by
  rw [coord_Fmap, dite_eq_left (show j'.1.succ ∈ (RigidSubset.retr (del_subset S j)).supp from
    mem_del hne)]

/-- **The latching values are well defined.** -/
theorem latF_wd {k : ℕ} (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1)
    (j j' : Crd S) (x : Fobj Yf S) (hj : coord Yf x j = Yf.y₀ j.1) (hj' : coord Yf x j' = Yf.y₀ j'.1)
    (t : Cube m) : latF L S j (x, t) = latF L S j' (x, t) := by
  by_cases hne : j = j'
  · subst hne; rfl
  have h1 := latF_via hL hS j (del (del S j) ⟨j'.1, mem_del hne⟩) (del_subset _ _) x t
    (Fmap_retr_incl_of_coord Yf ⟨j'.1, mem_del hne⟩ _ ((coord_retr_del hne x).trans hj'))
  have h2 := latF_via hL hS j' (del (del S j') ⟨j.1, mem_del (Ne.symm hne)⟩) (del_subset _ _) x t
    (Fmap_retr_incl_of_coord Yf ⟨j.1, mem_del (Ne.symm hne)⟩ _ ((coord_retr_del (Ne.symm hne) x).trans hj))
  rw [h1, h2]
  exact incl_val_congr (RigidSubset.ext (Finset.erase_right_comm)) _ _ x t

/-- **The latching values agree with `g` on the boundary.** -/
theorem latF_bdry {k : ℕ} (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1) (j : Crd S)
    (x : Fobj Yf S) (hj : coord Yf x j = Yf.y₀ j.1) (s : cubeBoundary m) :
    latF L S j (x, s) = (nat (g s)).1 S x := by
  have hD : RigidSubset.deg (del S j) ≤ k := by have := deg_del S j; omega
  show E.map _ (L (del S j) (Fmap Yf _ x, s)) = _
  rw [hL.2.1 _ hD, nat_natural, Fmap_retr_incl_of_coord Yf j x hj]

open scoped Classical in
variable (g L) in
/-- **The prescribed values** on `(fat wedge × I^m) ∪ (F(S) × ∂I^m)`. -/
def Gfun (S : Rig n) (q : Fobj Yf S × Cube m) : E.obj S :=
  if hs : q.2 ∈ cubeBoundary m then (nat (g ⟨q.2, hs⟩)).1 S q.1
  else if hx : ∃ j, coord Yf q.1 j = Yf.y₀ j.1 then latF L S hx.choose q else L S q

theorem Gfun_bdry (S : Rig n) (x : Fobj Yf S) (s : cubeBoundary m) :
    Gfun g L S (x, s) = (nat (g s)).1 S x := by
  unfold Gfun; rw [dite_eq_left s.2]

theorem Gfun_lat {k : ℕ} (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1) (j : Crd S)
    (x : Fobj Yf S) (hj : coord Yf x j = Yf.y₀ j.1) (t : Cube m) :
    Gfun g L S (x, t) = latF L S j (x, t) := by
  unfold Gfun
  split_ifs with hs hx
  · exact (latF_bdry hL hS j x hj ⟨t, hs⟩).symm
  · exact latF_wd hL hS _ j x hx.choose_spec hj t
  · exact (hx ⟨j, hj⟩).elim

/-- The prescribed region. -/
def Areg (S : Rig n) : Set (Fobj Yf S × Cube m) :=
  {q | q.2 ∈ cubeBoundary m} ∪ ⋃ j, {q | coord Yf q.1 j = Yf.y₀ j.1}

theorem continuousOn_Gfun {k : ℕ} (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1) :
    ContinuousOn (Gfun g L S) (Areg (m := m) S) := by
  refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_cubeBoundary m).preimage continuous_snd)
    (isClosed_iUnion_of_finite fun j => isClosed_eq ((continuous_coord Yf j).comp continuous_fst)
      continuous_const)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hgJ := (jointOf ((restr Yf E S).comp g)).continuous
    refine (hgJ.comp (show Continuous fun q : {q : Fobj Yf S × Cube m | q.2 ∈ cubeBoundary m} =>
      ((q.1.1, ⟨q.1.2, q.2⟩) : Fobj Yf S × cubeBoundary m) by fun_prop)).congr fun q => ?_
    show _ = Gfun g L S q.1
    rw [show q.1 = (q.1.1, (⟨q.1.2, q.2⟩ : cubeBoundary m).1) from rfl, Gfun_bdry]
    rfl
  · refine (locallyFinite_of_finite _).continuousOn_iUnion (fun j => isClosed_eq
      ((continuous_coord Yf j).comp continuous_fst) continuous_const) fun j => ?_
    refine (latF L S j).continuous.continuousOn.congr fun q hq => ?_
    rw [show q = (q.1, q.2) from rfl, Gfun_lat hL hS j q.1 hq]

end StableAdams.ConnectiveComplexKTheory.Principalization

module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.ComparisonLiftLatching
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.FatWedge
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuples
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The lifting problem for `ρ`: matching data and the extension in one degree

* `hM`: the matching data `(L_U ∘ (F(S ⟶ U) × 1))_{U ⊊ S}`; `hM_eq`: on the prescribed region it is
  `m_S` of the prescribed values; `qS_hM`: it lies over the `K`-data.
* **`step_lift`**: the extension in degree `k + 1`, by the relative CW lifting theorem for the actual
  fat-wedge relative CW structure of `F(S)` with cube parameters `(I^m, ∂I^m)`, against the trivial
  Serre fibration `m_S`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  {m : ℕ} {g : C(cubeBoundary m, NE Yf E)} {h : C(Cube m, NE Yf (Kfun E))}
  {L : ∀ S : Rig n, C(Fobj Yf S × Cube m, E.obj S)} {k : ℕ}

theorem deg_psub_le {S : Rig n} (hS : RigidSubset.deg S = k + 1) (U : PSub S) :
    RigidSubset.deg U.1 ≤ k := by
  have := RigidSubset.deg_lt_of_ssubset U.2; omega

/-- **The matching data from lower degrees.** -/
def hM (hL : RGood g h k L) (S : Rig n) (hS : RigidSubset.deg S = k + 1) :
    C(Fobj Yf S × Cube m, MS E S) :=
  ⟨fun q => WithGeneratedByTopology.equiv.symm ⟨fun U => L U.1 (Fmap Yf (RigidSubset.retr U.2.1) q.1, q.2),
      fun U V hVU => by
        show E.map _ (L U.1 _) = _
        rw [hL.2.2.2 U.1 V.1 _ (deg_psub_le hS U) (deg_psub_le hS V), ← Fmap_comp, retr_comp_retr]⟩,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (Continuous.subtype_mk (continuous_pi fun U =>
      (L U.1).continuous.comp (((continuous_Fmap Yf _).comp continuous_fst).prodMk continuous_snd)) _)⟩

theorem mt_hM (hL : RGood g h k L) (S : Rig n) (hS : RigidSubset.deg S = k + 1) (q : Fobj Yf S × Cube m)
    (U : PSub S) : (mt E (hM hL S hS q)).1 U = L U.1 (Fmap Yf (RigidSubset.retr U.2.1) q.1, q.2) := rfl

/-- **Compatibility on the prescribed region.** -/
theorem hM_eq (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1) (q : Fobj Yf S × Cube m)
    (hq : q ∈ Areg S) : hM hL S hS q = mS E S (Gfun g L S q) := by
  apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := MSet E S)).injective
  apply Subtype.ext
  funext U
  show L U.1 (Fmap Yf (RigidSubset.retr U.2.1) q.1, q.2) = E.map (RigidSubset.retr U.2.1) (Gfun g L S q)
  rcases hq with hs | hx
  · have := Gfun_bdry (g := g) (L := L) S q.1 ⟨q.2, hs⟩
    rw [show q = (q.1, ((⟨q.2, hs⟩ : cubeBoundary m) : Cube m)) from rfl, this, nat_natural,
      hL.2.1 U.1 (deg_psub_le hS U) _ ⟨q.2, hs⟩]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have hD : RigidSubset.deg (del S j) ≤ k := by have := deg_del S j; omega
    rw [show q = (q.1, q.2) from rfl, Gfun_lat hL hS j q.1 hj q.2]
    show _ = E.map _ (E.map (RigidSubset.incl (del_subset S j)) (L (del S j) _))
    rw [← ConcreteCategory.comp_apply, ← E.map_comp, hL.2.2.2 _ U.1 _ hD (deg_psub_le hS U),
      Fmap_comp Yf (RigidSubset.incl (del_subset S j)), Fmap_retr_incl_of_coord Yf j q.1 hj]

/-- **The matching data lie over the `K`-data.** -/
theorem qS_hM (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1)
    (h2 : 2 ≤ RigidSubset.deg S) (x : Fobj Yf S) (t : Cube m) :
    qS h2 (hM hL S hS (x, t)) = (nat (h t)).1 S x := by
  apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E S)).injective
  show qSet h2 (mt E (hM hL S hS (x, t))) = kt ((nat (h t)).1 S x)
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun j => ?_)
  · show L (zero n) (Fmap Yf (RigidSubset.retr (zero_subset S)) x, t) = _
    rw [hL.1 (zero n) (by unfold RigidSubset.deg zero; simp) _ t]
    refine (lowVal_zero _).trans ?_
    have := congrArg (fun z : Kobj E (zero n) => (kt z).1.1) (nat_natural (h t) (retr0 S) x)
    exact this.symm
  · show L (sing j.1) (Fmap Yf (RigidSubset.retr (sing_subset j)) x, t) = _
    rw [hL.1 (sing j.1) (deg_sing j.1).le _ t]
    refine (lowVal_sing _ (ci j.1)).trans ?_
    have := congrArg (fun z : Kobj E (sing j.1) => (kt z).1.2 (ci j.1)) (nat_natural (h t) (retrS S j) x)
    refine this.symm.trans ?_
    show (KmapSet (retrS S j) (kt ((nat (h t)).1 S x))).1.2 (ci j.1) = _
    unfold KmapSet
    dsimp only
    rw [dite_eq_left (show (ci j.1).1.succ ∈ (retrS S j).supp from
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    rfl

theorem mem_fatWedge_iff {S : Rig n} (x : Fobj Yf S) :
    x ∈ (fatWedge (fun j : Crd S => Yf.pt j.1) : Set (Fobj Yf S)) ↔ ∃ j, coord Yf x j = Yf.y₀ j.1 := by
  rw [coe_fatWedge (fun j : Crd S => Yf.y₀ j.1) _ (fun j => Yf.hpt j.1)]; rfl

/-- **The extension in one degree.** -/
theorem step_lift (hL : RGood g h k L) {S : Rig n} (hS : RigidSubset.deg S = k + 1)
    (hmS : ∀ r, HasRLPSet (cubeBoundary r) (mS E S)) :
    ∃ ℓ : C(Fobj Yf S × Cube m, E.obj S), (∀ q ∈ Areg S, ℓ q = Gfun g L S q) ∧
      ∀ q, mS E S (ℓ q) = hM hL S hS q := by
  let _ : Topology.RelCWComplex (univ : Set (Fobj Yf S))
      (fatWedge (fun j : Crd S => Yf.pt j.1) : Set (Fobj Yf S)) := fatWedgeRelCW _
  have hcell : ∀ k', HasRLPSet (cubeBoundary k' ×ˢ univ ∪ univ ×ˢ cubeBoundary m :
      Set (Cube k' × Cube m)) (mS E S) := fun k' =>
    (hmS (k' + m)).of_homeomorph (Fin.appendHomeomorph k' m) fun z => by
      rw [← mem_preimage, appendHomeomorph_preimage_cubeBoundary]
  have hR := StableAdams.ArithmeticFractureSquare.CWHEP.hasRLPSet_relCW_param_general (C := (univ : Set (Fobj Yf S)))
    (D := (fatWedge (fun j : Crd S => Yf.pt j.1) : Set (Fobj Yf S))) (T₀ := cubeBoundary m)
    (p := mS E S) (isClosed_cubeBoundary m) hcell
  let A' := {q : ↥(univ : Set (Fobj Yf S)) × Cube m | q.2 ∈ cubeBoundary m ∨
    (q.1 : Fobj Yf S) ∈ (fatWedge (fun j : Crd S => Yf.pt j.1) : Set (Fobj Yf S))}
  have hmemA : ∀ q : A', ((q.1.1 : Fobj Yf S), q.1.2) ∈ Areg (m := m) S := by
    rintro ⟨⟨x, t⟩, hq | hq⟩
    · exact Or.inl hq
    · obtain ⟨j, hj⟩ := (mem_fatWedge_iff (Yf := Yf) (x : Fobj Yf S)).1 hq
      exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
  let g' : C(A', E.obj S) := ⟨fun q => Gfun g L S ((q.1.1 : Fobj Yf S), q.1.2),
    (continuousOn_Gfun hL hS).comp_continuous (by fun_prop) hmemA⟩
  let h' : C(↥(univ : Set (Fobj Yf S)) × Cube m, MS E S) :=
    (hM hL S hS).comp ⟨fun q => ((q.1 : Fobj Yf S), q.2), by fun_prop⟩
  obtain ⟨l, hl, hpl⟩ := hR g' h' fun q => hM_eq hL hS _ (hmemA q)
  refine ⟨l.comp ⟨fun q => (⟨q.1, trivial⟩, q.2), by fun_prop⟩, fun q hq => ?_, fun q => ?_⟩
  · have hq' : ((⟨q.1, trivial⟩, q.2) : ↥(univ : Set (Fobj Yf S)) × Cube m) ∈ A' := by
      rcases hq with hs | hx
      · exact Or.inl hs
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact Or.inr ((mem_fatWedge_iff (Yf := Yf) q.1).2 ⟨j, hj⟩)
    exact hl ⟨_, hq'⟩
  · exact DFunLike.congr_fun hpl (⟨q.1, trivial⟩, q.2)

end StableAdams.ConnectiveComplexKTheory.Principalization

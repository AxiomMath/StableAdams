module

public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.EndpointCylinder
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coCartesian relative nerve of a quasicategory-valued diagram

For a small category `B` and a strict diagram `Y : B ⥤ SSet` with every `Y(b)` a quasicategory:

* `hornZero_fill_degenerate`: in a quasicategory, every `Λ^0[N]` horn (`N ≥ 2`) whose edge `01` is
  degenerate has a filler (`PrefixSlice.hornZero_lift_of_inverse` over `X ⟶ Δ[0]`, with the degenerate
  inverse data);
* **`proj_innerFibration`**: `R_B Y → N B` is an inner fibration (inner horns reduce, through the
  last-vertex horn `hornY`, to inner horns of `Y(b(q))`);
* **`isCoCartesian_of_topv_degenerate`**: an edge of `R_B Y` whose top value in `Y(b(1))` is degenerate
  is coCartesian (prefix-slice criterion: the induced `Λ^0` horn has a degenerate first edge);
* **`proj_coCartesianFibration`**: `R_B Y → N B` is a coCartesian fibration, every base edge lifting
  from every vertex by a coCartesian edge with degenerate top value.
-/

open CategoryTheory Simplicial Opposite SSet MorphismProperty

universe u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve

/-! ### Degenerate initial horns in a quasicategory -/

lemma toPt_uniq {K : SSet.{u}} (f g : K ⟶ Δ[0]) : f = g := by
  ext

instance innerFibration_toPt (X : SSet.{u}) [Quasicategory X] : InnerFibration (toPt X) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  constructor
  intro h σ sq
  obtain ⟨w, hw⟩ := Quasicategory.hornFilling h0 hn h
  exact ⟨⟨⟨w, hw.symm, toPt_uniq _ _⟩⟩⟩

/-- **Initial horns with a degenerate first edge have fillers in a quasicategory.** -/
theorem hornZero_fill_degenerate {X : SSet.{u}} [Quasicategory X] {N : ℕ} (hN : 2 ≤ N)
    (a : (horn.{u} N 0 : SSet.{u}) ⟶ X) (x₀ : (Δ[0] : SSet.{u}) ⟶ X)
    (he : hornEdge N hN ≫ a = toPt _ ≫ x₀) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ X, (horn N 0).ι ≫ l = a := by
  have c : ∀ {K L : SSet.{u}} (f : K ⟶ L) (g : L ⟶ Δ[0]), f ≫ g ≫ x₀ = toPt K ≫ x₀ := fun f g => by
    rw [← Category.assoc, toPt_uniq (f ≫ g) (toPt _)]
  obtain ⟨l, hl, -⟩ := PrefixSlice.hornZero_lift_of_inverse (toPt X) hN a (toPt _) (toPt_uniq _ _)
    (toPt _ ≫ x₀) (toPt _ ≫ x₀) (toPt _ ≫ x₀)
    (by simp only [he, c]) (by simp only [c]) (by simp only [he, c])
    (by simp only [c]) (by simp only [he, c]) (by simp only [he, c])
  exact ⟨l, hl⟩

/-! ### The inner fibration -/

variable {B : Type u} [SmallCategory B] {Y : B ⥤ SSet.{u}}

/-- **The relative nerve of a quasicategory-valued diagram is an inner fibration.** -/
theorem proj_innerFibration [∀ b, Quasicategory (Y.obj b)] : InnerFibration (proj Y) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  constructor
  intro h σ sq
  obtain ⟨w', hw⟩ := Quasicategory.hornFilling h0 hn (hornY h σ sq.w)
  exact ⟨⟨⟨RelNerve.lift h σ sq.w hn w' hw, horn_lift h σ sq.w hn w' hw, lift_proj h σ sq.w hn w' hw⟩⟩⟩

/-! ### Edges with degenerate top value are coCartesian -/

/-- The first edge of the induced horn of a `Λ^0` problem whose first edge has a degenerate top value
is degenerate. -/
lemma hornY_edge_degenerate {n : ℕ} (hN : 2 ≤ n + 1) (a : (horn.{u} (n + 1) 0 : SSet.{u}) ⟶ RN Y)
    (σ : Δ[n + 1] ⟶ nerve B) (w : a ≫ proj Y = (horn (n + 1) 0).ι ≫ σ)
    (hdeg : ∀ (t : Simp Y 1), t = SSet.yonedaEquiv (hornEdge (n + 1) hN ≫ a) →
      ∃ z, topv t = (Y.obj (t.b.obj (Fin.last 1))).map (SimplexCategory.σ 0).op z) :
    ∃ x₀ : (Δ[0] : SSet.{u}) ⟶ Y.obj ((bch σ).obj (Fin.last (n + 1))),
      hornEdge (n + 1) hN ≫ hornY a σ w = toPt _ ≫ x₀ := by
  set xE := SSet.yonedaEquiv (hornEdge (n + 1) hN)
  have hE : a.app _ xE = SSet.yonedaEquiv (hornEdge (n + 1) hN ≫ a) :=
    (SSet.yonedaEquiv_comp _ _).symm
  obtain ⟨z, hz⟩ := hdeg _ hE
  let φ := eqToHom (congrArg (fun c : ComposableArrows B 1 => Y.obj (c.obj (Fin.last 1))) (hbx a σ w xE))
  let ψ := tr Y (bch σ) (Fin.le_last ((stdSimplex.objEquiv xE.1).toOrderHom (Fin.last 1)))
  refine ⟨SSet.yonedaEquiv.symm (ψ.app _ (φ.app _ z)), ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change ψ.app _ (φ.app _ (topv (a.app _ xE))) = _
  rw [hz, NatTrans.naturality_apply φ]
  erw [NatTrans.naturality_apply ψ]
  rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv (toPt (Δ[1] : SSet.{u})) =
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0) from pt_subsingleton _ _,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]

/-- **An edge with degenerate top value is coCartesian.** -/
theorem isCoCartesian_of_topv_degenerate [∀ b, Quasicategory (Y.obj b)] (t : Simp Y 1)
    (z : (Y.obj (t.b.obj (Fin.last 1))).obj (op ⦋0⦌))
    (hz : topv t = (Y.obj (t.b.obj (Fin.last 1))).map (SimplexCategory.σ 0).op z) :
    PrefixSlice.IsCoCartesian (proj Y) (SSet.yonedaEquiv.symm (t : (RN Y).obj (op ⦋1⦌))) := by
  rw [PrefixSlice.isCoCartesian_iff]
  intro N hN a σ hab he
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨x₀, hx₀⟩ := hornY_edge_degenerate hN a σ hab (fun t' ht' => by
    rw [he] at ht'
    erw [Equiv.apply_symm_apply] at ht'
    subst ht'
    exact ⟨z, hz⟩)
  obtain ⟨w', hw'⟩ := hornZero_fill_degenerate hN (hornY a σ hab) x₀ hx₀
  have hi : (0 : Fin (n + 2)) < Fin.last (n + 1) := by rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.val_last]; omega
  exact ⟨RelNerve.lift a σ hab hi w' hw'.symm, horn_lift a σ hab hi w' hw'.symm,
    lift_proj a σ hab hi w' hw'.symm⟩

/-- `topv t` is the top evaluation `ev t 𝟙`. -/
lemma topv_eq_ev {m : ℕ} (t : Simp Y m) : HEq (topv t) (ev t (𝟙 ⦋m⦌)) :=
  (topv_heq (mapSimp_id t)).symm

lemma top_not_mem_horn10 :
    stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) ∉ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
  rw [mem_horn_iff, not_not]
  refine Set.eq_univ_of_forall fun k => Or.inl ⟨k, ?_⟩
  rfl

/-- **The relative nerve of a quasicategory-valued diagram is a coCartesian fibration**: every base
edge lifts from every vertex by a coCartesian edge (with degenerate top value). -/
theorem proj_coCartesianFibration [∀ b, Quasicategory (Y.obj b)] :
    CoCart.IsCoCartesianFibration (proj Y) := by
  refine ⟨proj_innerFibration, fun e₀ x hx => ?_⟩
  let iso : (Δ[0] : SSet.{u}) ≅ ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    stdSimplex.faceSingletonIso (0 : Fin 2) ≪≫ Subcomplex.eqToIso horn_one_zero.symm
  have hι : iso.hom ≫ Λ[1, 0].ι = stdSimplex.δ 1 := stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ
  let h : ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ RN Y := iso.inv ≫ x
  have w : h ≫ proj Y = Λ[1, 0].ι ≫ e₀ := by
    rw [← cancel_epi iso.hom, Category.assoc, Iso.hom_inv_id_assoc, hx, ← Category.assoc, hι]
  let v : (Δ[0] : SSet.{u}) ⟶ Y.obj ((bch e₀).obj (Fin.last 1)) := iso.hom ≫ hornY h e₀ w
  let w' : (Δ[1] : SSet.{u}) ⟶ Y.obj ((bch e₀).obj (Fin.last 1)) := toPt _ ≫ v
  have hid : Λ[1, 0].ι ≫ toPt (Δ[1] : SSet.{u}) ≫ iso.hom = 𝟙 _ := by
    rw [← cancel_mono iso.inv]
    exact toPt_uniq _ _
  have hw : hornY h e₀ w = Λ[1, 0].ι ≫ w' := by
    change hornY h e₀ w = Λ[1, 0].ι ≫ toPt _ ≫ iso.hom ≫ hornY h e₀ w
    rw [← Category.assoc (toPt _), ← Category.assoc, hid, Category.id_comp]
  have hi : (0 : Fin 2) < Fin.last 1 := by decide
  refine ⟨RelNerve.lift h e₀ w hi w' hw, ?_, lift_proj h e₀ w hi w' hw, ?_⟩
  · rw [← hι, Category.assoc, horn_lift h e₀ w hi w' hw, Iso.hom_inv_id_assoc]
  · let t := (famFill h e₀ w hi w' hw).toSimp
    let z := (tr Y (bch e₀) (le_of_eq (last_of_not_mem_horn.{u} hi (𝟙 ⦋1⦌) top_not_mem_horn10.{u}).symm)).app _
      (v.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
    refine isCoCartesian_of_topv_degenerate t z (eq_of_heq ((topv_eq_ev t).trans (heq_of_eq ?_)))
    rw [LVFam.ev_toSimp]
    change zfill h e₀ w hi w' (𝟙 ⦋1⦌) = _
    rw [zfill_neg h e₀ w hi w' (𝟙 ⦋1⦌) top_not_mem_horn10.{u}]
    change (tr Y (bch e₀) _).app _ (v.app _ ((toPt (Δ[1] : SSet.{u})).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) = _
    rw [show (toPt (Δ[1] : SSet.{u})).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      (Δ[0] : SSet.{u}).map (SimplexCategory.σ 0).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) from pt_subsingleton _ _,
      NatTrans.naturality_apply v]
    erw [NatTrans.naturality_apply (tr Y (bch e₀) _)]
    rfl

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end

import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! Conditional reduction for a single cycle. The arithmetic inputs are
explicit hypotheses. No implementation of an arithmetic frame is assumed
by the Lean environment. See README.md for the map to the manuscript. -/

open CategoryTheory CategoryTheory.Limits Filter Topology
noncomputable section
namespace SyntheticCycle

section Slots
variable {C : Type*} [Category C] [HasZeroMorphisms C]
variable {I : Type*} {X : C} {A : I → C} (i : ∀ a, A a ⟶ X)

/-- At a common wide top X, the degree-zero slot is the joint cokernel. -/
structure Slot (S : Set I) where
  obj : C
  π : X ⟶ obj
  epi : Epi π
  kill : ∀ a ∈ S, i a ≫ π = 0
  desc : ∀ {Y : C} (q : X ⟶ Y), (∀ a ∈ S, i a ≫ q = 0) →
    ∃ f : obj ⟶ Y, π ≫ f = q

def Slot.empty : Slot i ∅ where
  obj := X
  π := 𝟙 X
  epi := inferInstanceAs (Epi (𝟙 X))
  kill := by simp
  desc := fun f _ => ⟨f, Category.id_comp _⟩

/-- Attach a cut at a wide top. The long exact sequence supplies the
cokernel q, while e is the quotient at the shifted top. -/
def Slot.attach {S : Set I} {s : I} (B : Slot i S) {Y Z : C}
    (e : A s ⟶ Y) [Epi e] (r : Y ⟶ B.obj) (q : B.obj ⟶ Z) [Epi q]
    (sq : i s ≫ B.π = e ≫ r) (zero : r ≫ q = 0)
    (lift : ∀ {W : C} (f : B.obj ⟶ W), r ≫ f = 0 → ∃ g : Z ⟶ W, q ≫ g = f) :
    Slot i (insert s S) where
  obj := Z
  π := B.π ≫ q
  epi := by letI := B.epi; infer_instance
  kill := by
    intro k hk
    rw [← Category.assoc]
    rcases (show k = s ∨ k ∈ S from hk) with rfl | h
    · rw [sq, Category.assoc, zero, comp_zero]
    · rw [B.kill k h, zero_comp]
  desc := by
    intro W f hf
    obtain ⟨u, hu⟩ := B.desc f (fun a ha => hf a (Or.inr ha))
    have hr : r ≫ u = 0 := by
      rw [← cancel_epi e, ← Category.assoc, ← sq, Category.assoc, hu,
        hf s (Or.inl rfl), comp_zero]
    obtain ⟨g, hg⟩ := lift u hr
    exact ⟨g, by rw [Category.assoc, hg, hu]⟩

/-- Naturality square from the shifted pair slot, with zero bottom arrow. -/
def Guard (a b g : I) : Prop :=
  ∃ (Q : Slot i {a,b}) (Y : C) (p : A g ⟶ Y) (u : Y ⟶ Q.obj),
    i g ≫ Q.π = p ≫ u ∧ u = 0

/-- Generate all successive guards, including the terminal pin. -/
inductive Reach (S : Set I) : I → Prop
  | leaf {a} : a ∈ S → Reach S a
  | join {a b g} : Reach S a → Reach S b → Guard i a b g → Reach S g

variable {i} {S : Set I} {p s : I}

theorem kills (Q : Slot i S) (hp : Reach i S p) : i p ≫ Q.π = 0 := by
  induction hp with
  | leaf ha => exact Q.kill _ ha
  | @join a b g _ _ h ha hb =>
    obtain ⟨B, Y, v, u, hu, hz⟩ := h
    obtain ⟨f, hf⟩ := B.desc Q.π (by
      intro k hk
      rcases (show k = a ∨ k = b from hk) with rfl | rfl
      · exact ha
      · exact hb)
    rw [← hf, ← Category.assoc, hu, hz, comp_zero, zero_comp]

/-- The quotient arrow goes from the marked tree to the cycle.
The possible minus-first cohomology of the cycle is subtracted. -/
theorem cone_compare (T : Slot i (insert p S)) (Z : Slot i (insert s S))
    (hp : Reach i (insert s S) p) (len : C → ℝ)
    (mono : ∀ {Y W : C} (f : Y ⟶ W), Epi f → len W ≤ len Y)
    {neg : ℝ} (hn : 0 ≤ neg) :
    (∃ f : T.obj ⟶ Z.obj, Epi f ∧ T.π ≫ f = Z.π) ∧
    len Z.obj - neg ≤ len T.obj := by
  obtain ⟨f, hf⟩ := T.desc Z.π (by
    intro k hk
    rcases (show k = p ∨ k ∈ S from hk) with rfl | h
    · exact kills Z hp
    · exact Z.kill k (Or.inr h))
  letI := Z.epi
  have he : Epi f := epi_of_epi_fac hf
  exact ⟨⟨f, he, hf⟩, (sub_le_self _ hn).trans (mono f he)⟩
end Slots

/-- A tail estimate at the zero ordinates, enumerated with multiplicities.
The bound is uniform in the index, up to a fixed summable weight. -/
def SmallSpectrum (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ (w δ : ℕ → ℝ) (W : ℝ), HasSum w W ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ j k, |a j k| ≤ δ j * w k

theorem SmallSpectrum.vanish {a : ℕ → ℕ → ℝ} (h : SmallSpectrum a)
    (ha : ∀ j, Summable (a j)) :
    Tendsto (fun j => ∑' k, a j k) atTop (𝓝 0) := by
  obtain ⟨w, δ, W, hw, hd, hb⟩ := h
  have ht : Tendsto (fun j => δ j * W) atTop (𝓝 0) := by
    simpa using hd.mul_const W
  have hl := ht.neg
  rw [neg_zero] at hl
  apply hl.squeeze ht
  · intro j
    exact hasSum_le (fun k => (abs_le.mp (hb j k)).1) (hw.mul_left (δ j)).neg (ha j).hasSum
  · intro j
    exact hasSum_le (fun k => (abs_le.mp (hb j k)).2) (ha j).hasSum (hw.mul_left (δ j))

section Formula
variable {K D E : Type*}
-- K indexes the widths and the NEGATED energies. One term for each matching.
variable (terms : Finset (Finset K)) (data : D → K → ℝ) (χ : D → ℝ) (L : D → ℕ → ℝ) (c : ℝ)

def matching (x : K → ℝ) := ∑ t ∈ terms, ∏ k ∈ t, x k

theorem matching_limit {x : ℕ → K → ℝ} {z : K → ℝ}
    (hx : ∀ k, Tendsto (fun j => x j k) atTop (𝓝 (z k))) :
    Tendsto (fun j => c * matching terms (x j)) atTop (𝓝 (c * matching terms z)) := by
  unfold matching
  exact (tendsto_finset_sum _ fun t _ => tendsto_finset_prod t fun k _ => hx k).const_mul c

def predicted (d : D) := c * matching terms (data d) - c * ∑' k, L d k

/-- The two forest endpoints bracket χ. All three vectors of widths and
signed energies have the same coordinatewise limit. No continuity of χ. -/
def Bracket (d : ℕ → D) : Prop :=
  ∃ (lo hi : ℕ → D) (z : K → ℝ),
    (∀ j, c * matching terms (data (lo j)) ≤ χ (d j)) ∧
    (∀ j, χ (d j) ≤ c * matching terms (data (hi j))) ∧
    ∀ f ∈ ({lo, d, hi} : Set (ℕ → D)), ∀ k,
      Tendsto (fun j => data (f j) k) atTop (𝓝 (z k))

theorem boundary (summable : ∀ x, Summable (L x)) {d : ℕ → D}
    (hf : Bracket terms data χ c d) (hs : SmallSpectrum (L ∘ d)) :
    Tendsto (fun j => χ (d j) - predicted terms data L c (d j)) atTop (𝓝 0) := by
  obtain ⟨lo, hi, z, h₁, h₂, hz⟩ := hf
  have lim (f) (h : f ∈ ({lo, d, hi} : Set (ℕ → D))) :=
    matching_limit terms c (x := data ∘ f) (hz f h)
  have hχ : Tendsto (fun j => χ (d j)) atTop (𝓝 (c * matching terms z)) :=
    (lim lo (by simp)).squeeze (lim hi (by simp)) h₁ h₂
  simpa only [Function.comp_apply, mul_zero, sub_zero, sub_self, predicted] using
    hχ.sub ((lim d (by simp)).sub ((hs.vanish (fun j => summable (d j))).const_mul c))

/-- The empty corner has coefficient +1. Orientation is handled externally. -/
def alt (edges : Finset E) (v : Finset E → ℝ) :=
  ∑ S ∈ edges.powerset, (-1 : ℝ)^S.card * v S

theorem alt_limit {edges : Finset E} {x : ℝ} {v : ℕ → Finset E → ℝ}
    (h₀ : ∀ j, v j ∅ = x)
    (h : ∀ S ⊆ edges, S ≠ ∅ → Tendsto (fun j => v j S) atTop (𝓝 0)) :
    Tendsto (fun j => alt edges (v j)) atTop (𝓝 x) := by
  classical
  let a := fun S : Finset E => if S = ∅ then x else (0 : ℝ)
  have hv (S) (hm : S ∈ edges.powerset) :
      Tendsto (fun j => (-1 : ℝ)^S.card * v j S) atTop (𝓝 (a S)) := by
    by_cases he : S = ∅
    · simp [he, h₀, a, tendsto_const_nhds]
    · simpa [a, he] using (h S (Finset.mem_powerset.mp hm) he).const_mul ((-1 : ℝ)^S.card)
  have ht := tendsto_finset_sum edges.powerset hv
  have ha : ∑ S ∈ edges.powerset, a S = x := by
    rw [Finset.sum_eq_single ∅]
    · simp [a]
    · intro S _ he
      simp [a, he]
    · simp
  rw [ha] at ht
  exact ht

variable (C : Type*) [Category C] [HasZeroMorphisms C] (I : Type*)

/-- One cell of a finite cut subdivision. The tree and cycle use the same X. -/
structure Cell where
  X : C
  A : I → C
  i : ∀ a, A a ⟶ X
  path : Set I
  pin : I
  closing : I
  tree : Slot i (insert pin path)
  cycle : Slot i (insert closing path)
  guard : Reach i (insert closing path) pin
  neg : ℝ
  nonneg : 0 ≤ neg

variable (len : C → ℝ)

/-- The geometric and analytic input for one oriented difference:
a telescoping subdivision and the integrated pin-cost estimate. -/
def Subdivision (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (t : Fin n → Cell C I),
    x = ∑ k, (len (t k).cycle.obj - (t k).neg) ∧
    ∑ k, len (t k).tree.obj ≤ y + ε

variable {C I len}
variable (mono : ∀ {Y W : C} (f : Y ⟶ W), Epi f → len W ≤ len Y)
include mono

theorem Subdivision.bound {x y : ℝ} (h : Subdivision C I len x y) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, t, hx, hy⟩ := h ε hε
  rw [hx]
  exact le_trans (Finset.sum_le_sum fun k _ =>
    (cone_compare (t k).tree (t k).cycle (t k).guard len mono (t k).nonneg).2) hy

/-- Conditional cycle formula. For each orientation use a possibly different
sequence of cubes. Nonempty corners approach a forest from both sides. -/
theorem cycle_formula (edges : Finset E) (d : D) (summable : ∀ x, Summable (L x))
    (cubes : ∀ σ ∈ ({1, -1} : Set ℝ), ∃ u : ℕ → Finset E → D,
      (∀ j, χ (u j ∅) - predicted terms data L c (u j ∅) =
        χ d - predicted terms data L c d) ∧
      (∀ j, Subdivision C I len (σ * alt edges (χ ∘ u j))
        (σ * alt edges (predicted terms data L c ∘ u j))) ∧
      ∀ S ⊆ edges, S ≠ ∅ →
        Bracket terms data χ c (fun j => u j S) ∧ SmallSpectrum (fun j => L (u j S))) :
    χ d = c * matching terms (data d) - c * ∑' k, L d k := by
  let P := predicted terms data L c
  have side (σ : ℝ) (hσ : σ ∈ ({1, -1} : Set ℝ)) : σ * (χ d - P d) ≤ 0 := by
    obtain ⟨u, hu, sub, face⟩ := cubes σ hσ
    let v := fun j S => χ (u j S) - P (u j S)
    have lim : Tendsto (fun j => alt edges (v j)) atTop (𝓝 (χ d - P d)) := by
      apply alt_limit (v := v)
      · intro j
        exact hu j
      · intro S hm he
        obtain ⟨hf, hs⟩ := face S hm he
        exact boundary terms data χ L c summable hf hs
    apply le_of_tendsto' (lim.const_mul σ)
    intro j
    have h := Subdivision.bound mono (sub j)
    simpa only [v, P, alt, mul_sub, Finset.sum_sub_distrib, Function.comp_apply] using
      sub_nonpos.mpr h
  have h₁ := side 1 (by simp)
  have h₂ := side (-1) (by simp)
  rw [one_mul] at h₁
  rw [neg_one_mul, neg_nonpos] at h₂
  exact sub_eq_zero.mp (le_antisymm h₁ h₂)
end Formula

/-- Three forward differences of the triangle matching polynomial.
The edge energies may be arbitrary functions of their own increments. -/
theorem triangle_mixed (x y z a b d e f g : ℝ) (A B F : ℝ → ℝ) :
    let M := fun i j k : ℝ =>
      let u := x + i*a + k*f
      let v := y + i*b + j*d
      let w := z + j*e + k*g
      u*v*w - w*A i - u*B j - v*F k
    M 1 1 1 - M 1 1 0 - M 1 0 1 - M 0 1 1 +
      M 1 0 0 + M 0 1 0 + M 0 0 1 - M 0 0 0 = a*d*g + b*e*f := by
  dsimp
  ring

#print axioms Slot.attach
#print axioms triangle_mixed
#print axioms cone_compare
#print axioms boundary
#print axioms cycle_formula

end SyntheticCycle

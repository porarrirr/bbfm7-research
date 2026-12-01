import Swarm.Contributions.BBFM7JointSourceFourier
import Mathlib.Analysis.Complex.Exponential

namespace Swarm.BBFM7.SourcePathKernel.JointFourier
noncomputable section

def phaseExp (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def centeredBit (p x : ℝ) : ℂ :=
  (1-(p:ℂ))*phaseExp (-p*x)+(p:ℂ)*phaseExp ((1-p)*x)

lemma phaseExp_add (x y : ℝ) :
    phaseExp (x+y) = phaseExp x * phaseExp y := by
  unfold phaseExp
  push_cast
  rw [add_mul, Complex.exp_add]

theorem centeredBit_rotate (p x : ℝ) :
    phaseExp (p*x) * centeredBit p x =
      1-(p:ℂ)+(p:ℂ)*phaseExp x := by
  unfold centeredBit
  calc
    _ = (1-(p:ℂ))* (phaseExp (p*x)*phaseExp (-p*x)) +
        (p:ℂ)*(phaseExp (p*x)*phaseExp ((1-p)*x)) := by ring
    _ = _ := by
      rw [← phaseExp_add, ← phaseExp_add]
      rw [show p*x + -p*x = 0 by ring,
          show p*x + (1-p)*x = x by ring]
      simp [phaseExp]

def bitMean (l : List (ℝ × ℝ)) : ℝ :=
  (l.map (fun a => a.1*a.2)).sum

theorem centered_list_rotate (l : List (ℝ × ℝ)) (theta : ℝ) :
    (l.map (fun a => 1-(a.1:ℂ)+(a.1:ℂ)*phaseExp (a.2*theta))).prod =
      phaseExp (bitMean l*theta) *
        (l.map (fun a => centeredBit a.1 (a.2*theta))).prod := by
  induction l with
  | nil => simp [bitMean, phaseExp]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, ← centeredBit_rotate]
    have hm : bitMean (a::l) = a.1*a.2+bitMean l := rfl
    rw [hm, add_mul, phaseExp_add]
    ring

#print axioms centeredBit_rotate
#print axioms centered_list_rotate

end
end Swarm.BBFM7.SourcePathKernel.JointFourier

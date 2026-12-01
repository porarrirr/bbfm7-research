import Swarm.Contributions.BBFM7ModerateYoungReplay

/-! Concrete moderate saddle cover. The only stored inputs are integer
endpoints and cutoff choices. All 62 scalar margins are recomputed
inside the corresponding closed kernel decision attempts. -/

namespace Swarm.BBFM7.ModerateYoungReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev Cell := ℕ × ℕ × ℕ

def cells : List Cell := [
  (0,256,19),
  (256,512,19),
  (512,768,18),
  (768,1024,17),
  (1024,1280,17),
  (1280,1536,16),
  (1536,1792,15),
  (1792,2048,15),
  (2048,2304,14),
  (2304,2560,14),
  (2560,2816,13),
  (2816,3072,13),
  (3072,3328,12),
  (3328,3584,12),
  (3584,3840,11),
  (3840,4096,11),
  (4096,4352,11),
  (4352,4608,10),
  (4608,4864,10),
  (4864,5120,9),
  (5120,5376,9),
  (5376,5504,8),
  (5504,5632,8),
  (5632,5760,8),
  (5760,5888,8),
  (5888,6016,8),
  (6016,6144,7),
  (6144,6400,7),
  (6400,6656,7),
  (6656,6784,7),
  (6784,6912,6),
  (6912,7040,6),
  (7040,7168,6),
  (7168,7296,6),
  (7296,7360,6),
  (7360,7424,6),
  (7424,7488,5),
  (7488,7552,5),
  (7552,7584,5),
  (7584,7616,5),
  (7616,7648,5),
  (7648,7680,5),
  (7680,7712,5),
  (7712,7744,5),
  (7744,7760,5),
  (7760,7776,5),
  (7776,7792,5),
  (7792,7808,5),
  (7808,7824,5),
  (7824,7840,5),
  (7840,7856,5),
  (7856,7872,5),
  (7872,7888,5),
  (7888,7904,5),
  (7904,7936,5),
  (7936,7968,5),
  (7968,8000,5),
  (8000,8032,4),
  (8032,8064,5),
  (8064,8096,4),
  (8096,8128,4),
  (8128,8160,4),
  (8160,8192,4)
]

theorem accept0 : accept 0 256 19=true := by decide +kernel
theorem accept1 : accept 256 512 19=true := by decide +kernel
theorem accept2 : accept 512 768 18=true := by decide +kernel
theorem accept3 : accept 768 1024 17=true := by decide +kernel
theorem accept4 : accept 1024 1280 17=true := by decide +kernel
theorem accept5 : accept 1280 1536 16=true := by decide +kernel
theorem accept6 : accept 1536 1792 15=true := by decide +kernel
theorem accept7 : accept 1792 2048 15=true := by decide +kernel
theorem accept8 : accept 2048 2304 14=true := by decide +kernel
theorem accept9 : accept 2304 2560 14=true := by decide +kernel
theorem accept10 : accept 2560 2816 13=true := by decide +kernel
theorem accept11 : accept 2816 3072 13=true := by decide +kernel
theorem accept12 : accept 3072 3328 12=true := by decide +kernel
theorem accept13 : accept 3328 3584 12=true := by decide +kernel
theorem accept14 : accept 3584 3840 11=true := by decide +kernel
theorem accept15 : accept 3840 4096 11=true := by decide +kernel
theorem accept16 : accept 4096 4352 11=true := by decide +kernel
theorem accept17 : accept 4352 4608 10=true := by decide +kernel
theorem accept18 : accept 4608 4864 10=true := by decide +kernel
theorem accept19 : accept 4864 5120 9=true := by decide +kernel
theorem accept20 : accept 5120 5376 9=true := by decide +kernel
theorem accept21 : accept 5376 5504 8=true := by decide +kernel
theorem accept22 : accept 5504 5632 8=true := by decide +kernel
theorem accept23 : accept 5632 5760 8=true := by decide +kernel
theorem accept24 : accept 5760 5888 8=true := by decide +kernel
theorem accept25 : accept 5888 6016 8=true := by decide +kernel
theorem accept26 : accept 6016 6144 7=true := by decide +kernel
theorem accept27 : accept 6144 6400 7=true := by decide +kernel
theorem accept28 : accept 6400 6656 7=true := by decide +kernel
theorem accept29 : accept 6656 6784 7=true := by decide +kernel
theorem accept30 : accept 6784 6912 6=true := by decide +kernel
theorem accept31 : accept 6912 7040 6=true := by decide +kernel
theorem accept32 : accept 7040 7168 6=true := by decide +kernel
theorem accept33 : accept 7168 7296 6=true := by decide +kernel
theorem accept34 : accept 7296 7360 6=true := by decide +kernel
theorem accept35 : accept 7360 7424 6=true := by decide +kernel
theorem accept36 : accept 7424 7488 5=true := by decide +kernel
theorem accept37 : accept 7488 7552 5=true := by decide +kernel
theorem accept38 : accept 7552 7584 5=true := by decide +kernel
theorem accept39 : accept 7584 7616 5=true := by decide +kernel
theorem accept40 : accept 7616 7648 5=true := by decide +kernel
theorem accept41 : accept 7648 7680 5=true := by decide +kernel
theorem accept42 : accept 7680 7712 5=true := by decide +kernel
theorem accept43 : accept 7712 7744 5=true := by decide +kernel
theorem accept44 : accept 7744 7760 5=true := by decide +kernel
theorem accept45 : accept 7760 7776 5=true := by decide +kernel
theorem accept46 : accept 7776 7792 5=true := by decide +kernel
theorem accept47 : accept 7792 7808 5=true := by decide +kernel
theorem accept48 : accept 7808 7824 5=true := by decide +kernel
theorem accept49 : accept 7824 7840 5=true := by decide +kernel
theorem accept50 : accept 7840 7856 5=true := by decide +kernel
theorem accept51 : accept 7856 7872 5=true := by decide +kernel
theorem accept52 : accept 7872 7888 5=true := by decide +kernel
theorem accept53 : accept 7888 7904 5=true := by decide +kernel
theorem accept54 : accept 7904 7936 5=true := by decide +kernel
theorem accept55 : accept 7936 7968 5=true := by decide +kernel
theorem accept56 : accept 7968 8000 5=true := by decide +kernel
theorem accept57 : accept 8000 8032 4=true := by decide +kernel
theorem accept58 : accept 8032 8064 5=true := by decide +kernel
theorem accept59 : accept 8064 8096 4=true := by decide +kernel
theorem accept60 : accept 8096 8128 4=true := by decide +kernel
theorem accept61 : accept 8128 8160 4=true := by decide +kernel
theorem accept62 : accept 8160 8192 4=true := by decide +kernel

theorem all_cells_accepted :
    cells.all (fun c => accept c.1 c.2.1 c.2.2)=true := by
  simp [cells, accept0, accept1, accept2, accept3, accept4, accept5, accept6, accept7, accept8, accept9, accept10, accept11, accept12, accept13, accept14, accept15, accept16, accept17, accept18, accept19, accept20, accept21, accept22, accept23, accept24, accept25, accept26, accept27, accept28, accept29, accept30, accept31, accept32, accept33, accept34, accept35, accept36, accept37, accept38, accept39, accept40, accept41, accept42, accept43, accept44, accept45, accept46, accept47, accept48, accept49, accept50, accept51, accept52, accept53, accept54, accept55, accept56, accept57, accept58, accept59, accept60, accept61, accept62]

def chainFrom : ℕ → List Cell → Bool
  | s, [] => decide (s=8192)
  | s, c::cs => decide (s=c.1 ∧ c.1<c.2.1) && chainFrom c.2.1 cs

theorem chain_accepted : chainFrom 0 cells=true := by decide +kernel

theorem chain_cover (cs : List Cell) (s : ℕ) (x : ℝ)
    (h : chainFrom s cs=true) (hs : s<8192)
    (hl : (s:ℝ)≤x) (hu : x≤8192) :
    ∃ c ∈ cs, (c.1:ℝ)≤x ∧ x≤(c.2.1:ℝ) := by
  induction cs generalizing s with
  | nil =>
    have he : s=8192 := of_decide_eq_true h
    omega
  | cons c cs ih =>
    have hparts : decide (s=c.1 ∧ c.1<c.2.1)=true ∧
        chainFrom c.2.1 cs=true := Bool.and_eq_true_iff.mp h
    obtain ⟨heq,_⟩ := of_decide_eq_true hparts.1
    by_cases hx : x≤(c.2.1:ℝ)
    · exact ⟨c,by simp,by simpa only [heq] using hl,hx⟩
    · have hlt : (c.2.1:ℝ)<8192 := by linarith
      have hn : c.2.1<8192 := by exact_mod_cast hlt
      obtain ⟨a,ha,hlo,hhi⟩ := ih c.2.1 hparts.2 hn (by linarith) 
      exact ⟨a,by simp [ha],hlo,hhi⟩

/-- Closed continuous cover of the entire moderate tilt interval. It
does not replace a real z by a sampled rational z. -/
theorem actual_cell_cover (z : ℝ) (hz : 1/3≤z) (hz' : z≤8/9) :
    ∃ c ∈ cells,
      (1/3+5*(c.1:ℝ)/(9*8192))≤z ∧
      z≤(1/3+5*(c.2.1:ℝ)/(9*8192)) ∧
      accept c.1 c.2.1 c.2.2=true := by
  let x : ℝ := (9*z-3)*8192/5
  have hxl : (0:ℝ)≤x := by dsimp [x]; linarith
  have hxu : x≤8192 := by dsimp [x]; linarith
  obtain ⟨c,hc,hcl,hcu⟩ := chain_cover cells 0 x chain_accepted
    (by decide) (by simpa using hxl) hxu
  have ha := List.all_eq_true.mp all_cells_accepted c hc
  dsimp [x] at hcl hcu
  exact ⟨c,hc,by linarith,by linarith,ha⟩

#print axioms all_cells_accepted
#print axioms actual_cell_cover

end Swarm.BBFM7.ModerateYoungReplay

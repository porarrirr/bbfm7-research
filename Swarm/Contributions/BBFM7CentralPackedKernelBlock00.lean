import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 00, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2445 : ℕ × List Task := (2445, [(256,30)])

theorem tilt2445_accepted : groupCheck tilt2445 = true := by
  decide +kernel

def tilt2450 : ℕ × List Task := (2450, [(257,30)])

theorem tilt2450_accepted : groupCheck tilt2450 = true := by
  decide +kernel

def tilt2455 : ℕ × List Task := (2455, [(258,30)])

theorem tilt2455_accepted : groupCheck tilt2455 = true := by
  decide +kernel

def tilt2460 : ℕ × List Task := (2460, [(259,30)])

theorem tilt2460_accepted : groupCheck tilt2460 = true := by
  decide +kernel

def tilt2465 : ℕ × List Task := (2465, [(260,30)])

theorem tilt2465_accepted : groupCheck tilt2465 = true := by
  decide +kernel

def tilt2470 : ℕ × List Task := (2470, [(261,30)])

theorem tilt2470_accepted : groupCheck tilt2470 = true := by
  decide +kernel

def tilt2474 : ℕ × List Task := (2474, [(262,30)])

theorem tilt2474_accepted : groupCheck tilt2474 = true := by
  decide +kernel

def tilt2479 : ℕ × List Task := (2479, [(263,30)])

theorem tilt2479_accepted : groupCheck tilt2479 = true := by
  decide +kernel

def tilt2482 : ℕ × List Task := (2482, [(256,29)])

theorem tilt2482_accepted : groupCheck tilt2482 = true := by
  decide +kernel

def tilt2484 : ℕ × List Task := (2484, [(264,30)])

theorem tilt2484_accepted : groupCheck tilt2484 = true := by
  decide +kernel

def tilt2485 : ℕ × List Task := (2485, [(259,29)])

theorem tilt2485_accepted : groupCheck tilt2485 = true := by
  decide +kernel

def tilt2486 : ℕ × List Task := (2486, [(262,29)])

theorem tilt2486_accepted : groupCheck tilt2486 = true := by
  decide +kernel

def tilt2487 : ℕ × List Task := (2487, [(260,29)])

theorem tilt2487_accepted : groupCheck tilt2487 = true := by
  decide +kernel

def tilt2489 : ℕ × List Task := (2489, [(265,30)])

theorem tilt2489_accepted : groupCheck tilt2489 = true := by
  decide +kernel

def tilt2491 : ℕ × List Task := (2491, [(263,29), (264,29)])

theorem tilt2491_accepted : groupCheck tilt2491 = true := by
  decide +kernel

def tilt2493 : ℕ × List Task := (2493, [(266,29)])

theorem tilt2493_accepted : groupCheck tilt2493 = true := by
  decide +kernel

def tilt2498 : ℕ × List Task := (2498, [(267,29)])

theorem tilt2498_accepted : groupCheck tilt2498 = true := by
  decide +kernel

def tilt2502 : ℕ × List Task := (2502, [(268,29)])

theorem tilt2502_accepted : groupCheck tilt2502 = true := by
  decide +kernel

def tilt2507 : ℕ × List Task := (2507, [(269,29)])

theorem tilt2507_accepted : groupCheck tilt2507 = true := by
  decide +kernel

def tilt2512 : ℕ × List Task := (2512, [(270,29)])

theorem tilt2512_accepted : groupCheck tilt2512 = true := by
  decide +kernel

def tilt2516 : ℕ × List Task := (2516, [(271,29)])

theorem tilt2516_accepted : groupCheck tilt2516 = true := by
  decide +kernel

def tilt2521 : ℕ × List Task := (2521, [(272,29)])

theorem tilt2521_accepted : groupCheck tilt2521 = true := by
  decide +kernel

def tilt2523 : ℕ × List Task := (2523, [(257,29)])

theorem tilt2523_accepted : groupCheck tilt2523 = true := by
  decide +kernel

def tilt2524 : ℕ × List Task := (2524, [(261,29)])

theorem tilt2524_accepted : groupCheck tilt2524 = true := by
  decide +kernel

def tilt2525 : ℕ × List Task := (2525, [(258,29), (273,29)])

theorem tilt2525_accepted : groupCheck tilt2525 = true := by
  decide +kernel

def tilt2529 : ℕ × List Task := (2529, [(265,29)])

theorem tilt2529_accepted : groupCheck tilt2529 = true := by
  decide +kernel

def tilt2530 : ℕ × List Task := (2530, [(274,29)])

theorem tilt2530_accepted : groupCheck tilt2530 = true := by
  decide +kernel

def tilt2534 : ℕ × List Task := (2534, [(275,29)])

theorem tilt2534_accepted : groupCheck tilt2534 = true := by
  decide +kernel

def tilt2538 : ℕ × List Task := (2538, [(276,29)])

theorem tilt2538_accepted : groupCheck tilt2538 = true := by
  decide +kernel

def tilt2543 : ℕ × List Task := (2543, [(277,28)])

theorem tilt2543_accepted : groupCheck tilt2543 = true := by
  decide +kernel

def tilt2547 : ℕ × List Task := (2547, [(278,28)])

theorem tilt2547_accepted : groupCheck tilt2547 = true := by
  decide +kernel

def tilt2552 : ℕ × List Task := (2552, [(279,28)])

theorem tilt2552_accepted : groupCheck tilt2552 = true := by
  decide +kernel

def tilt2556 : ℕ × List Task := (2556, [(280,28)])

theorem tilt2556_accepted : groupCheck tilt2556 = true := by
  decide +kernel

def tilt2559 : ℕ × List Task := (2559, [(256,28)])

theorem tilt2559_accepted : groupCheck tilt2559 = true := by
  decide +kernel

def tilt2560 : ℕ × List Task := (2560, [(281,28)])

theorem tilt2560_accepted : groupCheck tilt2560 = true := by
  decide +kernel

def tilt2561 : ℕ × List Task := (2561, [(257,28)])

theorem tilt2561_accepted : groupCheck tilt2561 = true := by
  decide +kernel

def tilt2562 : ℕ × List Task := (2562, [(259,28), (261,28)])

theorem tilt2562_accepted : groupCheck tilt2562 = true := by
  decide +kernel

def tilt2563 : ℕ × List Task := (2563, [(258,28), (262,28)])

theorem tilt2563_accepted : groupCheck tilt2563 = true := by
  decide +kernel

def tilt2564 : ℕ × List Task := (2564, [(260,28), (282,28)])

theorem tilt2564_accepted : groupCheck tilt2564 = true := by
  decide +kernel

def tilt2567 : ℕ × List Task := (2567, [(263,28), (264,28), (265,28)])

theorem tilt2567_accepted : groupCheck tilt2567 = true := by
  decide +kernel

def block00 : List (ℕ × List Task) := [tilt2445, tilt2450, tilt2455, tilt2460, tilt2465, tilt2470, tilt2474, tilt2479, tilt2482, tilt2484, tilt2485, tilt2486, tilt2487, tilt2489, tilt2491, tilt2493, tilt2498, tilt2502, tilt2507, tilt2512, tilt2516, tilt2521, tilt2523, tilt2524, tilt2525, tilt2529, tilt2530, tilt2534, tilt2538, tilt2543, tilt2547, tilt2552, tilt2556, tilt2559, tilt2560, tilt2561, tilt2562, tilt2563, tilt2564, tilt2567]

theorem block00_accepted : block00.all groupCheck = true := by
  simp only [block00, List.all_cons, List.all_nil, tilt2445_accepted, tilt2450_accepted, tilt2455_accepted, tilt2460_accepted, tilt2465_accepted, tilt2470_accepted, tilt2474_accepted, tilt2479_accepted, tilt2482_accepted, tilt2484_accepted, tilt2485_accepted, tilt2486_accepted, tilt2487_accepted, tilt2489_accepted, tilt2491_accepted, tilt2493_accepted, tilt2498_accepted, tilt2502_accepted, tilt2507_accepted, tilt2512_accepted, tilt2516_accepted, tilt2521_accepted, tilt2523_accepted, tilt2524_accepted, tilt2525_accepted, tilt2529_accepted, tilt2530_accepted, tilt2534_accepted, tilt2538_accepted, tilt2543_accepted, tilt2547_accepted, tilt2552_accepted, tilt2556_accepted, tilt2559_accepted, tilt2560_accepted, tilt2561_accepted, tilt2562_accepted, tilt2563_accepted, tilt2564_accepted, tilt2567_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay

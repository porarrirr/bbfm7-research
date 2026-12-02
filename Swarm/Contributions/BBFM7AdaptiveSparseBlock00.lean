import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2445 : Group := (2445, [(256,30)])

theorem g2445_ok : groupCheck g2445.1 g2445.2 = true := by decide +kernel

def g2450 : Group := (2450, [(257,30)])

theorem g2450_ok : groupCheck g2450.1 g2450.2 = true := by decide +kernel

def g2455 : Group := (2455, [(258,30)])

theorem g2455_ok : groupCheck g2455.1 g2455.2 = true := by decide +kernel

def g2460 : Group := (2460, [(259,30)])

theorem g2460_ok : groupCheck g2460.1 g2460.2 = true := by decide +kernel

def g2465 : Group := (2465, [(260,30)])

theorem g2465_ok : groupCheck g2465.1 g2465.2 = true := by decide +kernel

def g2470 : Group := (2470, [(261,30)])

theorem g2470_ok : groupCheck g2470.1 g2470.2 = true := by decide +kernel

def g2474 : Group := (2474, [(262,30)])

theorem g2474_ok : groupCheck g2474.1 g2474.2 = true := by decide +kernel

def g2479 : Group := (2479, [(263,30)])

theorem g2479_ok : groupCheck g2479.1 g2479.2 = true := by decide +kernel

def g2482 : Group := (2482, [(256,29)])

theorem g2482_ok : groupCheck g2482.1 g2482.2 = true := by decide +kernel

def g2484 : Group := (2484, [(264,30)])

theorem g2484_ok : groupCheck g2484.1 g2484.2 = true := by decide +kernel

def g2485 : Group := (2485, [(259,29)])

theorem g2485_ok : groupCheck g2485.1 g2485.2 = true := by decide +kernel

def g2486 : Group := (2486, [(262,29)])

theorem g2486_ok : groupCheck g2486.1 g2486.2 = true := by decide +kernel

def g2487 : Group := (2487, [(260,29)])

theorem g2487_ok : groupCheck g2487.1 g2487.2 = true := by decide +kernel

def g2489 : Group := (2489, [(265,30)])

theorem g2489_ok : groupCheck g2489.1 g2489.2 = true := by decide +kernel

def g2491 : Group := (2491, [(263,29), (264,29)])

theorem g2491_ok : groupCheck g2491.1 g2491.2 = true := by decide +kernel

def g2493 : Group := (2493, [(266,29)])

theorem g2493_ok : groupCheck g2493.1 g2493.2 = true := by decide +kernel

def g2498 : Group := (2498, [(267,29)])

theorem g2498_ok : groupCheck g2498.1 g2498.2 = true := by decide +kernel

def g2502 : Group := (2502, [(268,29)])

theorem g2502_ok : groupCheck g2502.1 g2502.2 = true := by decide +kernel

def g2507 : Group := (2507, [(269,29)])

theorem g2507_ok : groupCheck g2507.1 g2507.2 = true := by decide +kernel

def g2512 : Group := (2512, [(270,29)])

theorem g2512_ok : groupCheck g2512.1 g2512.2 = true := by decide +kernel

def g2516 : Group := (2516, [(271,29)])

theorem g2516_ok : groupCheck g2516.1 g2516.2 = true := by decide +kernel

def g2521 : Group := (2521, [(272,29)])

theorem g2521_ok : groupCheck g2521.1 g2521.2 = true := by decide +kernel

def g2523 : Group := (2523, [(257,29)])

theorem g2523_ok : groupCheck g2523.1 g2523.2 = true := by decide +kernel

def g2524 : Group := (2524, [(261,29)])

theorem g2524_ok : groupCheck g2524.1 g2524.2 = true := by decide +kernel

def g2525 : Group := (2525, [(258,29), (273,29)])

theorem g2525_ok : groupCheck g2525.1 g2525.2 = true := by decide +kernel

def g2529 : Group := (2529, [(265,29)])

theorem g2529_ok : groupCheck g2529.1 g2529.2 = true := by decide +kernel

def g2530 : Group := (2530, [(274,29)])

theorem g2530_ok : groupCheck g2530.1 g2530.2 = true := by decide +kernel

def g2534 : Group := (2534, [(275,29)])

theorem g2534_ok : groupCheck g2534.1 g2534.2 = true := by decide +kernel

def g2538 : Group := (2538, [(276,29)])

theorem g2538_ok : groupCheck g2538.1 g2538.2 = true := by decide +kernel

def g2543 : Group := (2543, [(277,28)])

theorem g2543_ok : groupCheck g2543.1 g2543.2 = true := by decide +kernel

def g2547 : Group := (2547, [(278,28)])

theorem g2547_ok : groupCheck g2547.1 g2547.2 = true := by decide +kernel

def g2552 : Group := (2552, [(279,28)])

theorem g2552_ok : groupCheck g2552.1 g2552.2 = true := by decide +kernel

def groups00 : List Group := [g2445, g2450, g2455, g2460, g2465, g2470, g2474, g2479, g2482, g2484, g2485, g2486, g2487, g2489, g2491, g2493, g2498, g2502, g2507, g2512, g2516, g2521, g2523, g2524, g2525, g2529, g2530, g2534, g2538, g2543, g2547, g2552]

theorem groups00_ok : groups00.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups00, List.all_cons, List.all_nil, Bool.true_and,
    g2445_ok, g2450_ok, g2455_ok, g2460_ok, g2465_ok, g2470_ok, g2474_ok, g2479_ok, g2482_ok, g2484_ok, g2485_ok, g2486_ok, g2487_ok, g2489_ok, g2491_ok, g2493_ok, g2498_ok, g2502_ok, g2507_ok, g2512_ok, g2516_ok, g2521_ok, g2523_ok, g2524_ok, g2525_ok, g2529_ok, g2530_ok, g2534_ok, g2538_ok, g2543_ok, g2547_ok, g2552_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule

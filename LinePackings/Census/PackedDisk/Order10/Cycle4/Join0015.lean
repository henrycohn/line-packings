module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0060
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0061
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0062
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0063
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0014

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a2400 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0060.g2400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2401 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0060.g2401 ⟨trivial, trivial, a2400, trivial⟩

theorem a2402 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0060.g2402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2403 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0060.g2403 ⟨trivial, a2402, trivial⟩

theorem a2404 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0060.g2404 ⟨trivial, a2403, trivial, trivial, trivial, trivial, trivial⟩

theorem a2405 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0060.g2405 ⟨a2404, a2401, trivial⟩

theorem a2406 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0060.g2406 ⟨trivial, trivial, trivial⟩

theorem a2407 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0060.g2407 ⟨trivial, a2406, trivial⟩

theorem a2408 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0060.g2408 ⟨trivial, trivial, trivial, trivial⟩

theorem a2409 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0060.g2409 ⟨trivial, a2408, trivial⟩

theorem a2410 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0060.g2410 ⟨trivial, a2409, trivial, trivial, trivial, trivial, trivial⟩

theorem a2411 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0060.g2411 ⟨a2410, a2407, a2405, trivial⟩

theorem a2412 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0060.g2412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2413 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0060.g2413 ⟨trivial, trivial, trivial, trivial⟩

theorem a2414 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0060.g2414 ⟨trivial, a2413, trivial⟩

theorem a2415 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0060.g2415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2416 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0060.g2416 ⟨a2415, a2414, trivial, trivial⟩

theorem a2417 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0060.g2417 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2418 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0060.g2418 ⟨a2417, a2416, trivial⟩

theorem a2419 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0060.g2419 ⟨trivial, a2418, trivial⟩

theorem a2420 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0060.g2420 ⟨trivial, trivial, trivial, trivial⟩

theorem a2421 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0060.g2421 ⟨trivial, trivial, trivial⟩

theorem a2422 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0060.g2422 ⟨trivial, a2421, trivial, a2420, trivial⟩

theorem a2423 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0060.g2423 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2424 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0060.g2424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2425 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0060.g2425 ⟨trivial, trivial, a2424, trivial⟩

theorem a2426 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0060.g2426 ⟨trivial, a2425, trivial⟩

theorem a2427 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0060.g2427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2428 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0060.g2428 ⟨a2427, a2426, trivial, a2423, trivial, trivial, trivial, a2422, trivial⟩

theorem a2429 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0060.g2429 ⟨a2428, a2419, a2412, trivial, trivial, a2411, trivial⟩

theorem a2430 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0060.g2430 ⟨a2429, a2399, trivial⟩

theorem a2431 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0060.g2431 ⟨trivial, trivial, trivial, trivial⟩

theorem a2432 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0060.g2432 ⟨a2431, trivial, trivial⟩

theorem a2433 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0060.g2433 ⟨trivial, trivial, trivial, trivial⟩

theorem a2434 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0060.g2434 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2435 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0060.g2435 ⟨a2434, trivial, trivial, trivial, trivial⟩

theorem a2436 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0060.g2436 ⟨a2435, a2433, trivial⟩

theorem a2437 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0060.g2437 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2438 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0060.g2438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2439 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0060.g2439 ⟨a2438, a2437, trivial⟩

theorem a2440 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2440 ⟨trivial, trivial, trivial, trivial⟩

theorem a2441 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2441 ⟨trivial, a2440, trivial⟩

theorem a2442 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2442 ⟨trivial, trivial, trivial, trivial⟩

theorem a2443 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0061.g2443 ⟨trivial, trivial, trivial, trivial, trivial, a2442, trivial⟩

theorem a2444 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0061.g2444 ⟨a2443, a2441, trivial, trivial, a2439, trivial⟩

theorem a2445 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0061.g2445 ⟨a2444, a2436, trivial⟩

theorem a2446 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0061.g2446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2447 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0061.g2447 ⟨a2446, trivial, trivial⟩

theorem a2448 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0061.g2448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2449 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0061.g2449 ⟨a2448, trivial, trivial, trivial⟩

theorem a2450 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2450 ⟨trivial, trivial, trivial, trivial⟩

theorem a2451 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2451 ⟨trivial, a2450, trivial⟩

theorem a2452 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0061.g2452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2453 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0061.g2453 ⟨a2452, a2451, trivial, trivial, a2449, trivial⟩

theorem a2454 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0061.g2454 ⟨a2453, a2447, trivial⟩

theorem a2455 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2455 ⟨trivial, a2454, trivial⟩

theorem a2456 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2456 ⟨trivial, trivial, trivial, trivial⟩

theorem a2457 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0061.g2457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2458 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0061.g2458 ⟨a2457, a2456, trivial⟩

theorem a2459 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0061.g2459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2460 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0061.g2460 ⟨a2459, trivial, trivial⟩

theorem a2461 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2461 ⟨trivial, a2460, trivial⟩

theorem a2462 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2462 ⟨trivial, trivial, trivial, trivial⟩

theorem a2463 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2463 ⟨trivial, trivial, trivial, trivial⟩

theorem a2464 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2464 ⟨trivial, a2463, trivial⟩

theorem a2465 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0061.g2465 ⟨trivial, a2464, trivial, trivial, trivial, trivial, a2462, trivial⟩

theorem a2466 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0061.g2466 ⟨a2465, a2461, a2458, trivial⟩

theorem a2467 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2467 ⟨trivial, trivial, trivial, trivial⟩

theorem a2468 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2468 ⟨trivial, trivial, trivial, trivial⟩

theorem a2469 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2469 ⟨trivial, a2468, trivial⟩

theorem a2470 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0061.g2470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2471 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0061.g2471 ⟨a2470, a2469, a2467, trivial⟩

theorem a2472 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2472 ⟨trivial, a2471, trivial⟩

theorem a2473 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2473 ⟨trivial, trivial, trivial, trivial⟩

theorem a2474 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0061.g2474 ⟨trivial, trivial, trivial, trivial⟩

theorem a2475 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2475 ⟨trivial, a2474, trivial⟩

theorem a2476 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0061.g2476 ⟨trivial, a2475, trivial, a2473, trivial⟩

theorem a2477 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0061.g2477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2478 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0061.g2478 ⟨trivial, a2477, trivial⟩

theorem a2479 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0061.g2479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2480 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0062.g2480 ⟨a2479, a2478, trivial, trivial, trivial, trivial, a2476, trivial⟩

theorem a2481 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0062.g2481 ⟨a2480, a2472, trivial, trivial, trivial, a2466, trivial⟩

theorem a2482 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0062.g2482 ⟨a2481, a2455, a2445, trivial⟩

theorem a2483 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0062.g2483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2484 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0062.g2484 ⟨a2483, trivial, trivial, trivial⟩

theorem a2485 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0062.g2485 ⟨trivial, a2484, trivial⟩

theorem a2486 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0062.g2486 ⟨a2485, a2482, trivial⟩

theorem a2487 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0062.g2487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2488 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0062.g2488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2489 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0062.g2489 ⟨a2488, a2487, trivial⟩

theorem a2490 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0062.g2490 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2491 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0062.g2491 ⟨a2490, a2489, trivial⟩

theorem a2492 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0062.g2492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2493 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0062.g2493 ⟨a2492, trivial, trivial⟩

theorem a2494 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0062.g2494 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2495 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0062.g2495 ⟨a2494, a2493, trivial⟩

theorem a2496 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0062.g2496 ⟨trivial, a2495, trivial⟩

theorem a2497 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0062.g2497 ⟨trivial, trivial, trivial, trivial⟩

theorem a2498 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0062.g2498 ⟨trivial, trivial, trivial, trivial⟩

theorem a2499 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0062.g2499 ⟨trivial, a2498, trivial⟩

theorem a2500 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0062.g2500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2501 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0062.g2501 ⟨a2500, a2499, trivial, trivial, trivial, trivial, a2497, trivial⟩

theorem a2502 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0062.g2502 ⟨a2501, a2496, a2491, trivial⟩

theorem a2503 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0062.g2503 ⟨trivial, trivial, trivial⟩

theorem a2504 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0062.g2504 ⟨trivial, trivial, trivial, trivial⟩

theorem a2505 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0062.g2505 ⟨trivial, trivial, trivial, trivial⟩

theorem a2506 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0062.g2506 ⟨trivial, a2505, trivial⟩

theorem a2507 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0062.g2507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2508 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0062.g2508 ⟨a2507, a2506, a2504, trivial⟩

theorem a2509 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0062.g2509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2510 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0062.g2510 ⟨a2509, trivial, trivial, trivial⟩

theorem a2511 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0062.g2511 ⟨trivial, trivial, trivial, trivial⟩

theorem a2512 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0062.g2512 ⟨trivial, a2511, trivial⟩

theorem a2513 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0062.g2513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2514 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0062.g2514 ⟨a2513, a2512, a2510, trivial⟩

theorem a2515 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0062.g2515 ⟨trivial, a2514, trivial⟩

theorem a2516 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0062.g2516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2517 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0062.g2517 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2518 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0062.g2518 ⟨trivial, a2517, trivial⟩

theorem a2519 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0062.g2519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2520 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0063.g2520 ⟨a2519, a2518, trivial, trivial, trivial, trivial, a2516, trivial⟩

theorem a2521 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0063.g2521 ⟨a2520, a2515, trivial, a2508, trivial⟩

theorem a2522 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0063.g2522 ⟨trivial, a2521, trivial⟩

theorem a2523 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0063.g2523 ⟨trivial, trivial, trivial, trivial⟩

theorem a2524 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0063.g2524 ⟨trivial, trivial, trivial, trivial⟩

theorem a2525 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0063.g2525 ⟨trivial, a2524, trivial⟩

theorem a2526 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0063.g2526 ⟨trivial, a2525, trivial, a2523, trivial⟩

theorem a2527 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0063.g2527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2528 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0063.g2528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2529 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0063.g2529 ⟨trivial, a2528, trivial⟩

theorem a2530 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0063.g2530 ⟨trivial, a2529, trivial, trivial, a2527, trivial⟩

theorem a2531 : GoodAt (mkPar 10 4) tab10 [3, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0063.g2531 ⟨trivial, a2530, trivial⟩

theorem a2532 : GoodAt (mkPar 10 4) tab10 [4, 4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0063.g2532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2533 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0063.g2533 ⟨a2532, a2531, trivial, trivial, a2526, trivial⟩

theorem a2534 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0063.g2534 ⟨a2533, a2522, a2503, trivial, a2502, trivial⟩

theorem a2535 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0063.g2535 ⟨a2534, a2486, a2432, trivial, a2430, trivial⟩

theorem a2536 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0063.g2536 ⟨a2535, a2384, trivial, trivial⟩

theorem a2537 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0063.g2537 ⟨trivial, trivial, trivial⟩

theorem a2538 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0063.g2538 ⟨trivial, trivial, trivial, trivial⟩

theorem a2539 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0063.g2539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2540 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0063.g2540 ⟨a2539, trivial, trivial, trivial, a2538, trivial⟩

theorem a2541 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0063.g2541 ⟨a2540, a2537, trivial⟩

theorem a2542 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0063.g2542 ⟨trivial, a2541, trivial⟩

theorem a2543 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0063.g2543 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2544 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0063.g2544 ⟨a2543, a2542, trivial, trivial⟩

theorem a2545 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0063.g2545 ⟨trivial, trivial, trivial, trivial⟩

theorem a2546 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0063.g2546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2547 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0063.g2547 ⟨a2546, a2545, trivial⟩

theorem a2548 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0063.g2548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2549 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0063.g2549 ⟨a2548, trivial, trivial, trivial⟩

theorem a2550 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0063.g2550 ⟨a2549, a2547, trivial⟩

theorem a2551 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0063.g2551 ⟨trivial, trivial, trivial⟩

theorem a2552 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0063.g2552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2553 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0063.g2553 ⟨a2552, trivial, trivial, a2551, trivial⟩

theorem a2554 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0063.g2554 ⟨a2553, a2550, trivial⟩

theorem a2555 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0063.g2555 ⟨trivial, trivial, trivial⟩

theorem a2556 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0063.g2556 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2557 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0063.g2557 ⟨a2556, a2555, trivial⟩

theorem a2558 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0063.g2558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2559 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0063.g2559 ⟨a2558, trivial, a2557, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4

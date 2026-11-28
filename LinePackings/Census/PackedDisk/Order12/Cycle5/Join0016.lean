module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0064
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0065
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0066
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0067
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0015

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a2560 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0064.g2560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2561 ⟨trivial, a2560, trivial⟩

theorem a2562 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2562 ⟨trivial, trivial, trivial, trivial⟩

theorem a2563 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2563 ⟨trivial, a2562, trivial⟩

theorem a2564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0064.g2564 ⟨trivial, a2563, trivial, trivial, a2561, trivial⟩

theorem a2565 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0064.g2565 ⟨a2564, a2559, trivial⟩

theorem a2566 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2566 ⟨trivial, trivial, trivial, trivial⟩

theorem a2567 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2567 ⟨trivial, trivial, trivial, trivial⟩

theorem a2568 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2568 ⟨trivial, a2567, trivial⟩

theorem a2569 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0064.g2569 ⟨trivial, a2568, trivial, trivial, a2566, trivial⟩

theorem a2570 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0064.g2570 ⟨a2569, a2565, trivial⟩

theorem a2571 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2571 ⟨trivial, a2570, trivial⟩

theorem a2572 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2572 ⟨trivial, trivial, trivial, trivial⟩

theorem a2573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2573 ⟨trivial, a2572, trivial⟩

theorem a2574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0064.g2574 ⟨trivial, trivial, trivial⟩

theorem a2575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2575 ⟨trivial, a2574, trivial⟩

theorem a2576 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0064.g2576 ⟨trivial, a2575, a2573, trivial⟩

theorem a2577 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0064.g2577 ⟨trivial, trivial, trivial, a2576, trivial⟩

theorem a2578 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0064.g2578 ⟨trivial, trivial, trivial⟩

theorem a2579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0064.g2579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2580 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2580 ⟨trivial, a2579, trivial⟩

theorem a2581 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0064.g2581 ⟨trivial, trivial, trivial⟩

theorem a2582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2582 ⟨trivial, a2581, trivial⟩

theorem a2583 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0064.g2583 ⟨trivial, a2582, a2580, trivial⟩

theorem a2584 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0064.g2584 ⟨trivial, trivial, a2583, trivial⟩

theorem a2585 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2585 ⟨trivial, a2584, trivial⟩

theorem a2586 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2586 ⟨trivial, trivial, trivial, trivial⟩

theorem a2587 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2587 ⟨a2586, trivial⟩

theorem a2588 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 255 Block0064.g2588 ⟨a2587, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2589 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 110 Block0064.g2589 ⟨a2588, a2585, trivial, trivial, a2578, trivial, trivial, trivial, a2577, trivial⟩

theorem a2590 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0064.g2590 ⟨a2589, a2571, a2553, trivial, trivial, a2549, trivial⟩

theorem a2591 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0064.g2591 ⟨a2590, trivial, trivial⟩

theorem a2592 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2592 ⟨trivial, a2591, trivial⟩

theorem a2593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0064.g2593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0064.g2594 ⟨a2593, trivial, trivial⟩

theorem a2595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2595 ⟨trivial, a2594, trivial⟩

theorem a2596 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2596 ⟨trivial, a2595, trivial⟩

theorem a2597 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2597 ⟨trivial, a2596, trivial⟩

theorem a2598 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2598 ⟨trivial, a2597, trivial⟩

theorem a2599 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2599 ⟨trivial, trivial, trivial, trivial⟩

theorem a2600 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2600 ⟨trivial, a2599, trivial⟩

theorem a2601 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2601 ⟨trivial, a2600, trivial⟩

theorem a2602 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0065.g2602 ⟨trivial, trivial, a2601, trivial⟩

theorem a2603 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2603 ⟨trivial, a2602, trivial⟩

theorem a2604 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0065.g2604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2605 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 31 Block0065.g2605 ⟨a2604, a2603, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2606 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0065.g2606 ⟨a2605, a2598, trivial, trivial⟩

theorem a2607 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0065.g2607 ⟨trivial, trivial, trivial, trivial⟩

theorem a2608 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0065.g2608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2609 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0065.g2609 ⟨a2608, trivial, a2607, trivial⟩

theorem a2610 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2610 ⟨trivial, a2609, trivial⟩

theorem a2611 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0065.g2611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2612 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0065.g2612 ⟨a2611, a2610, trivial, trivial, trivial⟩

theorem a2613 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0065.g2613 ⟨a2612, trivial⟩

theorem a2614 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0065.g2614 ⟨trivial, a2613, trivial, trivial⟩

theorem a2615 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2615 ⟨trivial, a2614, trivial⟩

theorem a2616 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0065.g2616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2617 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0065.g2617 ⟨a2616, trivial, trivial⟩

theorem a2618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2618 ⟨trivial, a2617, trivial⟩

theorem a2619 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2619 ⟨trivial, a2618, trivial⟩

theorem a2620 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0065.g2620 ⟨trivial, trivial, trivial, trivial⟩

theorem a2621 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2621 ⟨trivial, a2620, trivial⟩

theorem a2622 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0065.g2622 ⟨trivial, a2621, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2623 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0065.g2623 ⟨a2622, a2619, trivial, trivial⟩

theorem a2624 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2624 ⟨trivial, a2623, trivial⟩

theorem a2625 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0065.g2625 ⟨trivial, a2624, trivial, trivial⟩

theorem a2626 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0065.g2626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2627 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0065.g2627 ⟨a2626, trivial, trivial, trivial⟩

theorem a2628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2628 ⟨trivial, a2627, trivial⟩

theorem a2629 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0065.g2629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2630 ⟨trivial, a2629, trivial⟩

theorem a2631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0065.g2631 ⟨trivial, trivial, trivial, trivial, a2630, trivial⟩

theorem a2632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0065.g2632 ⟨a2631, a2628, trivial⟩

theorem a2633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0065.g2633 ⟨trivial, trivial, trivial, trivial⟩

theorem a2634 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0065.g2634 ⟨trivial, trivial, trivial, trivial, a2633, trivial⟩

theorem a2635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0065.g2635 ⟨a2634, a2632, trivial⟩

theorem a2636 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2636 ⟨trivial, a2635, trivial⟩

theorem a2637 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0065.g2637 ⟨trivial, trivial, trivial⟩

theorem a2638 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0065.g2638 ⟨trivial, trivial, a2637, trivial⟩

theorem a2639 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0065.g2639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2640 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2640 ⟨trivial, a2639, trivial⟩

theorem a2641 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0066.g2641 ⟨trivial, trivial, a2640, trivial⟩

theorem a2642 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0066.g2642 ⟨trivial, trivial, a2641, trivial⟩

theorem a2643 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2643 ⟨trivial, a2642, trivial⟩

theorem a2644 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0066.g2644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2645 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0066.g2645 ⟨a2644, a2643, trivial, trivial, trivial, trivial, a2638, trivial⟩

theorem a2646 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0066.g2646 ⟨a2645, a2636, trivial, trivial⟩

theorem a2647 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2647 ⟨trivial, a2646, trivial⟩

theorem a2648 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0066.g2648 ⟨trivial, trivial, trivial⟩

theorem a2649 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2649 ⟨trivial, a2648, trivial⟩

theorem a2650 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0066.g2650 ⟨trivial, trivial, a2649, trivial⟩

theorem a2651 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2651 ⟨trivial, a2650, trivial⟩

theorem a2652 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0066.g2652 ⟨trivial, a2651, trivial, trivial, trivial⟩

theorem a2653 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0066.g2653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2654 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0066.g2654 ⟨a2653, trivial⟩

theorem a2655 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0066.g2655 ⟨trivial, a2654, trivial, trivial⟩

theorem a2656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0066.g2656 ⟨trivial, trivial, trivial⟩

theorem a2657 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2657 ⟨trivial, a2656, trivial⟩

theorem a2658 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0066.g2658 ⟨trivial, trivial, a2657, trivial⟩

theorem a2659 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2659 ⟨trivial, a2658, trivial⟩

theorem a2660 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0066.g2660 ⟨trivial, a2659, trivial, trivial, trivial⟩

theorem a2661 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2661 ⟨trivial, a2660, trivial⟩

theorem a2662 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 174 Block0066.g2662 ⟨trivial, a2661, trivial, a2655, trivial, trivial, trivial, a2652, trivial⟩

theorem a2663 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0066.g2663 ⟨a2662, a2647, trivial, a2625, a2615, trivial, trivial, a2606, trivial⟩

theorem a2664 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0066.g2664 ⟨a2663, a2592, a2538, trivial, trivial, a2525, trivial⟩

theorem a2665 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0066.g2665 ⟨a2664, trivial, trivial⟩

theorem a2666 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0066.g2666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2667 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 31 Block0066.g2667 ⟨a2666, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2668 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0066.g2668 ⟨a2667, trivial, trivial, trivial⟩

theorem a2669 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0066.g2669 ⟨trivial, trivial, trivial⟩

theorem a2670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0066.g2670 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2671 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0066.g2671 ⟨a2670, trivial, trivial⟩

theorem a2672 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0066.g2672 ⟨trivial, trivial, a2671, trivial⟩

theorem a2673 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0066.g2673 ⟨trivial, trivial, trivial, trivial⟩

theorem a2674 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2674 ⟨trivial, a2673, trivial⟩

theorem a2675 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0066.g2675 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2676 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0066.g2676 ⟨a2675, trivial, trivial⟩

theorem a2677 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2677 ⟨trivial, a2676, trivial⟩

theorem a2678 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2678 ⟨trivial, a2677, trivial⟩

theorem a2679 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0066.g2679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2680 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0067.g2680 ⟨trivial, trivial, trivial, trivial⟩

theorem a2681 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2681 ⟨trivial, a2680, trivial⟩

theorem a2682 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 382 Block0067.g2682 ⟨trivial, a2681, trivial, trivial, trivial, trivial, trivial, trivial, a2679, trivial⟩

theorem a2683 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0067.g2683 ⟨a2682, a2678, a2674, trivial, trivial, a2672, trivial⟩

theorem a2684 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0067.g2684 ⟨a2683, trivial, trivial⟩

theorem a2685 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2685 ⟨trivial, a2684, trivial⟩

theorem a2686 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0067.g2686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2687 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0067.g2687 ⟨a2686, trivial, trivial, trivial, trivial⟩

theorem a2688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0067.g2688 ⟨trivial, trivial, trivial⟩

theorem a2689 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2689 ⟨trivial, a2688, trivial⟩

theorem a2690 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0067.g2690 ⟨trivial, trivial, trivial⟩

theorem a2691 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0067.g2691 ⟨trivial, a2690, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2692 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0067.g2692 ⟨a2691, a2689, trivial, trivial⟩

theorem a2693 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2693 ⟨trivial, a2692, trivial⟩

theorem a2694 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0067.g2694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2695 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 126 Block0067.g2695 ⟨a2694, a2693, trivial, trivial, trivial, trivial, trivial, trivial, a2687, trivial⟩

theorem a2696 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0067.g2696 ⟨a2695, a2685, a2669, trivial, trivial, a2668, trivial⟩

theorem a2697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0067.g2697 ⟨a2696, trivial, trivial⟩

theorem a2698 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0067.g2698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2699 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0067.g2699 ⟨a2698, trivial, trivial⟩

theorem a2700 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2700 ⟨trivial, a2699, trivial⟩

theorem a2701 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0067.g2701 ⟨a2700, a2697, trivial⟩

theorem a2702 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0067.g2702 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2703 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0067.g2703 ⟨a2702, trivial, trivial⟩

theorem a2704 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2704 ⟨trivial, a2703, trivial⟩

theorem a2705 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2705 ⟨trivial, a2704, trivial⟩

theorem a2706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0067.g2706 ⟨trivial, trivial, a2705, trivial⟩

theorem a2707 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0067.g2707 ⟨trivial, trivial, trivial, trivial⟩

theorem a2708 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2708 ⟨trivial, a2707, trivial⟩

theorem a2709 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0067.g2709 ⟨trivial, trivial, trivial⟩

theorem a2710 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2710 ⟨trivial, a2709, trivial⟩

theorem a2711 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2711 ⟨trivial, a2710, trivial⟩

theorem a2712 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0067.g2712 ⟨trivial, trivial, trivial, trivial⟩

theorem a2713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2713 ⟨trivial, a2712, trivial⟩

theorem a2714 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0067.g2714 ⟨trivial, trivial, a2713, trivial⟩

theorem a2715 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0067.g2715 ⟨trivial, trivial, trivial, a2714, trivial⟩

theorem a2716 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0067.g2716 ⟨trivial, trivial, trivial, trivial⟩

theorem a2717 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2717 ⟨trivial, a2716, trivial⟩

theorem a2718 : GoodAt (mkPar 12 5) tab12 [9, 5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0067.g2718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2719 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 254 Block0067.g2719 ⟨a2718, a2717, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a2715, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5

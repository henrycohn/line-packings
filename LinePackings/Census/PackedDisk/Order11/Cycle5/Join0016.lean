module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0064
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0065
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0066
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0067
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0015

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a2560 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0064.g2560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2561 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0064.g2561 ⟨trivial, trivial, trivial, trivial, trivial, a2560, trivial⟩

theorem a2562 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0064.g2562 ⟨a2561, a2559, a2557, trivial, trivial, a2556, trivial⟩

theorem a2563 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0064.g2563 ⟨a2562, a2553, trivial, trivial⟩

theorem a2564 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2564 ⟨trivial, a2563, trivial⟩

theorem a2565 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0064.g2565 ⟨trivial, trivial, trivial, trivial⟩

theorem a2566 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0064.g2566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2567 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0064.g2567 ⟨a2566, a2565, trivial, trivial⟩

theorem a2568 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0064.g2568 ⟨trivial, trivial, trivial⟩

theorem a2569 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2569 ⟨trivial, a2568, trivial⟩

theorem a2570 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0064.g2570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2571 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0064.g2571 ⟨a2570, a2569, trivial, trivial, trivial⟩

theorem a2572 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2572 ⟨trivial, a2571, trivial⟩

theorem a2573 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0064.g2573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2574 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0064.g2574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2573, trivial⟩

theorem a2575 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0064.g2575 ⟨a2574, a2572, trivial, trivial, trivial, a2567, trivial⟩

theorem a2576 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0064.g2576 ⟨a2575, a2564, trivial, trivial⟩

theorem a2577 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0064.g2577 ⟨trivial, trivial, trivial, trivial⟩

theorem a2578 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0064.g2578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2579 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0064.g2579 ⟨a2578, trivial, trivial, trivial⟩

theorem a2580 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2580 ⟨trivial, a2579, trivial⟩

theorem a2581 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0064.g2581 ⟨trivial, trivial, trivial⟩

theorem a2582 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block0064.g2582 ⟨trivial, a2581, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2583 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0064.g2583 ⟨a2582, a2580, a2577, trivial, trivial⟩

theorem a2584 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0064.g2584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2585 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0064.g2585 ⟨a2584, trivial, trivial, trivial, trivial⟩

theorem a2586 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2586 ⟨trivial, a2585, trivial⟩

theorem a2587 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0064.g2587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2588 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0064.g2588 ⟨a2587, a2586, trivial, trivial, trivial⟩

theorem a2589 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2589 ⟨trivial, a2588, trivial⟩

theorem a2590 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0064.g2590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2591 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0064.g2591 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2592 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2592 ⟨trivial, a2591, trivial⟩

theorem a2593 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0064.g2593 ⟨trivial, a2592, trivial, trivial, trivial, trivial, a2590, trivial⟩

theorem a2594 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0064.g2594 ⟨a2593, a2589, trivial, trivial, a2583, trivial⟩

theorem a2595 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0064.g2595 ⟨a2594, a2576, trivial⟩

theorem a2596 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0064.g2596 ⟨a2595, trivial⟩

theorem a2597 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0064.g2597 ⟨trivial, trivial, trivial, trivial⟩

theorem a2598 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2598 ⟨trivial, a2597, trivial⟩

theorem a2599 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0064.g2599 ⟨trivial, a2598, trivial⟩

theorem a2600 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0065.g2600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2601 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0065.g2601 ⟨a2600, a2599, trivial, trivial⟩

theorem a2602 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0065.g2602 ⟨trivial, a2601, trivial⟩

theorem a2603 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0065.g2603 ⟨trivial, trivial, trivial⟩

theorem a2604 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0065.g2604 ⟨trivial, a2603, trivial, trivial, trivial, trivial, trivial⟩

theorem a2605 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0065.g2605 ⟨a2604, a2602, trivial, trivial⟩

theorem a2606 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0065.g2606 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2607 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0065.g2607 ⟨a2606, a2605, trivial⟩

theorem a2608 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0065.g2608 ⟨a2607, trivial⟩

theorem a2609 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0065.g2609 ⟨a2608, a2596, trivial⟩

theorem a2610 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0065.g2610 ⟨a2609, trivial⟩

theorem a2611 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0065.g2611 ⟨a2610, trivial⟩

theorem a2612 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0065.g2612 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2613 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0065.g2613 ⟨a2612, trivial, trivial⟩

theorem a2614 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0065.g2614 ⟨trivial, trivial, trivial, trivial⟩

theorem a2615 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0065.g2615 ⟨trivial, trivial, trivial, trivial⟩

theorem a2616 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0065.g2616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2617 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0065.g2617 ⟨a2616, a2615, trivial, trivial⟩

theorem a2618 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0065.g2618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2619 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0065.g2619 ⟨a2618, trivial, a2617, trivial⟩

theorem a2620 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0065.g2620 ⟨trivial, a2619, trivial⟩

theorem a2621 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0065.g2621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2622 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0065.g2622 ⟨trivial, a2621, trivial⟩

theorem a2623 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block0065.g2623 ⟨trivial, a2622, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2624 : GoodAt (mkPar 11 5) tab11 [0, 2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0065.g2624 ⟨a2623, a2620, trivial, trivial, trivial⟩

theorem a2625 : GoodAt (mkPar 11 5) tab11 [2, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0065.g2625 ⟨a2624, trivial⟩

theorem a2626 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0065.g2626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2627 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0065.g2627 ⟨a2626, trivial⟩

theorem a2628 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0065.g2628 ⟨a2627, a2625, trivial, a2614, trivial⟩

theorem a2629 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0065.g2629 ⟨a2628, trivial, a2613, trivial⟩

theorem a2630 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0065.g2630 ⟨a2629, trivial, trivial⟩

theorem a2631 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0065.g2631 ⟨a2630, a2611, trivial⟩

theorem a2632 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0065.g2632 ⟨trivial, trivial, trivial⟩

theorem a2633 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0065.g2633 ⟨trivial, trivial, trivial⟩

theorem a2634 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0065.g2634 ⟨trivial, a2633, trivial⟩

theorem a2635 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0065.g2635 ⟨trivial, a2634, trivial, trivial⟩

theorem a2636 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0065.g2636 ⟨trivial, a2635, trivial⟩

theorem a2637 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0065.g2637 ⟨trivial, a2636, trivial⟩

theorem a2638 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0065.g2638 ⟨trivial, trivial, trivial, trivial⟩

theorem a2639 : GoodAt (mkPar 11 5) tab11 [5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0065.g2639 ⟨trivial, a2638, trivial⟩

theorem a2640 : GoodAt (mkPar 11 5) tab11 [5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block0066.g2640 ⟨trivial, a2639, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2641 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block0066.g2641 ⟨a2640, a2637, trivial, trivial, trivial, trivial, trivial⟩

theorem a2642 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0066.g2642 ⟨a2641, trivial, trivial, a2632, trivial⟩

theorem a2643 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0066.g2643 ⟨a2642, trivial, trivial⟩

theorem a2644 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0066.g2644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2645 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0066.g2645 ⟨a2644, trivial, trivial, trivial⟩

theorem a2646 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0066.g2646 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2647 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0066.g2647 ⟨a2646, trivial, trivial⟩

theorem a2648 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0066.g2648 ⟨trivial, a2647, trivial⟩

theorem a2649 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0066.g2649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2650 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0066.g2650 ⟨a2649, a2648, trivial, trivial, a2645, trivial⟩

theorem a2651 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0066.g2651 ⟨a2650, a2643, trivial⟩

theorem a2652 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0066.g2652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2653 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block0066.g2653 ⟨a2652, trivial, trivial, trivial, trivial, trivial⟩

theorem a2654 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0066.g2654 ⟨a2653, trivial, trivial⟩

theorem a2655 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0066.g2655 ⟨trivial, trivial, trivial⟩

theorem a2656 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0066.g2656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2657 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0066.g2657 ⟨a2656, a2655, a2654, trivial⟩

theorem a2658 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0066.g2658 ⟨trivial, trivial, trivial⟩

theorem a2659 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0066.g2659 ⟨trivial, trivial, trivial⟩

theorem a2660 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0066.g2660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2661 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0066.g2661 ⟨a2660, a2659, trivial, trivial, a2658, trivial⟩

theorem a2662 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0066.g2662 ⟨a2661, trivial, trivial⟩

theorem a2663 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0066.g2663 ⟨trivial, trivial, trivial, trivial⟩

theorem a2664 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0066.g2664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2665 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0066.g2665 ⟨a2664, trivial, trivial, trivial, a2663, trivial⟩

theorem a2666 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0066.g2666 ⟨a2665, a2662, trivial⟩

theorem a2667 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0066.g2667 ⟨trivial, a2666, trivial⟩

theorem a2668 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0066.g2668 ⟨trivial, trivial, trivial⟩

theorem a2669 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0066.g2669 ⟨trivial, trivial, trivial, trivial⟩

theorem a2670 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0066.g2670 ⟨trivial, a2669, trivial⟩

theorem a2671 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0066.g2671 ⟨trivial, a2670, trivial, trivial, trivial, a2668, trivial⟩

theorem a2672 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0066.g2672 ⟨a2671, a2667, trivial, trivial⟩

theorem a2673 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0066.g2673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2674 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0066.g2674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2675 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0066.g2675 ⟨trivial, a2674, trivial⟩

theorem a2676 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block0066.g2676 ⟨trivial, a2675, trivial, trivial, a2673, trivial⟩

theorem a2677 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0066.g2677 ⟨a2676, a2672, trivial⟩

theorem a2678 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0066.g2678 ⟨trivial, a2677, trivial⟩

theorem a2679 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0066.g2679 ⟨trivial, trivial, trivial⟩

theorem a2680 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2680 ⟨trivial, a2679, trivial⟩

theorem a2681 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0067.g2681 ⟨trivial, a2680, trivial, trivial⟩

theorem a2682 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0067.g2682 ⟨trivial, trivial, trivial⟩

theorem a2683 : GoodAt (mkPar 11 5) tab11 [0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0067.g2683 ⟨trivial, a2682, trivial, a2681, trivial⟩

theorem a2684 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0067.g2684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2685 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0067.g2685 ⟨a2684, trivial, trivial⟩

theorem a2686 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0067.g2686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2687 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0067.g2687 ⟨a2686, a2685, trivial⟩

theorem a2688 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2688 ⟨trivial, a2687, trivial⟩

theorem a2689 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0067.g2689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2690 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0067.g2690 ⟨a2689, a2688, trivial, trivial, trivial⟩

theorem a2691 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0067.g2691 ⟨trivial, trivial, trivial⟩

theorem a2692 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2692 ⟨trivial, a2691, trivial⟩

theorem a2693 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0067.g2693 ⟨trivial, a2692, trivial, trivial, trivial⟩

theorem a2694 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2694 ⟨trivial, a2693, trivial⟩

theorem a2695 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0067.g2695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2696 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0067.g2696 ⟨a2695, a2694, a2690, trivial⟩

theorem a2697 : GoodAt (mkPar 11 5) tab11 [4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2697 ⟨trivial, a2696, trivial⟩

theorem a2698 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0067.g2698 ⟨trivial, trivial, trivial, trivial⟩

theorem a2699 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2699 ⟨trivial, a2698, trivial⟩

theorem a2700 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0067.g2700 ⟨trivial, a2699, trivial, trivial, trivial, trivial⟩

theorem a2701 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0067.g2701 ⟨trivial, trivial, trivial, trivial⟩

theorem a2702 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2702 ⟨trivial, a2701, trivial⟩

theorem a2703 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0067.g2703 ⟨trivial, a2702, trivial, trivial, trivial, trivial⟩

theorem a2704 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2704 ⟨trivial, a2703, trivial⟩

theorem a2705 : GoodAt (mkPar 11 5) tab11 [0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0067.g2705 ⟨trivial, a2704, trivial, a2700, trivial⟩

theorem a2706 : GoodAt (mkPar 11 5) tab11 [4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0067.g2706 ⟨a2705, trivial⟩

theorem a2707 : GoodAt (mkPar 11 5) tab11 [5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0067.g2707 ⟨trivial, a2706, trivial, trivial, trivial, trivial, trivial⟩

theorem a2708 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0067.g2708 ⟨a2707, a2697, trivial, trivial, trivial, a2683, trivial⟩

theorem a2709 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0067.g2709 ⟨a2708, a2678, trivial, trivial, a2657, trivial⟩

theorem a2710 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0067.g2710 ⟨a2709, trivial, trivial, a2651, trivial⟩

theorem a2711 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0067.g2711 ⟨a2710, a2631, trivial⟩

theorem a2712 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0067.g2712 ⟨trivial, trivial, trivial⟩

theorem a2713 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0067.g2713 ⟨trivial, trivial, trivial, trivial⟩

theorem a2714 : GoodAt (mkPar 11 5) tab11 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0067.g2714 ⟨trivial, a2713, trivial⟩

theorem a2715 : GoodAt (mkPar 11 5) tab11 [1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0067.g2715 ⟨a2714, trivial⟩

theorem a2716 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0067.g2716 ⟨trivial, a2715, trivial, trivial⟩

theorem a2717 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0067.g2717 ⟨trivial, trivial, trivial⟩

theorem a2718 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0067.g2718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2719 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0067.g2719 ⟨a2718, a2717, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5

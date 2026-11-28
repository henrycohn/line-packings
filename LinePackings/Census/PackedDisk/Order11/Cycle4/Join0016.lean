module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0064
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0065
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0066
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0067
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0015

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a2560 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0064.g2560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2561 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0064.g2561 ⟨a2560, trivial, trivial, trivial, trivial⟩

theorem a2562 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0064.g2562 ⟨a2561, a2559, trivial⟩

theorem a2563 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2563 ⟨trivial, a2562, trivial⟩

theorem a2564 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0064.g2564 ⟨a2563, a2557, trivial⟩

theorem a2565 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0064.g2565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2566 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0064.g2566 ⟨a2565, trivial, trivial⟩

theorem a2567 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2567 ⟨trivial, trivial, trivial, trivial⟩

theorem a2568 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2568 ⟨trivial, a2567, trivial⟩

theorem a2569 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2569 ⟨a2568, trivial⟩

theorem a2570 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0064.g2570 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2571 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0064.g2571 ⟨a2570, trivial, trivial, a2569, trivial⟩

theorem a2572 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0064.g2572 ⟨a2571, a2566, trivial⟩

theorem a2573 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2573 ⟨trivial, trivial, trivial, trivial⟩

theorem a2574 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2574 ⟨a2573, trivial⟩

theorem a2575 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2575 ⟨trivial, a2574, trivial⟩

theorem a2576 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0064.g2576 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2577 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2577 ⟨a2576, trivial⟩

theorem a2578 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0064.g2578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2579 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2579 ⟨a2578, trivial⟩

theorem a2580 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2580 ⟨trivial, a2579, trivial⟩

theorem a2581 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0064.g2581 ⟨trivial, a2580, trivial, trivial, trivial, a2577, trivial⟩

theorem a2582 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0064.g2582 ⟨a2581, a2575, trivial, trivial, trivial, trivial⟩

theorem a2583 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0064.g2583 ⟨a2582, a2572, trivial, trivial⟩

theorem a2584 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0064.g2584 ⟨trivial, trivial, trivial⟩

theorem a2585 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2585 ⟨trivial, a2584, trivial⟩

theorem a2586 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0064.g2586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2587 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2587 ⟨a2586, trivial⟩

theorem a2588 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0064.g2588 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2589 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2589 ⟨a2588, trivial⟩

theorem a2590 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2590 ⟨trivial, a2589, trivial⟩

theorem a2591 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0064.g2591 ⟨trivial, a2590, trivial, trivial, trivial, trivial, a2587, trivial⟩

theorem a2592 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0064.g2592 ⟨a2591, a2585, trivial, trivial⟩

theorem a2593 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0064.g2593 ⟨trivial, trivial, trivial, trivial⟩

theorem a2594 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0064.g2594 ⟨a2593, trivial⟩

theorem a2595 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2595 ⟨trivial, a2594, trivial⟩

theorem a2596 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0064.g2596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2597 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0064.g2597 ⟨a2596, a2595, trivial, trivial, trivial⟩

theorem a2598 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0064.g2598 ⟨trivial, a2597, trivial⟩

theorem a2599 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0064.g2599 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2600 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0065.g2600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2601 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2601 ⟨trivial, a2600, trivial⟩

theorem a2602 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0065.g2602 ⟨trivial, a2601, trivial, trivial, trivial, trivial, a2599, trivial⟩

theorem a2603 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0065.g2603 ⟨a2602, a2598, trivial, trivial, trivial, a2592, trivial⟩

theorem a2604 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0065.g2604 ⟨a2603, a2583, trivial⟩

theorem a2605 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0065.g2605 ⟨trivial, trivial, trivial⟩

theorem a2606 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2606 ⟨trivial, a2605, trivial⟩

theorem a2607 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0065.g2607 ⟨trivial, trivial, trivial⟩

theorem a2608 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0065.g2608 ⟨trivial, trivial, trivial, trivial⟩

theorem a2609 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0065.g2609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2610 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2610 ⟨trivial, a2609, trivial⟩

theorem a2611 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2611 ⟨trivial, a2610, trivial⟩

theorem a2612 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0065.g2612 ⟨trivial, trivial, trivial, a2611, trivial⟩

theorem a2613 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0065.g2613 ⟨a2612, a2608, trivial⟩

theorem a2614 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0065.g2614 ⟨trivial, trivial, trivial, trivial⟩

theorem a2615 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0065.g2615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2616 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0065.g2616 ⟨a2615, trivial, trivial, a2614, trivial⟩

theorem a2617 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0065.g2617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2618 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0065.g2618 ⟨a2617, a2616, trivial⟩

theorem a2619 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2619 ⟨trivial, a2618, trivial⟩

theorem a2620 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0065.g2620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2621 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0065.g2621 ⟨trivial, trivial, a2620, trivial⟩

theorem a2622 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0065.g2622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2623 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0065.g2623 ⟨trivial, trivial, a2622, trivial⟩

theorem a2624 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2624 ⟨trivial, a2623, trivial⟩

theorem a2625 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0065.g2625 ⟨trivial, a2624, trivial, trivial, trivial, trivial, a2621, trivial⟩

theorem a2626 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0065.g2626 ⟨a2625, a2619, trivial, trivial, trivial, trivial, trivial⟩

theorem a2627 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0065.g2627 ⟨a2626, a2613, trivial, trivial⟩

theorem a2628 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0065.g2628 ⟨trivial, trivial, trivial⟩

theorem a2629 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0065.g2629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2630 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2630 ⟨trivial, a2629, trivial⟩

theorem a2631 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0065.g2631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2632 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2632 ⟨trivial, a2631, trivial⟩

theorem a2633 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2633 ⟨trivial, a2632, trivial⟩

theorem a2634 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0065.g2634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2635 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0065.g2635 ⟨a2634, a2633, trivial, trivial, trivial, trivial, a2630, trivial⟩

theorem a2636 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0065.g2636 ⟨a2635, a2628, trivial, trivial⟩

theorem a2637 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0065.g2637 ⟨trivial, a2636, trivial⟩

theorem a2638 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0065.g2638 ⟨trivial, trivial, trivial⟩

theorem a2639 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0065.g2639 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2640 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2640 ⟨trivial, a2639, trivial⟩

theorem a2641 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0066.g2641 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2642 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0066.g2642 ⟨trivial, trivial, a2641, trivial⟩

theorem a2643 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2643 ⟨trivial, a2642, trivial⟩

theorem a2644 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0066.g2644 ⟨trivial, a2643, trivial, trivial, trivial, trivial, trivial, a2640, trivial⟩

theorem a2645 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0066.g2645 ⟨a2644, a2638, trivial, trivial⟩

theorem a2646 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0066.g2646 ⟨trivial, trivial, trivial⟩

theorem a2647 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0066.g2647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2648 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2648 ⟨trivial, a2647, trivial⟩

theorem a2649 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2649 ⟨trivial, a2648, trivial⟩

theorem a2650 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0066.g2650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2651 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0066.g2651 ⟨a2650, a2649, trivial, trivial, trivial⟩

theorem a2652 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2652 ⟨trivial, a2651, trivial⟩

theorem a2653 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0066.g2653 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2654 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2654 ⟨trivial, a2653, trivial⟩

theorem a2655 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2655 ⟨trivial, a2654, trivial⟩

theorem a2656 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0066.g2656 ⟨trivial, a2655, trivial, trivial, trivial⟩

theorem a2657 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0066.g2657 ⟨trivial, trivial, trivial⟩

theorem a2658 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2658 ⟨trivial, a2657, trivial⟩

theorem a2659 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0066.g2659 ⟨trivial, a2658, trivial, trivial, trivial, trivial⟩

theorem a2660 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2660 ⟨trivial, a2659, trivial⟩

theorem a2661 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0066.g2661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2662 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0066.g2662 ⟨a2661, a2660, trivial, trivial, trivial, trivial, trivial, a2656, trivial⟩

theorem a2663 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 10 Block0066.g2663 ⟨a2662, a2652, trivial, a2646, trivial, a2645, trivial⟩

theorem a2664 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0066.g2664 ⟨a2663, a2637, a2627, trivial⟩

theorem a2665 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0066.g2665 ⟨trivial, trivial, trivial, trivial⟩

theorem a2666 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2666 ⟨trivial, a2665, trivial⟩

theorem a2667 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0066.g2667 ⟨a2666, a2664, trivial⟩

theorem a2668 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0066.g2668 ⟨trivial, trivial, trivial, trivial⟩

theorem a2669 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2669 ⟨trivial, a2668, trivial⟩

theorem a2670 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0066.g2670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2671 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0066.g2671 ⟨a2670, a2669, trivial, trivial⟩

theorem a2672 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0066.g2672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2673 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0066.g2673 ⟨a2672, trivial, trivial, trivial⟩

theorem a2674 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2674 ⟨trivial, a2673, trivial⟩

theorem a2675 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0066.g2675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2676 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0066.g2676 ⟨a2675, a2674, a2671, trivial⟩

theorem a2677 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0066.g2677 ⟨trivial, trivial, trivial, trivial⟩

theorem a2678 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0066.g2678 ⟨trivial, trivial, trivial, trivial⟩

theorem a2679 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0066.g2679 ⟨trivial, a2678, trivial⟩

theorem a2680 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0067.g2680 ⟨trivial, a2679, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2681 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0067.g2681 ⟨a2680, trivial, a2677, trivial, trivial⟩

theorem a2682 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0067.g2682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2683 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0067.g2683 ⟨a2682, trivial, trivial, trivial, trivial⟩

theorem a2684 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2684 ⟨trivial, a2683, trivial⟩

theorem a2685 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0067.g2685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2686 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0067.g2686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2687 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2687 ⟨trivial, a2686, trivial⟩

theorem a2688 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0067.g2688 ⟨trivial, a2687, trivial, trivial, trivial, trivial, a2685, trivial⟩

theorem a2689 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0067.g2689 ⟨a2688, a2684, trivial, a2681, trivial⟩

theorem a2690 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2690 ⟨trivial, a2689, trivial⟩

theorem a2691 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0067.g2691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2692 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0067.g2692 ⟨trivial, trivial, trivial⟩

theorem a2693 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0067.g2693 ⟨trivial, a2692, trivial, a2691, trivial⟩

theorem a2694 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0067.g2694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2695 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0067.g2695 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2696 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2696 ⟨trivial, a2695, trivial⟩

theorem a2697 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0067.g2697 ⟨trivial, a2696, trivial, trivial, a2694, trivial⟩

theorem a2698 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2698 ⟨trivial, a2697, trivial⟩

theorem a2699 : GoodAt (mkPar 11 4) tab11 [6, 6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0067.g2699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2700 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0067.g2700 ⟨a2699, a2698, trivial, trivial, trivial, trivial, a2693, trivial⟩

theorem a2701 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0067.g2701 ⟨a2700, a2690, trivial, trivial, trivial, trivial, a2676, trivial⟩

theorem a2702 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0067.g2702 ⟨a2701, a2667, a2607, a2606, trivial, a2604, trivial⟩

theorem a2703 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0067.g2703 ⟨a2702, a2564, trivial, trivial⟩

theorem a2704 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0067.g2704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2705 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0067.g2705 ⟨a2704, trivial, trivial, trivial, trivial, trivial⟩

theorem a2706 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0067.g2706 ⟨a2705, trivial, trivial, trivial⟩

theorem a2707 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0067.g2707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2708 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0067.g2708 ⟨a2707, trivial, trivial, trivial, trivial⟩

theorem a2709 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0067.g2709 ⟨a2708, a2706, trivial⟩

theorem a2710 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2710 ⟨trivial, a2709, trivial⟩

theorem a2711 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0067.g2711 ⟨trivial, trivial, trivial⟩

theorem a2712 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0067.g2712 ⟨trivial, trivial, trivial, trivial⟩

theorem a2713 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0067.g2713 ⟨trivial, a2712, trivial⟩

theorem a2714 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0067.g2714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2715 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0067.g2715 ⟨a2714, a2713, trivial, trivial, trivial, a2711, trivial⟩

theorem a2716 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0067.g2716 ⟨a2715, a2710, trivial, trivial⟩

theorem a2717 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0067.g2717 ⟨trivial, trivial, trivial⟩

theorem a2718 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0067.g2718 ⟨a2717, a2716, trivial⟩

theorem a2719 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0067.g2719 ⟨a2718, a2703, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4

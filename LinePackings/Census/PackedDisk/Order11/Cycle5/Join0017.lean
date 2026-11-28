module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0068
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0069
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0070
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0071
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0016

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a2720 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0068.g2720 ⟨trivial, a2719, trivial⟩

theorem a2721 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0068.g2721 ⟨trivial, trivial, trivial, trivial⟩

theorem a2722 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0068.g2722 ⟨trivial, trivial, a2721, trivial⟩

theorem a2723 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0068.g2723 ⟨a2722, trivial⟩

theorem a2724 : GoodAt (mkPar 11 5) tab11 [4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0068.g2724 ⟨trivial, a2723, trivial, trivial, trivial, trivial, trivial⟩

theorem a2725 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block0068.g2725 ⟨a2724, a2720, a2716, trivial, a2712, trivial⟩

theorem a2726 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0068.g2726 ⟨a2725, trivial, trivial⟩

theorem a2727 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0068.g2727 ⟨a2726, trivial, trivial⟩

theorem a2728 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0068.g2728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2729 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0068.g2729 ⟨a2728, trivial, trivial⟩

theorem a2730 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0068.g2730 ⟨trivial, trivial, trivial⟩

theorem a2731 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0068.g2731 ⟨trivial, trivial, trivial⟩

theorem a2732 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0068.g2732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2733 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block0068.g2733 ⟨a2732, a2731, trivial, trivial, trivial, trivial, trivial⟩

theorem a2734 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0068.g2734 ⟨a2733, a2730, trivial, trivial, a2729, trivial⟩

theorem a2735 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0068.g2735 ⟨a2734, a2727, trivial⟩

theorem a2736 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0068.g2736 ⟨trivial, trivial, trivial⟩

theorem a2737 : GoodAt (mkPar 11 5) tab11 [5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0068.g2737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2738 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 31 Block0068.g2738 ⟨a2737, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2739 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0068.g2739 ⟨a2738, trivial, trivial, a2736, trivial⟩

theorem a2740 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0068.g2740 ⟨a2739, trivial, trivial⟩

theorem a2741 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0068.g2741 ⟨trivial, trivial, trivial, trivial⟩

theorem a2742 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0068.g2742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2743 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0068.g2743 ⟨a2742, trivial, trivial, trivial, a2741, trivial⟩

theorem a2744 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0068.g2744 ⟨a2743, a2740, trivial⟩

theorem a2745 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0068.g2745 ⟨trivial, a2744, trivial⟩

theorem a2746 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0068.g2746 ⟨trivial, trivial, trivial⟩

theorem a2747 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0068.g2747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2748 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0068.g2748 ⟨a2747, trivial, trivial, trivial, a2746, trivial⟩

theorem a2749 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0068.g2749 ⟨a2748, trivial, trivial⟩

theorem a2750 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0068.g2750 ⟨trivial, trivial, trivial⟩

theorem a2751 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0068.g2751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2752 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0068.g2752 ⟨a2751, a2750, a2749, trivial⟩

theorem a2753 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0068.g2753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2754 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block0068.g2754 ⟨a2753, trivial, trivial, trivial, trivial, trivial⟩

theorem a2755 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0068.g2755 ⟨a2754, trivial, trivial⟩

theorem a2756 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0068.g2756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2757 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0068.g2757 ⟨a2756, trivial, trivial⟩

theorem a2758 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0068.g2758 ⟨trivial, a2757, trivial⟩

theorem a2759 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0068.g2759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2760 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0069.g2760 ⟨a2759, a2758, a2755, trivial⟩

theorem a2761 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2761 ⟨trivial, a2760, trivial⟩

theorem a2762 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0069.g2762 ⟨trivial, trivial, trivial⟩

theorem a2763 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2763 ⟨trivial, a2762, trivial⟩

theorem a2764 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2764 ⟨trivial, a2763, trivial⟩

theorem a2765 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2765 ⟨trivial, a2764, trivial⟩

theorem a2766 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2766 ⟨trivial, a2765, trivial⟩

theorem a2767 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0069.g2767 ⟨trivial, a2766, trivial, trivial⟩

theorem a2768 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0069.g2768 ⟨trivial, trivial, trivial, a2767, trivial⟩

theorem a2769 : GoodAt (mkPar 11 5) tab11 [1, 4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0069.g2769 ⟨trivial, trivial, trivial⟩

theorem a2770 : GoodAt (mkPar 11 5) tab11 [4, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0069.g2770 ⟨trivial, a2769, trivial, trivial⟩

theorem a2771 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0069.g2771 ⟨trivial, trivial, trivial⟩

theorem a2772 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2772 ⟨trivial, a2771, trivial⟩

theorem a2773 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2773 ⟨trivial, a2772, trivial⟩

theorem a2774 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0069.g2774 ⟨trivial, a2773, trivial, trivial⟩

theorem a2775 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0069.g2775 ⟨trivial, trivial, trivial, a2774, trivial⟩

theorem a2776 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2776 ⟨trivial, a2775, trivial⟩

theorem a2777 : GoodAt (mkPar 11 5) tab11 [0, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0069.g2777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2778 : GoodAt (mkPar 11 5) tab11 [0, 7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0069.g2778 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2779 : GoodAt (mkPar 11 5) tab11 [7, 7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2779 ⟨trivial, a2778, trivial⟩

theorem a2780 : GoodAt (mkPar 11 5) tab11 [7, 5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block0069.g2780 ⟨trivial, a2779, trivial, trivial, trivial, trivial, trivial, trivial, a2777, trivial⟩

theorem a2781 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block0069.g2781 ⟨a2780, a2776, trivial, a2770, trivial, trivial, trivial, a2768, trivial⟩

theorem a2782 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0069.g2782 ⟨a2781, a2761, trivial, trivial, trivial, a2752, trivial⟩

theorem a2783 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0069.g2783 ⟨a2782, a2745, a2735, trivial⟩

theorem a2784 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0069.g2784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2785 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0069.g2785 ⟨a2784, trivial, trivial, trivial, trivial⟩

theorem a2786 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0069.g2786 ⟨a2785, trivial, trivial⟩

theorem a2787 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0069.g2787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2788 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0069.g2788 ⟨a2787, a2786, trivial⟩

theorem a2789 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0069.g2789 ⟨trivial, trivial, trivial, trivial⟩

theorem a2790 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0069.g2790 ⟨trivial, trivial, trivial⟩

theorem a2791 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2791 ⟨trivial, a2790, trivial⟩

theorem a2792 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0069.g2792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2793 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0069.g2793 ⟨a2792, a2791, trivial, trivial, a2789, trivial⟩

theorem a2794 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0069.g2794 ⟨a2793, a2788, trivial⟩

theorem a2795 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0069.g2795 ⟨trivial, a2794, trivial⟩

theorem a2796 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0069.g2796 ⟨trivial, trivial, trivial⟩

theorem a2797 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0069.g2797 ⟨trivial, trivial, trivial⟩

theorem a2798 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0069.g2798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2799 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0069.g2799 ⟨a2798, trivial, a2797, trivial⟩

theorem a2800 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2800 ⟨trivial, a2799, trivial⟩

theorem a2801 : GoodAt (mkPar 11 5) tab11 [0, 3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0070.g2801 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2802 : GoodAt (mkPar 11 5) tab11 [3, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0070.g2802 ⟨a2801, trivial⟩

theorem a2803 : GoodAt (mkPar 11 5) tab11 [4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0070.g2803 ⟨trivial, a2802, trivial, trivial, trivial, trivial⟩

theorem a2804 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0070.g2804 ⟨a2803, a2800, trivial, trivial, a2796, trivial⟩

theorem a2805 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0070.g2805 ⟨a2804, a2795, trivial, trivial⟩

theorem a2806 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0070.g2806 ⟨a2805, trivial, trivial⟩

theorem a2807 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0070.g2807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2808 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0070.g2808 ⟨a2807, trivial, trivial⟩

theorem a2809 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0070.g2809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2810 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2810 ⟨trivial, a2809, trivial⟩

theorem a2811 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0070.g2811 ⟨trivial, a2810, trivial, trivial, trivial, trivial⟩

theorem a2812 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0070.g2812 ⟨a2811, trivial, trivial, a2808, trivial⟩

theorem a2813 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0070.g2813 ⟨a2812, a2806, trivial⟩

theorem a2814 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0070.g2814 ⟨trivial, trivial, trivial⟩

theorem a2815 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2815 ⟨trivial, a2814, trivial⟩

theorem a2816 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2816 ⟨trivial, a2815, trivial⟩

theorem a2817 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2817 ⟨trivial, a2816, trivial⟩

theorem a2818 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0070.g2818 ⟨trivial, trivial, trivial⟩

theorem a2819 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2819 ⟨trivial, a2818, trivial⟩

theorem a2820 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0070.g2820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2821 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0070.g2821 ⟨a2820, a2819, trivial, trivial, trivial, a2817, trivial⟩

theorem a2822 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0070.g2822 ⟨a2821, trivial, trivial⟩

theorem a2823 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0070.g2823 ⟨trivial, trivial, trivial⟩

theorem a2824 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0070.g2824 ⟨trivial, trivial, trivial, trivial⟩

theorem a2825 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0070.g2825 ⟨trivial, trivial, trivial, trivial, trivial, a2824, trivial⟩

theorem a2826 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0070.g2826 ⟨a2825, a2823, a2822, trivial⟩

theorem a2827 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0070.g2827 ⟨trivial, trivial, trivial⟩

theorem a2828 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0070.g2828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2829 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0070.g2829 ⟨a2828, a2827, trivial⟩

theorem a2830 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0070.g2830 ⟨trivial, trivial, trivial, trivial⟩

theorem a2831 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0070.g2831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2832 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0070.g2832 ⟨a2831, trivial, trivial, trivial, a2830, trivial⟩

theorem a2833 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0070.g2833 ⟨a2832, a2829, trivial⟩

theorem a2834 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2834 ⟨trivial, a2833, trivial⟩

theorem a2835 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0070.g2835 ⟨trivial, trivial, trivial⟩

theorem a2836 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0070.g2836 ⟨trivial, trivial, trivial, trivial⟩

theorem a2837 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0070.g2837 ⟨trivial, a2836, trivial⟩

theorem a2838 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0070.g2838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2839 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0070.g2839 ⟨a2838, a2837, trivial, trivial, trivial, a2835, trivial⟩

theorem a2840 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0071.g2840 ⟨a2839, a2834, trivial, trivial⟩

theorem a2841 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0071.g2841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2842 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0071.g2842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2843 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2843 ⟨trivial, a2842, trivial⟩

theorem a2844 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0071.g2844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2845 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0071.g2845 ⟨a2844, a2843, trivial, trivial, a2841, trivial⟩

theorem a2846 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0071.g2846 ⟨a2845, a2840, trivial⟩

theorem a2847 : GoodAt (mkPar 11 5) tab11 [1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0071.g2847 ⟨trivial, trivial, trivial⟩

theorem a2848 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0071.g2848 ⟨a2847, a2846, trivial⟩

theorem a2849 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0071.g2849 ⟨trivial, trivial, trivial⟩

theorem a2850 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2850 ⟨trivial, a2849, trivial⟩

theorem a2851 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0071.g2851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2852 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0071.g2852 ⟨a2851, a2850, trivial, trivial⟩

theorem a2853 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0071.g2853 ⟨trivial, trivial, trivial⟩

theorem a2854 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0071.g2854 ⟨trivial, a2853, trivial, a2852, trivial⟩

theorem a2855 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0071.g2855 ⟨trivial, trivial, trivial⟩

theorem a2856 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2856 ⟨trivial, a2855, trivial⟩

theorem a2857 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0071.g2857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2858 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0071.g2858 ⟨a2857, a2856, trivial, trivial, trivial⟩

theorem a2859 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0071.g2859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2860 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2860 ⟨trivial, a2859, trivial⟩

theorem a2861 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0071.g2861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2862 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0071.g2862 ⟨a2861, a2860, a2858, trivial⟩

theorem a2863 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2863 ⟨trivial, a2862, trivial⟩

theorem a2864 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0071.g2864 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2865 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0071.g2865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2866 : GoodAt (mkPar 11 5) tab11 [6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2866 ⟨trivial, a2865, trivial⟩

theorem a2867 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block0071.g2867 ⟨trivial, a2866, trivial, trivial, trivial, trivial, trivial, a2864, trivial⟩

theorem a2868 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0071.g2868 ⟨a2867, a2863, trivial, trivial, trivial, trivial, a2854, trivial⟩

theorem a2869 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0071.g2869 ⟨a2868, a2848, trivial, trivial, a2826, trivial⟩

theorem a2870 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0071.g2870 ⟨a2869, a2813, trivial⟩

theorem a2871 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0071.g2871 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2872 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0071.g2872 ⟨a2871, trivial, trivial⟩

theorem a2873 : GoodAt (mkPar 11 5) tab11 [1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2873 ⟨trivial, a2872, trivial⟩

theorem a2874 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0071.g2874 ⟨a2873, a2870, trivial⟩

theorem a2875 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0071.g2875 ⟨trivial, trivial, trivial⟩

theorem a2876 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0071.g2876 ⟨trivial, a2875, trivial⟩

theorem a2877 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0071.g2877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2878 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0071.g2878 ⟨a2877, a2876, trivial, trivial⟩

theorem a2879 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0071.g2879 ⟨a2878, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5

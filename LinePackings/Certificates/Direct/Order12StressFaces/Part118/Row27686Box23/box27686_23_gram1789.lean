module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1775_right.bind (run row27686Orientation.signs 21 0x527332a0213075a3a273537132a075a3a27363725371a031321043a775a3217376536372a072a3717031))).map Grid.toRows)
private def box27686_23_gram1789_run0 : Option (Grid 12) := box27686_23_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1789_run0_eq : (box27686_23_gram1775_right.bind (run row27686Orientation.signs 21 0x527332a0213075a3a273537132a075a3a27363725371a031321043a775a3217376536372a072a3717031)) = box27686_23_gram1789_run0 := by decide +kernel

private theorem box27686_23_gram1789_run : box27686_23_gram1775_right.bind (run row27686Orientation.signs 21 0x527332a0213075a3a273537132a075a3a27363725371a031321043a775a3217376536372a072a3717031) = box27686_23_gram1789_run0 :=
  box27686_23_gram1789_run0_eq

private def box27686_23_gram1789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1789_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1789_left : Option (Grid 12) := box27686_23_gram1789_leftRows.map Grid.ofRows
private theorem box27686_23_gram1789_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1789_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1789_left := by decide +kernel

private def box27686_23_gram1789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1789_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1789_right : Option (Grid 12) := box27686_23_gram1789_rightRows.map Grid.ofRows
private theorem box27686_23_gram1789_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1789_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1789_right := by decide +kernel

private def box27686_23_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1789_left.bind (run row27686Orientation.signs 20 0x762132a0a2732173765363525371403132a061a5a2735273a073a653a072635275a1a37143717031))).map Grid.toRows)
private def box27686_23_gram1790_run0 : Option (Grid 12) := box27686_23_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1790_run0_eq : (box27686_23_gram1789_left.bind (run row27686Orientation.signs 20 0x762132a0a2732173765363525371403132a061a5a2735273a073a653a072635275a1a37143717031)) = box27686_23_gram1790_run0 := by decide +kernel

private theorem box27686_23_gram1790_run : box27686_23_gram1789_left.bind (run row27686Orientation.signs 20 0x762132a0a2732173765363525371403132a061a5a2735273a073a653a072635275a1a37143717031) = box27686_23_gram1790_run0 :=
  box27686_23_gram1790_run0_eq

private def box27686_23_gram1790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1790_run0 0 0 1 10 (150421642104829) false).map Grid.toRows)
private def box27686_23_gram1790_left : Option (Grid 12) := box27686_23_gram1790_leftRows.map Grid.ofRows
private theorem box27686_23_gram1790_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1790_run0 0 0 1 10 (150421642104829) false = box27686_23_gram1790_left := by decide +kernel

private def box27686_23_gram1790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1790_run0 0 0 1 10 (150421642104829) true).map Grid.toRows)
private def box27686_23_gram1790_right : Option (Grid 12) := box27686_23_gram1790_rightRows.map Grid.ofRows
private theorem box27686_23_gram1790_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1790_run0 0 0 1 10 (150421642104829) true = box27686_23_gram1790_right := by decide +kernel

private def box27686_23_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1790_left.bind (run row27686Orientation.signs 3 0x617587a175a1))).map Grid.toRows)
private def box27686_23_gram1791_run0 : Option (Grid 12) := box27686_23_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1791_run0_eq : (box27686_23_gram1790_left.bind (run row27686Orientation.signs 3 0x617587a175a1)) = box27686_23_gram1791_run0 := by decide +kernel

private theorem box27686_23_gram1791_run : box27686_23_gram1790_left.bind (run row27686Orientation.signs 3 0x617587a175a1) = box27686_23_gram1791_run0 :=
  box27686_23_gram1791_run0_eq

private def box27686_23_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1791_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1791_left : Option (Grid 12) := box27686_23_gram1791_leftRows.map Grid.ofRows
private theorem box27686_23_gram1791_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1791_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1791_left := by decide +kernel

private def box27686_23_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1791_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1791_right : Option (Grid 12) := box27686_23_gram1791_rightRows.map Grid.ofRows
private theorem box27686_23_gram1791_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1791_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1791_right := by decide +kernel

private def box27686_23_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1791_left.bind (run row27686Orientation.signs 32 0x98a287a182a1862192a032a0a94021a761a587a390a3a273827381732173a37287a182a1a62132a0a94021a787a390a3a27381732173a073a372a273705132a087a3a273a0735073a37270515031403132a0a940a273a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1792_run0 : Option (Grid 12) := box27686_23_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1792_run0_eq : (box27686_23_gram1791_left.bind (run row27686Orientation.signs 32 0x98a287a182a1862192a032a0a94021a761a587a390a3a273827381732173a37287a182a1a62132a0a94021a787a390a3a27381732173a073a372a273705132a087a3a273a0735073a37270515031403132a0a940a273a07350739143a072a371537143717031)) = box27686_23_gram1792_run0 := by decide +kernel

private def box27686_23_gram1792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1792_run0.bind (run row27686Orientation.signs 19 0x98a287a182a1862192a032a0a94021a761a587a390a3a273827381732173a37287a182a1a621))).map Grid.toRows)
private def box27686_23_gram1792_run32 : Option (Grid 12) := box27686_23_gram1792_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1792_run32_eq : (box27686_23_gram1792_run0.bind (run row27686Orientation.signs 19 0x98a287a182a1862192a032a0a94021a761a587a390a3a273827381732173a37287a182a1a621)) = box27686_23_gram1792_run32 := by decide +kernel

private theorem box27686_23_gram1792_run : box27686_23_gram1791_left.bind (run row27686Orientation.signs 51 0x98a287a182a1862192a032a0a94021a761a587a390a3a273827381732173a37287a182a1a62132a0a94021a787a390a3a27381732173a073a372a273705132a087a3a273a0735073a37270515031403132a0a940a273a07350739143a072a371537143717031) = box27686_23_gram1792_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98a287a182a1862192a032a0a94021a761a587a390a3a273827381732173a37287a182a1a62132a0a94021a787a390a3a27381732173a073a372a273705132a087a3a273a0735073a37270515031403132a0a940a273a07350739143a072a371537143717031 box27686_23_gram1792_run0_eq (box27686_23_gram1792_run32_eq)

private def box27686_23_gram1792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1792_run32 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1792_left : Option (Grid 12) := box27686_23_gram1792_leftRows.map Grid.ofRows
private theorem box27686_23_gram1792_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1792_run32 0 0 1 7 (-43121131988642) false = box27686_23_gram1792_left := by decide +kernel

private def box27686_23_gram1792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1792_run32 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1792_right : Option (Grid 12) := box27686_23_gram1792_rightRows.map Grid.ofRows
private theorem box27686_23_gram1792_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1792_run32 0 0 1 7 (-43121131988642) true = box27686_23_gram1792_right := by decide +kernel

private def box27686_23_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1792_left.bind (run row27686Orientation.signs 27 0x81b6b17661a5b794b193b792b162a67197318621762186b9b39821a798b6b2966175a27381732173914375a19671a371437197317621))).map Grid.toRows)
private def box27686_23_gram1793_run0 : Option (Grid 12) := box27686_23_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1793_run0_eq : (box27686_23_gram1792_left.bind (run row27686Orientation.signs 27 0x81b6b17661a5b794b193b792b162a67197318621762186b9b39821a798b6b2966175a27381732173914375a19671a371437197317621)) = box27686_23_gram1793_run0 := by decide +kernel

private theorem box27686_23_gram1793_run : box27686_23_gram1792_left.bind (run row27686Orientation.signs 27 0x81b6b17661a5b794b193b792b162a67197318621762186b9b39821a798b6b2966175a27381732173914375a19671a371437197317621) = box27686_23_gram1793_run0 :=
  box27686_23_gram1793_run0_eq

def box27686_23_gram1793 : Tree 12 := .close 27 0x81b6b17661a5b794b193b792b162a67197318621762186b9b39821a798b6b2966175a27381732173914375a19671a371437197317621
private theorem box27686_23_gram1793_checked : box27686_23_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1792_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1793_run (by decide +kernel)

private def box27686_23_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1792_right.bind (run row27686Orientation.signs 32 0x81b6b176b7858675617587a385a375a3b1938573b792a372b162b781857192a032a0b39898b6b2966175b79487a3b1939143a072b1629671a37153714371973170317621))).map Grid.toRows)
private def box27686_23_gram1794_run0 : Option (Grid 12) := box27686_23_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1794_run0_eq : (box27686_23_gram1792_right.bind (run row27686Orientation.signs 32 0x81b6b176b7858675617587a385a375a3b1938573b792a372b162b781857192a032a0b39898b6b2966175b79487a3b1939143a072b1629671a37153714371973170317621)) = box27686_23_gram1794_run0 := by decide +kernel

private def box27686_23_gram1794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1794_run0.bind (run row27686Orientation.signs 2 0x81b6b176))).map Grid.toRows)
private def box27686_23_gram1794_run32 : Option (Grid 12) := box27686_23_gram1794_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1794_run32_eq : (box27686_23_gram1794_run0.bind (run row27686Orientation.signs 2 0x81b6b176)) = box27686_23_gram1794_run32 := by decide +kernel

private theorem box27686_23_gram1794_run : box27686_23_gram1792_right.bind (run row27686Orientation.signs 34 0x81b6b176b7858675617587a385a375a3b1938573b792a372b162b781857192a032a0b39898b6b2966175b79487a3b1939143a072b1629671a37153714371973170317621) = box27686_23_gram1794_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x81b6b176b7858675617587a385a375a3b1938573b792a372b162b781857192a032a0b39898b6b2966175b79487a3b1939143a072b1629671a37153714371973170317621 box27686_23_gram1794_run0_eq (box27686_23_gram1794_run32_eq)

def box27686_23_gram1794 : Tree 12 := .close 34 0x81b6b176b7858675617587a385a375a3b1938573b792a372b162b781857192a032a0b39898b6b2966175b79487a3b1939143a072b1629671a37153714371973170317621
private theorem box27686_23_gram1794_checked : box27686_23_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1792_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1794_run (by decide +kernel)

def box27686_23_gram1792 : Tree 12 := .split 51 0x98a287a182a1862192a032a0a94021a761a587a390a3a273827381732173a37287a182a1a62132a0a94021a787a390a3a27381732173a073a372a273705132a087a3a273a0735073a37270515031403132a0a940a273a07350739143a072a371537143717031 1 7 (-43121131988642) box27686_23_gram1793 box27686_23_gram1794
private theorem box27686_23_gram1792_checked : box27686_23_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1791_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1792_run box27686_23_gram1792_left_eq box27686_23_gram1792_right_eq box27686_23_gram1793_checked box27686_23_gram1794_checked

private def box27686_23_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1791_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617582a3a273827381732173a37282a196718671762132a0984084a781a721a7617587a390a380a3a2732173a073a3727051973150314031762132a0a940a2732173a073807350739143a372a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1795_run0 : Option (Grid 12) := box27686_23_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1795_run0_eq : (box27686_23_gram1791_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617582a3a273827381732173a37282a196718671762132a0984084a781a721a7617587a390a380a3a2732173a073a3727051973150314031762132a0a940a2732173a073807350739143a372a072a371537143717031)) = box27686_23_gram1795_run0 := by decide +kernel

private def box27686_23_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1795_run0.bind (run row27686Orientation.signs 16 0x862186b996b821a798b6617582a3a273827381732173a37282a1967186717621))).map Grid.toRows)
private def box27686_23_gram1795_run32 : Option (Grid 12) := box27686_23_gram1795_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1795_run32_eq : (box27686_23_gram1795_run0.bind (run row27686Orientation.signs 16 0x862186b996b821a798b6617582a3a273827381732173a37282a1967186717621)) = box27686_23_gram1795_run32 := by decide +kernel

private theorem box27686_23_gram1795_run : box27686_23_gram1791_right.bind (run row27686Orientation.signs 48 0x862186b996b821a798b6617582a3a273827381732173a37282a196718671762132a0984084a781a721a7617587a390a380a3a2732173a073a3727051973150314031762132a0a940a2732173a073807350739143a372a072a371537143717031) = box27686_23_gram1795_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862186b996b821a798b6617582a3a273827381732173a37282a196718671762132a0984084a781a721a7617587a390a380a3a2732173a073a3727051973150314031762132a0a940a2732173a073807350739143a372a072a371537143717031 box27686_23_gram1795_run0_eq (box27686_23_gram1795_run32_eq)

def box27686_23_gram1795 : Tree 12 := .close 48 0x862186b996b821a798b6617582a3a273827381732173a37282a196718671762132a0984084a781a721a7617587a390a380a3a2732173a073a3727051973150314031762132a0a940a2732173a073807350739143a372a072a371537143717031
private theorem box27686_23_gram1795_checked : box27686_23_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1791_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1795_run (by decide +kernel)

def box27686_23_gram1791 : Tree 12 := .split 3 0x617587a175a1 3 7 (60268909748020) box27686_23_gram1792 box27686_23_gram1795
private theorem box27686_23_gram1791_checked : box27686_23_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1790_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1791_run box27686_23_gram1791_left_eq box27686_23_gram1791_right_eq box27686_23_gram1792_checked box27686_23_gram1795_checked

private def box27686_23_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1790_right.bind (run row27686Orientation.signs 32 0x32b8b3a6b296ba86867587a396a385a392a382a38573a2738273a672a37287a182a15371a6217621a3216321a9402130321032a721a761a587a390a3a273a372a031a621a32132a0a9402130321032a721a76175a27375a1a371a031))).map Grid.toRows)
private def box27686_23_gram1796_run0 : Option (Grid 12) := box27686_23_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1796_run0_eq : (box27686_23_gram1790_right.bind (run row27686Orientation.signs 32 0x32b8b3a6b296ba86867587a396a385a392a382a38573a2738273a672a37287a182a15371a6217621a3216321a9402130321032a721a761a587a390a3a273a372a031a621a32132a0a9402130321032a721a76175a27375a1a371a031)) = box27686_23_gram1796_run0 := by decide +kernel

private def box27686_23_gram1796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1796_run0.bind (run row27686Orientation.signs 14 0x32b8b3a6b296ba86867587a396a385a392a382a38573a2738273a672))).map Grid.toRows)
private def box27686_23_gram1796_run32 : Option (Grid 12) := box27686_23_gram1796_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1796_run32_eq : (box27686_23_gram1796_run0.bind (run row27686Orientation.signs 14 0x32b8b3a6b296ba86867587a396a385a392a382a38573a2738273a672)) = box27686_23_gram1796_run32 := by decide +kernel

private theorem box27686_23_gram1796_run : box27686_23_gram1790_right.bind (run row27686Orientation.signs 46 0x32b8b3a6b296ba86867587a396a385a392a382a38573a2738273a672a37287a182a15371a6217621a3216321a9402130321032a721a761a587a390a3a273a372a031a621a32132a0a9402130321032a721a76175a27375a1a371a031) = box27686_23_gram1796_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x32b8b3a6b296ba86867587a396a385a392a382a38573a2738273a672a37287a182a15371a6217621a3216321a9402130321032a721a761a587a390a3a273a372a031a621a32132a0a9402130321032a721a76175a27375a1a371a031 box27686_23_gram1796_run0_eq (box27686_23_gram1796_run32_eq)

def box27686_23_gram1796 : Tree 12 := .close 46 0x32b8b3a6b296ba86867587a396a385a392a382a38573a2738273a672a37287a182a15371a6217621a3216321a9402130321032a721a761a587a390a3a273a372a031a621a32132a0a9402130321032a721a76175a27375a1a371a031
private theorem box27686_23_gram1796_checked : box27686_23_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1790_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1796_run (by decide +kernel)

def box27686_23_gram1790 : Tree 12 := .split 20 0x762132a0a2732173765363525371403132a061a5a2735273a073a653a072635275a1a37143717031 1 10 (150421642104829) box27686_23_gram1791 box27686_23_gram1796
private theorem box27686_23_gram1790_checked : box27686_23_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1789_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1790_run box27686_23_gram1790_left_eq box27686_23_gram1790_right_eq box27686_23_gram1791_checked box27686_23_gram1796_checked

private def box27686_23_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1789_right.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7617575a3a27321735043a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1797_run0 : Option (Grid 12) := box27686_23_gram1797_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1797_run0_eq : (box27686_23_gram1789_right.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7617575a3a27321735043a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031)) = box27686_23_gram1797_run0 := by decide +kernel

private def box27686_23_gram1797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1797_run0.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7))).map Grid.toRows)
private def box27686_23_gram1797_run32 : Option (Grid 12) := box27686_23_gram1797_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1797_run32_eq : (box27686_23_gram1797_run0.bind (run row27686Orientation.signs 32 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7)) = box27686_23_gram1797_run32 := by decide +kernel

private def box27686_23_gram1797_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1797_run32.bind (run row27686Orientation.signs 30 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a0515031))).map Grid.toRows)
private def box27686_23_gram1797_run64 : Option (Grid 12) := box27686_23_gram1797_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1797_run64_eq : (box27686_23_gram1797_run32.bind (run row27686Orientation.signs 30 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a0515031)) = box27686_23_gram1797_run64 := by decide +kernel

private theorem box27686_23_gram1797_run : box27686_23_gram1789_right.bind (run row27686Orientation.signs 94 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7617575a3a27321735043a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031) = box27686_23_gram1797_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7617575a3a27321735043a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031 box27686_23_gram1797_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7 box27686_23_gram1797_run32_eq (box27686_23_gram1797_run64_eq))

def box27686_23_gram1797 : Tree 12 := .close 94 0x63a996b898b698a2a6218621632192a032a0a940964086b996b821a798b66475617575a382a390a3a273827381732173a37287a182a18671a05150317621602132a0a9409840964084a781a721a76475617587a375a390a380a3a2732173a37287a164a1647153715341a0314031a6217621602132a0a94043a721a7617575a3a27321735043a37254a180a1a4715371a0314031762132a02130321043a721a761a5a17475a3a273a073a6537653a0726352a471a371537143717031
private theorem box27686_23_gram1797_checked : box27686_23_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1789_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1797_run (by decide +kernel)

def box27686_23_gram1789 : Tree 12 := .split 21 0x527332a0213075a3a273537132a075a3a27363725371a031321043a775a3217376536372a072a3717031 1 7 (-37428029159915) box27686_23_gram1790 box27686_23_gram1797
theorem box27686_23_gram1789_checked : box27686_23_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1775_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1789_run box27686_23_gram1789_left_eq box27686_23_gram1789_right_eq box27686_23_gram1790_checked box27686_23_gram1797_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

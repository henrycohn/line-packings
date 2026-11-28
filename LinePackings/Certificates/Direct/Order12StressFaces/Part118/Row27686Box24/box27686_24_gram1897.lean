module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1881_right.bind (run row27686Orientation.signs 19 0x527332a075a3a273537132a075a3a27363725371a03132a043a7a27376536372a072a3717031))).map Grid.toRows)
private def box27686_24_gram1897_run0 : Option (Grid 12) := box27686_24_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1897_run0_eq : (box27686_24_gram1881_right.bind (run row27686Orientation.signs 19 0x527332a075a3a273537132a075a3a27363725371a03132a043a7a27376536372a072a3717031)) = box27686_24_gram1897_run0 := by decide +kernel

private theorem box27686_24_gram1897_run : box27686_24_gram1881_right.bind (run row27686Orientation.signs 19 0x527332a075a3a273537132a075a3a27363725371a03132a043a7a27376536372a072a3717031) = box27686_24_gram1897_run0 :=
  box27686_24_gram1897_run0_eq

private def box27686_24_gram1897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1897_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1897_left : Option (Grid 12) := box27686_24_gram1897_leftRows.map Grid.ofRows
private theorem box27686_24_gram1897_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1897_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1897_left := by decide +kernel

private def box27686_24_gram1897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1897_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1897_right : Option (Grid 12) := box27686_24_gram1897_rightRows.map Grid.ofRows
private theorem box27686_24_gram1897_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1897_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1897_right := by decide +kernel

private def box27686_24_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1897_left.bind (run row27686Orientation.signs 15 0x762161a52173a65376536352403132a0a273a0739143a072a37143717031))).map Grid.toRows)
private def box27686_24_gram1898_run0 : Option (Grid 12) := box27686_24_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1898_run0_eq : (box27686_24_gram1897_left.bind (run row27686Orientation.signs 15 0x762161a52173a65376536352403132a0a273a0739143a072a37143717031)) = box27686_24_gram1898_run0 := by decide +kernel

private theorem box27686_24_gram1898_run : box27686_24_gram1897_left.bind (run row27686Orientation.signs 15 0x762161a52173a65376536352403132a0a273a0739143a072a37143717031) = box27686_24_gram1898_run0 :=
  box27686_24_gram1898_run0_eq

private def box27686_24_gram1898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1898_run0 0 0 1 10 (150619319047113) false).map Grid.toRows)
private def box27686_24_gram1898_left : Option (Grid 12) := box27686_24_gram1898_leftRows.map Grid.ofRows
private theorem box27686_24_gram1898_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1898_run0 0 0 1 10 (150619319047113) false = box27686_24_gram1898_left := by decide +kernel

private def box27686_24_gram1898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1898_run0 0 0 1 10 (150619319047113) true).map Grid.toRows)
private def box27686_24_gram1898_right : Option (Grid 12) := box27686_24_gram1898_rightRows.map Grid.ofRows
private theorem box27686_24_gram1898_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1898_run0 0 0 1 10 (150619319047113) true = box27686_24_gram1898_right := by decide +kernel

private def box27686_24_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1898_left.bind (run row27686Orientation.signs 11 0x32a06175a273a0517051503150735471537187a175a1))).map Grid.toRows)
private def box27686_24_gram1899_run0 : Option (Grid 12) := box27686_24_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1899_run0_eq : (box27686_24_gram1898_left.bind (run row27686Orientation.signs 11 0x32a06175a273a0517051503150735471537187a175a1)) = box27686_24_gram1899_run0 := by decide +kernel

private theorem box27686_24_gram1899_run : box27686_24_gram1898_left.bind (run row27686Orientation.signs 11 0x32a06175a273a0517051503150735471537187a175a1) = box27686_24_gram1899_run0 :=
  box27686_24_gram1899_run0_eq

private def box27686_24_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1899_run0 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1899_left : Option (Grid 12) := box27686_24_gram1899_leftRows.map Grid.ofRows
private theorem box27686_24_gram1899_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1899_run0 0 0 3 7 (60637848726196) false = box27686_24_gram1899_left := by decide +kernel

private def box27686_24_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1899_run0 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1899_right : Option (Grid 12) := box27686_24_gram1899_rightRows.map Grid.ofRows
private theorem box27686_24_gram1899_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1899_run0 0 0 3 7 (60637848726196) true = box27686_24_gram1899_right := by decide +kernel

private def box27686_24_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1899_left.bind (run row27686Orientation.signs 32 0x862161a587a38573827381732173a37287a182a1a62192a032a021a787a3a27381732173a073a372705132a087a3a273a0735073a372705132a0a273a0735073a372705132a0a940a273a0735073a3727051403132a09574a273a07350739143a072a3715371437197317031))).map Grid.toRows)
private def box27686_24_gram1900_run0 : Option (Grid 12) := box27686_24_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1900_run0_eq : (box27686_24_gram1899_left.bind (run row27686Orientation.signs 32 0x862161a587a38573827381732173a37287a182a1a62192a032a021a787a3a27381732173a073a372705132a087a3a273a0735073a372705132a0a273a0735073a372705132a0a940a273a0735073a3727051403132a09574a273a07350739143a072a3715371437197317031)) = box27686_24_gram1900_run0 := by decide +kernel

private def box27686_24_gram1900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1900_run0.bind (run row27686Orientation.signs 22 0x862161a587a38573827381732173a37287a182a1a62192a032a021a787a3a27381732173a073a372705132a0))).map Grid.toRows)
private def box27686_24_gram1900_run32 : Option (Grid 12) := box27686_24_gram1900_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1900_run32_eq : (box27686_24_gram1900_run0.bind (run row27686Orientation.signs 22 0x862161a587a38573827381732173a37287a182a1a62192a032a021a787a3a27381732173a073a372705132a0)) = box27686_24_gram1900_run32 := by decide +kernel

private theorem box27686_24_gram1900_run : box27686_24_gram1899_left.bind (run row27686Orientation.signs 54 0x862161a587a38573827381732173a37287a182a1a62192a032a021a787a3a27381732173a073a372705132a087a3a273a0735073a372705132a0a273a0735073a372705132a0a940a273a0735073a3727051403132a09574a273a07350739143a072a3715371437197317031) = box27686_24_gram1900_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x862161a587a38573827381732173a37287a182a1a62192a032a021a787a3a27381732173a073a372705132a087a3a273a0735073a372705132a0a273a0735073a372705132a0a940a273a0735073a3727051403132a09574a273a07350739143a072a3715371437197317031 box27686_24_gram1900_run0_eq (box27686_24_gram1900_run32_eq)

private def box27686_24_gram1900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1900_run32 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1900_left : Option (Grid 12) := box27686_24_gram1900_leftRows.map Grid.ofRows
private theorem box27686_24_gram1900_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1900_run32 0 0 1 7 (-43633568092963) false = box27686_24_gram1900_left := by decide +kernel

private def box27686_24_gram1900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1900_run32 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1900_right : Option (Grid 12) := box27686_24_gram1900_rightRows.map Grid.ofRows
private theorem box27686_24_gram1900_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1900_run32 0 0 1 7 (-43633568092963) true = box27686_24_gram1900_right := by decide +kernel

private def box27686_24_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1900_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b1938173b792b16287a1967197318621762198a092a0a94086b9b39821a798b6b296617587a3a27381732173a07380739853954391439043a07275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_24_gram1901_run0 : Option (Grid 12) := box27686_24_gram1901_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1901_run0_eq : (box27686_24_gram1900_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1766175b794b1938173b792b16287a1967197318621762198a092a0a94086b9b39821a798b6b296617587a3a27381732173a07380739853954391439043a07275a19671a4715471a371537143717051973170317621)) = box27686_24_gram1901_run0 := by decide +kernel

private def box27686_24_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1901_run0.bind (run row27686Orientation.signs 14 0x61b8b19898b6b1766175b794b1938173b792b16287a1967197318621))).map Grid.toRows)
private def box27686_24_gram1901_run32 : Option (Grid 12) := box27686_24_gram1901_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1901_run32_eq : (box27686_24_gram1901_run0.bind (run row27686Orientation.signs 14 0x61b8b19898b6b1766175b794b1938173b792b16287a1967197318621)) = box27686_24_gram1901_run32 := by decide +kernel

private theorem box27686_24_gram1901_run : box27686_24_gram1900_left.bind (run row27686Orientation.signs 46 0x61b8b19898b6b1766175b794b1938173b792b16287a1967197318621762198a092a0a94086b9b39821a798b6b296617587a3a27381732173a07380739853954391439043a07275a19671a4715471a371537143717051973170317621) = box27686_24_gram1901_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61b8b19898b6b1766175b794b1938173b792b16287a1967197318621762198a092a0a94086b9b39821a798b6b296617587a3a27381732173a07380739853954391439043a07275a19671a4715471a371537143717051973170317621 box27686_24_gram1901_run0_eq (box27686_24_gram1901_run32_eq)

def box27686_24_gram1901 : Tree 12 := .close 46 0x61b8b19898b6b1766175b794b1938173b792b16287a1967197318621762198a092a0a94086b9b39821a798b6b296617587a3a27381732173a07380739853954391439043a07275a19671a4715471a371537143717051973170317621
private theorem box27686_24_gram1901_checked : box27686_24_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1900_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1901_run (by decide +kernel)

private def box27686_24_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1900_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967197318621762198a086b982a721a798b663758173a07380739853954391439043a07287a175a19671a37153714371973170317621))).map Grid.toRows)
private def box27686_24_gram1902_run0 : Option (Grid 12) := box27686_24_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1902_run0_eq : (box27686_24_gram1900_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967197318621762198a086b982a721a798b663758173a07380739853954391439043a07287a175a19671a37153714371973170317621)) = box27686_24_gram1902_run0 := by decide +kernel

private theorem box27686_24_gram1902_run : box27686_24_gram1900_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967197318621762198a086b982a721a798b663758173a07380739853954391439043a07287a175a19671a37153714371973170317621) = box27686_24_gram1902_run0 :=
  box27686_24_gram1902_run0_eq

def box27686_24_gram1902 : Tree 12 := .close 31 0x63b996b8b39898b6967197318621762198a086b982a721a798b663758173a07380739853954391439043a07287a175a19671a37153714371973170317621
private theorem box27686_24_gram1902_checked : box27686_24_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1900_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1902_run (by decide +kernel)

def box27686_24_gram1900 : Tree 12 := .split 54 0x862161a587a38573827381732173a37287a182a1a62192a032a021a787a3a27381732173a073a372705132a087a3a273a0735073a372705132a0a273a0735073a372705132a0a940a273a0735073a3727051403132a09574a273a07350739143a072a3715371437197317031 1 7 (-43633568092963) box27686_24_gram1901 box27686_24_gram1902
private theorem box27686_24_gram1900_checked : box27686_24_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1899_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1900_run box27686_24_gram1900_left_eq box27686_24_gram1900_right_eq box27686_24_gram1901_checked box27686_24_gram1902_checked

private def box27686_24_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1899_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a37296718671762182a032a0984084a781a721a7617587a390a380a3a2732173a0738073a3727051973150314031762132a0a940a2732173a0739143a372a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1903_run0 : Option (Grid 12) := box27686_24_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1903_run0_eq : (box27686_24_gram1899_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a3a37296718671762182a032a0984084a781a721a7617587a390a380a3a2732173a0738073a3727051973150314031762132a0a940a2732173a0739143a372a072a371537143717031)) = box27686_24_gram1903_run0 := by decide +kernel

private def box27686_24_gram1903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1903_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b898b6617582a3a372967186717621))).map Grid.toRows)
private def box27686_24_gram1903_run32 : Option (Grid 12) := box27686_24_gram1903_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1903_run32_eq : (box27686_24_gram1903_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b898b6617582a3a372967186717621)) = box27686_24_gram1903_run32 := by decide +kernel

private theorem box27686_24_gram1903_run : box27686_24_gram1899_right.bind (run row27686Orientation.signs 44 0x81628132826186b996b898b6617582a3a37296718671762182a032a0984084a781a721a7617587a390a380a3a2732173a0738073a3727051973150314031762132a0a940a2732173a0739143a372a072a371537143717031) = box27686_24_gram1903_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81628132826186b996b898b6617582a3a37296718671762182a032a0984084a781a721a7617587a390a380a3a2732173a0738073a3727051973150314031762132a0a940a2732173a0739143a372a072a371537143717031 box27686_24_gram1903_run0_eq (box27686_24_gram1903_run32_eq)

def box27686_24_gram1903 : Tree 12 := .close 44 0x81628132826186b996b898b6617582a3a37296718671762182a032a0984084a781a721a7617587a390a380a3a2732173a0738073a3727051973150314031762132a0a940a2732173a0739143a372a072a371537143717031
private theorem box27686_24_gram1903_checked : box27686_24_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1899_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1903_run (by decide +kernel)

def box27686_24_gram1899 : Tree 12 := .split 11 0x32a06175a273a0517051503150735471537187a175a1 3 7 (60637848726196) box27686_24_gram1900 box27686_24_gram1903
private theorem box27686_24_gram1899_checked : box27686_24_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1898_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1899_run box27686_24_gram1899_left_eq box27686_24_gram1899_right_eq box27686_24_gram1900_checked box27686_24_gram1903_checked

private def box27686_24_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1898_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a672a3728671a6217621a3216321a94098402130321084a732a781a721a761a587a390a380a3a273a37287a1a031a621a32132a0a9402130321032a721a76175a27375a180a1a371a031))).map Grid.toRows)
private def box27686_24_gram1904_run0 : Option (Grid 12) := box27686_24_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1904_run0_eq : (box27686_24_gram1898_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a672a3728671a6217621a3216321a94098402130321084a732a781a721a761a587a390a380a3a273a37287a1a031a621a32132a0a9402130321032a721a76175a27375a180a1a371a031)) = box27686_24_gram1904_run0 := by decide +kernel

private def box27686_24_gram1904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1904_run0.bind (run row27686Orientation.signs 9 0x63a996b898b696a3a672a3728671a6217621))).map Grid.toRows)
private def box27686_24_gram1904_run32 : Option (Grid 12) := box27686_24_gram1904_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1904_run32_eq : (box27686_24_gram1904_run0.bind (run row27686Orientation.signs 9 0x63a996b898b696a3a672a3728671a6217621)) = box27686_24_gram1904_run32 := by decide +kernel

private theorem box27686_24_gram1904_run : box27686_24_gram1898_right.bind (run row27686Orientation.signs 41 0x63a996b898b696a3a672a3728671a6217621a3216321a94098402130321084a732a781a721a761a587a390a380a3a273a37287a1a031a621a32132a0a9402130321032a721a76175a27375a180a1a371a031) = box27686_24_gram1904_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63a996b898b696a3a672a3728671a6217621a3216321a94098402130321084a732a781a721a761a587a390a380a3a273a37287a1a031a621a32132a0a9402130321032a721a76175a27375a180a1a371a031 box27686_24_gram1904_run0_eq (box27686_24_gram1904_run32_eq)

def box27686_24_gram1904 : Tree 12 := .close 41 0x63a996b898b696a3a672a3728671a6217621a3216321a94098402130321084a732a781a721a761a587a390a380a3a273a37287a1a031a621a32132a0a9402130321032a721a76175a27375a180a1a371a031
private theorem box27686_24_gram1904_checked : box27686_24_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1898_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1904_run (by decide +kernel)

def box27686_24_gram1898 : Tree 12 := .split 15 0x762161a52173a65376536352403132a0a273a0739143a072a37143717031 1 10 (150619319047113) box27686_24_gram1899 box27686_24_gram1904
private theorem box27686_24_gram1898_checked : box27686_24_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1897_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1898_run box27686_24_gram1898_left_eq box27686_24_gram1898_right_eq box27686_24_gram1899_checked box27686_24_gram1904_checked

private def box27686_24_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1897_right.bind (run row27686Orientation.signs 32 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621762132a061756473a27321735043a37254a1a031762132a02130321043a721a761a5a17475a3a2732173a073a6537653a0726352a4715471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1905_run0 : Option (Grid 12) := box27686_24_gram1905_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1905_run0_eq : (box27686_24_gram1897_right.bind (run row27686Orientation.signs 32 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621762132a061756473a27321735043a37254a1a031762132a02130321043a721a761a5a17475a3a2732173a073a6537653a0726352a4715471a371537143717031)) = box27686_24_gram1905_run0 := by decide +kernel

private def box27686_24_gram1905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1905_run0.bind (run row27686Orientation.signs 32 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621))).map Grid.toRows)
private def box27686_24_gram1905_run32 : Option (Grid 12) := box27686_24_gram1905_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1905_run32_eq : (box27686_24_gram1905_run0.bind (run row27686Orientation.signs 32 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621)) = box27686_24_gram1905_run32 := by decide +kernel

private def box27686_24_gram1905_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1905_run32.bind (run row27686Orientation.signs 25 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a764756175))).map Grid.toRows)
private def box27686_24_gram1905_run64 : Option (Grid 12) := box27686_24_gram1905_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1905_run64_eq : (box27686_24_gram1905_run32.bind (run row27686Orientation.signs 25 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a764756175)) = box27686_24_gram1905_run64 := by decide +kernel

private theorem box27686_24_gram1905_run : box27686_24_gram1897_right.bind (run row27686Orientation.signs 89 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621762132a061756473a27321735043a37254a1a031762132a02130321043a721a761a5a17475a3a2732173a073a6537653a0726352a4715471a371537143717031) = box27686_24_gram1905_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621762132a061756473a27321735043a37254a1a031762132a02130321043a721a761a5a17475a3a2732173a073a6537653a0726352a4715471a371537143717031 box27686_24_gram1905_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621 box27686_24_gram1905_run32_eq (box27686_24_gram1905_run64_eq))

def box27686_24_gram1905 : Tree 12 := .close 89 0x862186b996b882a721a798b6617575a382a3a273217398a281a2a37287a182a15371862192a032a0a940964021a76475617575a382a390a3a273827381732173a37287a182a164715371a051503140317621602132a0a94043a721a7617587a375a3a2732173a37264a15341a0314031a621762132a061756473a27321735043a37254a1a031762132a02130321043a721a761a5a17475a3a2732173a073a6537653a0726352a4715471a371537143717031
private theorem box27686_24_gram1905_checked : box27686_24_gram1905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1897_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1905_run (by decide +kernel)

def box27686_24_gram1897 : Tree 12 := .split 19 0x527332a075a3a273537132a075a3a27363725371a03132a043a7a27376536372a072a3717031 1 7 (-37951765890128) box27686_24_gram1898 box27686_24_gram1905
theorem box27686_24_gram1897_checked : box27686_24_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1881_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1897_run box27686_24_gram1897_left_eq box27686_24_gram1897_right_eq box27686_24_gram1898_checked box27686_24_gram1905_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11982_7_start : Option (Grid 12) := box11982_7_startRows.map Grid.ofRows
private theorem box11982_7_start_eq : (some (angleStart row11982Pattern row11982Cuts (206373934487043, 206743370393976))) = box11982_7_start := by decide +kernel

private def box11982_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_start.bind (run row11982Orientation.signs 14 0x2130b276327692b5b263763232766072706276326032403132706130))).map Grid.toRows)
private def box11982_7_gram0_run0 : Option (Grid 12) := box11982_7_gram0_run0Rows.map Grid.ofRows
private theorem box11982_7_gram0_run0_eq : (box11982_7_start.bind (run row11982Orientation.signs 14 0x2130b276327692b5b263763232766072706276326032403132706130)) = box11982_7_gram0_run0 := by decide +kernel

private theorem box11982_7_gram0_run : box11982_7_start.bind (run row11982Orientation.signs 14 0x2130b276327692b5b263763232766072706276326032403132706130) = box11982_7_gram0_run0 :=
  box11982_7_gram0_run0_eq

private def box11982_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram0_run0 0 0 0 5 (113188284582429) false).map Grid.toRows)
private def box11982_7_gram0_left : Option (Grid 12) := box11982_7_gram0_leftRows.map Grid.ofRows
private theorem box11982_7_gram0_left_eq : splitChild? row11982Orientation.signs box11982_7_gram0_run0 0 0 0 5 (113188284582429) false = box11982_7_gram0_left := by decide +kernel

private def box11982_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram0_run0 0 0 0 5 (113188284582429) true).map Grid.toRows)
private def box11982_7_gram0_right : Option (Grid 12) := box11982_7_gram0_rightRows.map Grid.ofRows
private theorem box11982_7_gram0_right_eq : splitChild? row11982Orientation.signs box11982_7_gram0_run0 0 0 0 5 (113188284582429) true = box11982_7_gram0_right := by decide +kernel

private theorem box11982_7_gram1_run : box11982_7_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram0_left

private def box11982_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram0_left 0 0 3 5 (-128729686645062) false).map Grid.toRows)
private def box11982_7_gram1_left : Option (Grid 12) := box11982_7_gram1_leftRows.map Grid.ofRows
private theorem box11982_7_gram1_left_eq : splitChild? row11982Orientation.signs box11982_7_gram0_left 0 0 3 5 (-128729686645062) false = box11982_7_gram1_left := by decide +kernel

private def box11982_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram0_left 0 0 3 5 (-128729686645062) true).map Grid.toRows)
private def box11982_7_gram1_right : Option (Grid 12) := box11982_7_gram1_rightRows.map Grid.ofRows
private theorem box11982_7_gram1_right_eq : splitChild? row11982Orientation.signs box11982_7_gram0_left 0 0 3 5 (-128729686645062) true = box11982_7_gram1_right := by decide +kernel

private theorem box11982_7_gram2_run : box11982_7_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram1_left

private def box11982_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram1_left 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11982_7_gram2_left : Option (Grid 12) := box11982_7_gram2_leftRows.map Grid.ofRows
private theorem box11982_7_gram2_left_eq : splitChild? row11982Orientation.signs box11982_7_gram1_left 0 0 0 5 (67167443027604) false = box11982_7_gram2_left := by decide +kernel

private def box11982_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram1_left 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11982_7_gram2_right : Option (Grid 12) := box11982_7_gram2_rightRows.map Grid.ofRows
private theorem box11982_7_gram2_right_eq : splitChild? row11982Orientation.signs box11982_7_gram1_left 0 0 0 5 (67167443027604) true = box11982_7_gram2_right := by decide +kernel

private theorem box11982_7_gram3_run : box11982_7_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram2_left

private def box11982_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram2_left 0 0 3 5 (-167736528519519) false).map Grid.toRows)
private def box11982_7_gram3_left : Option (Grid 12) := box11982_7_gram3_leftRows.map Grid.ofRows
private theorem box11982_7_gram3_left_eq : splitChild? row11982Orientation.signs box11982_7_gram2_left 0 0 3 5 (-167736528519519) false = box11982_7_gram3_left := by decide +kernel

private def box11982_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram2_left 0 0 3 5 (-167736528519519) true).map Grid.toRows)
private def box11982_7_gram3_right : Option (Grid 12) := box11982_7_gram3_rightRows.map Grid.ofRows
private theorem box11982_7_gram3_right_eq : splitChild? row11982Orientation.signs box11982_7_gram2_left 0 0 3 5 (-167736528519519) true = box11982_7_gram3_right := by decide +kernel

private def box11982_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250))).map Grid.toRows)
private def box11982_7_gram4_run0 : Option (Grid 12) := box11982_7_gram4_run0Rows.map Grid.ofRows
private theorem box11982_7_gram4_run0_eq : (box11982_7_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250)) = box11982_7_gram4_run0 := by decide +kernel

private theorem box11982_7_gram4_run : box11982_7_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250) = box11982_7_gram4_run0 :=
  box11982_7_gram4_run0_eq

private def box11982_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram4_run0 0 0 0 5 (40793194044628) false).map Grid.toRows)
private def box11982_7_gram4_left : Option (Grid 12) := box11982_7_gram4_leftRows.map Grid.ofRows
private theorem box11982_7_gram4_left_eq : splitChild? row11982Orientation.signs box11982_7_gram4_run0 0 0 0 5 (40793194044628) false = box11982_7_gram4_left := by decide +kernel

private def box11982_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram4_run0 0 0 0 5 (40793194044628) true).map Grid.toRows)
private def box11982_7_gram4_right : Option (Grid 12) := box11982_7_gram4_rightRows.map Grid.ofRows
private theorem box11982_7_gram4_right_eq : splitChild? row11982Orientation.signs box11982_7_gram4_run0 0 0 0 5 (40793194044628) true = box11982_7_gram4_right := by decide +kernel

private def box11982_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram4_left.bind (run row11982Orientation.signs 22 0x40a1a075a154a18370838753a053a37554a1531051a4a154a183815051a4a1835132213096b5a37565323250))).map Grid.toRows)
private def box11982_7_gram5_run0 : Option (Grid 12) := box11982_7_gram5_run0Rows.map Grid.ofRows
private theorem box11982_7_gram5_run0_eq : (box11982_7_gram4_left.bind (run row11982Orientation.signs 22 0x40a1a075a154a18370838753a053a37554a1531051a4a154a183815051a4a1835132213096b5a37565323250)) = box11982_7_gram5_run0 := by decide +kernel

private theorem box11982_7_gram5_run : box11982_7_gram4_left.bind (run row11982Orientation.signs 22 0x40a1a075a154a18370838753a053a37554a1531051a4a154a183815051a4a1835132213096b5a37565323250) = box11982_7_gram5_run0 :=
  box11982_7_gram5_run0_eq

private def box11982_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram5_run0 0 0 3 5 (-184984749854747) false).map Grid.toRows)
private def box11982_7_gram5_left : Option (Grid 12) := box11982_7_gram5_leftRows.map Grid.ofRows
private theorem box11982_7_gram5_left_eq : splitChild? row11982Orientation.signs box11982_7_gram5_run0 0 0 3 5 (-184984749854747) false = box11982_7_gram5_left := by decide +kernel

private def box11982_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram5_run0 0 0 3 5 (-184984749854747) true).map Grid.toRows)
private def box11982_7_gram5_right : Option (Grid 12) := box11982_7_gram5_rightRows.map Grid.ofRows
private theorem box11982_7_gram5_right_eq : splitChild? row11982Orientation.signs box11982_7_gram5_run0 0 0 3 5 (-184984749854747) true = box11982_7_gram5_right := by decide +kernel

private def box11982_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram5_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_7_gram6_run0 : Option (Grid 12) := box11982_7_gram6_run0Rows.map Grid.ofRows
private theorem box11982_7_gram6_run0_eq : (box11982_7_gram5_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_7_gram6_run0 := by decide +kernel

private theorem box11982_7_gram6_run : box11982_7_gram5_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_7_gram6_run0 :=
  box11982_7_gram6_run0_eq

def box11982_7_gram6 : Tree 12 := .close 1 0x5130
private theorem box11982_7_gram6_checked : box11982_7_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram6_run (by decide +kernel)

private def box11982_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram5_right.bind (run row11982Orientation.signs 26 0x932193509286915454a19051904191a451a4a154a18340a154a0915021509085a875a3758275a075518370838273807387539041))).map Grid.toRows)
private def box11982_7_gram7_run0 : Option (Grid 12) := box11982_7_gram7_run0Rows.map Grid.ofRows
private theorem box11982_7_gram7_run0_eq : (box11982_7_gram5_right.bind (run row11982Orientation.signs 26 0x932193509286915454a19051904191a451a4a154a18340a154a0915021509085a875a3758275a075518370838273807387539041)) = box11982_7_gram7_run0 := by decide +kernel

private theorem box11982_7_gram7_run : box11982_7_gram5_right.bind (run row11982Orientation.signs 26 0x932193509286915454a19051904191a451a4a154a18340a154a0915021509085a875a3758275a075518370838273807387539041) = box11982_7_gram7_run0 :=
  box11982_7_gram7_run0_eq

def box11982_7_gram7 : Tree 12 := .close 26 0x932193509286915454a19051904191a451a4a154a18340a154a0915021509085a875a3758275a075518370838273807387539041
private theorem box11982_7_gram7_checked : box11982_7_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram7_run (by decide +kernel)

def box11982_7_gram5 : Tree 12 := .split 22 0x40a1a075a154a18370838753a053a37554a1531051a4a154a183815051a4a1835132213096b5a37565323250 3 5 (-184984749854747) box11982_7_gram6 box11982_7_gram7
private theorem box11982_7_gram5_checked : box11982_7_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram5_run box11982_7_gram5_left_eq box11982_7_gram5_right_eq box11982_7_gram6_checked box11982_7_gram7_checked

private def box11982_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram4_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_7_gram8_run0 : Option (Grid 12) := box11982_7_gram8_run0Rows.map Grid.ofRows
private theorem box11982_7_gram8_run0_eq : (box11982_7_gram4_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_7_gram8_run0 := by decide +kernel

private theorem box11982_7_gram8_run : box11982_7_gram4_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_7_gram8_run0 :=
  box11982_7_gram8_run0_eq

def box11982_7_gram8 : Tree 12 := .close 1 0x5130
private theorem box11982_7_gram8_checked : box11982_7_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram8_run (by decide +kernel)

def box11982_7_gram4 : Tree 12 := .split 5 0x81707083875370323250 0 5 (40793194044628) box11982_7_gram5 box11982_7_gram8
private theorem box11982_7_gram4_checked : box11982_7_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram4_run box11982_7_gram4_left_eq box11982_7_gram4_right_eq box11982_7_gram5_checked box11982_7_gram8_checked

private def box11982_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram3_right.bind (run row11982Orientation.signs 4 0x92b6968787a3a375))).map Grid.toRows)
private def box11982_7_gram9_run0 : Option (Grid 12) := box11982_7_gram9_run0Rows.map Grid.ofRows
private theorem box11982_7_gram9_run0_eq : (box11982_7_gram3_right.bind (run row11982Orientation.signs 4 0x92b6968787a3a375)) = box11982_7_gram9_run0 := by decide +kernel

private theorem box11982_7_gram9_run : box11982_7_gram3_right.bind (run row11982Orientation.signs 4 0x92b6968787a3a375) = box11982_7_gram9_run0 :=
  box11982_7_gram9_run0_eq

private def box11982_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram9_run0 0 0 0 5 (44157022250192) false).map Grid.toRows)
private def box11982_7_gram9_left : Option (Grid 12) := box11982_7_gram9_leftRows.map Grid.ofRows
private theorem box11982_7_gram9_left_eq : splitChild? row11982Orientation.signs box11982_7_gram9_run0 0 0 0 5 (44157022250192) false = box11982_7_gram9_left := by decide +kernel

private def box11982_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram9_run0 0 0 0 5 (44157022250192) true).map Grid.toRows)
private def box11982_7_gram9_right : Option (Grid 12) := box11982_7_gram9_rightRows.map Grid.ofRows
private theorem box11982_7_gram9_right_eq : splitChild? row11982Orientation.signs box11982_7_gram9_run0 0 0 0 5 (44157022250192) true = box11982_7_gram9_right := by decide +kernel

private def box11982_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram9_left.bind (run row11982Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11982_7_gram10_run0 : Option (Grid 12) := box11982_7_gram10_run0Rows.map Grid.ofRows
private theorem box11982_7_gram10_run0_eq : (box11982_7_gram9_left.bind (run row11982Orientation.signs 1 0x5120)) = box11982_7_gram10_run0 := by decide +kernel

private theorem box11982_7_gram10_run : box11982_7_gram9_left.bind (run row11982Orientation.signs 1 0x5120) = box11982_7_gram10_run0 :=
  box11982_7_gram10_run0_eq

private def box11982_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram10_run0 0 0 3 5 (-148233107582291) false).map Grid.toRows)
private def box11982_7_gram10_left : Option (Grid 12) := box11982_7_gram10_leftRows.map Grid.ofRows
private theorem box11982_7_gram10_left_eq : splitChild? row11982Orientation.signs box11982_7_gram10_run0 0 0 3 5 (-148233107582291) false = box11982_7_gram10_left := by decide +kernel

private def box11982_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram10_run0 0 0 3 5 (-148233107582291) true).map Grid.toRows)
private def box11982_7_gram10_right : Option (Grid 12) := box11982_7_gram10_rightRows.map Grid.ofRows
private theorem box11982_7_gram10_right_eq : splitChild? row11982Orientation.signs box11982_7_gram10_run0 0 0 3 5 (-148233107582291) true = box11982_7_gram10_right := by decide +kernel

private def box11982_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram10_left.bind (run row11982Orientation.signs 32 0x51a4a183815021502130321051a4a1838073a25351327032815021502130321051a4a1838073815021502130321051a4a1837032815021502130321051a4a1838150215051a4a1838150928651a4a1838172213054a89687a875a3758275827380738753703232505130))).map Grid.toRows)
private def box11982_7_gram11_run0 : Option (Grid 12) := box11982_7_gram11_run0Rows.map Grid.ofRows
private theorem box11982_7_gram11_run0_eq : (box11982_7_gram10_left.bind (run row11982Orientation.signs 32 0x51a4a183815021502130321051a4a1838073a25351327032815021502130321051a4a1838073815021502130321051a4a1837032815021502130321051a4a1838150215051a4a1838150928651a4a1838172213054a89687a875a3758275827380738753703232505130)) = box11982_7_gram11_run0 := by decide +kernel

private def box11982_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram11_run0.bind (run row11982Orientation.signs 21 0x51a4a183815021502130321051a4a1838073a25351327032815021502130321051a4a183807381502150))).map Grid.toRows)
private def box11982_7_gram11_run32 : Option (Grid 12) := box11982_7_gram11_run32Rows.map Grid.ofRows
private theorem box11982_7_gram11_run32_eq : (box11982_7_gram11_run0.bind (run row11982Orientation.signs 21 0x51a4a183815021502130321051a4a1838073a25351327032815021502130321051a4a183807381502150)) = box11982_7_gram11_run32 := by decide +kernel

private theorem box11982_7_gram11_run : box11982_7_gram10_left.bind (run row11982Orientation.signs 53 0x51a4a183815021502130321051a4a1838073a25351327032815021502130321051a4a1838073815021502130321051a4a1837032815021502130321051a4a1838150215051a4a1838150928651a4a1838172213054a89687a875a3758275827380738753703232505130) = box11982_7_gram11_run32 :=
  run_from_eq row11982Orientation.signs 32 21 0x51a4a183815021502130321051a4a1838073a25351327032815021502130321051a4a1838073815021502130321051a4a1837032815021502130321051a4a1838150215051a4a1838150928651a4a1838172213054a89687a875a3758275827380738753703232505130 box11982_7_gram11_run0_eq (box11982_7_gram11_run32_eq)

private def box11982_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram11_run32 0 0 0 5 (32651811861486) false).map Grid.toRows)
private def box11982_7_gram11_left : Option (Grid 12) := box11982_7_gram11_leftRows.map Grid.ofRows
private theorem box11982_7_gram11_left_eq : splitChild? row11982Orientation.signs box11982_7_gram11_run32 0 0 0 5 (32651811861486) false = box11982_7_gram11_left := by decide +kernel

private def box11982_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram11_run32 0 0 0 5 (32651811861486) true).map Grid.toRows)
private def box11982_7_gram11_right : Option (Grid 12) := box11982_7_gram11_rightRows.map Grid.ofRows
private theorem box11982_7_gram11_right_eq : splitChild? row11982Orientation.signs box11982_7_gram11_run32 0 0 0 5 (32651811861486) true = box11982_7_gram11_right := by decide +kernel

private def box11982_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram11_left.bind (run row11982Orientation.signs 32 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085a07561729152713261327032603240a17051215021306520512032106085a07591a451a4a154a1836172a0527032603270513250815021502130652051203210))).map Grid.toRows)
private def box11982_7_gram12_run0 : Option (Grid 12) := box11982_7_gram12_run0Rows.map Grid.ofRows
private theorem box11982_7_gram12_run0_eq : (box11982_7_gram11_left.bind (run row11982Orientation.signs 32 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085a07561729152713261327032603240a17051215021306520512032106085a07591a451a4a154a1836172a0527032603270513250815021502130652051203210)) = box11982_7_gram12_run0 := by decide +kernel

private def box11982_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram12_run0.bind (run row11982Orientation.signs 32 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085))).map Grid.toRows)
private def box11982_7_gram12_run32 : Option (Grid 12) := box11982_7_gram12_run32Rows.map Grid.ofRows
private theorem box11982_7_gram12_run32_eq : (box11982_7_gram12_run0.bind (run row11982Orientation.signs 32 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085)) = box11982_7_gram12_run32 := by decide +kernel

private def box11982_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram12_run32.bind (run row11982Orientation.signs 21 0x937297429342743242a14361a251925172519580928097606450a2504250213051203210649861989286))).map Grid.toRows)
private def box11982_7_gram12_run64 : Option (Grid 12) := box11982_7_gram12_run64Rows.map Grid.ofRows
private theorem box11982_7_gram12_run64_eq : (box11982_7_gram12_run32.bind (run row11982Orientation.signs 21 0x937297429342743242a14361a251925172519580928097606450a2504250213051203210649861989286)) = box11982_7_gram12_run64 := by decide +kernel

private theorem box11982_7_gram12_run : box11982_7_gram11_left.bind (run row11982Orientation.signs 85 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085a07561729152713261327032603240a17051215021306520512032106085a07591a451a4a154a1836172a0527032603270513250815021502130652051203210) = box11982_7_gram12_run64 :=
  run_from_eq row11982Orientation.signs 32 53 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085a07561729152713261327032603240a17051215021306520512032106085a07591a451a4a154a1836172a0527032603270513250815021502130652051203210 box11982_7_gram12_run0_eq (run_from_eq row11982Orientation.signs 32 21 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085 box11982_7_gram12_run32_eq (box11982_7_gram12_run64_eq))

def box11982_7_gram12 : Tree 12 := .close 85 0x937297429342743242a14361a251925172519580928097606450a250425021305120321064986198928674a590856085a075a15484a3807364527632713261327032603265719651425190517051405190418231432154a0425081502130652051204310421032106085a07561729152713261327032603240a17051215021306520512032106085a07591a451a4a154a1836172a0527032603270513250815021502130652051203210
private theorem box11982_7_gram12_checked : box11982_7_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram12_run (by decide +kernel)

private def box11982_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram11_right.bind (run row11982Orientation.signs 27 0x932121303210219591a4a952925192319350213032109051904121303210915240a12150213091a451a4a183a083a053325081505130))).map Grid.toRows)
private def box11982_7_gram13_run0 : Option (Grid 12) := box11982_7_gram13_run0Rows.map Grid.ofRows
private theorem box11982_7_gram13_run0_eq : (box11982_7_gram11_right.bind (run row11982Orientation.signs 27 0x932121303210219591a4a952925192319350213032109051904121303210915240a12150213091a451a4a183a083a053325081505130)) = box11982_7_gram13_run0 := by decide +kernel

private theorem box11982_7_gram13_run : box11982_7_gram11_right.bind (run row11982Orientation.signs 27 0x932121303210219591a4a952925192319350213032109051904121303210915240a12150213091a451a4a183a083a053325081505130) = box11982_7_gram13_run0 :=
  box11982_7_gram13_run0_eq

def box11982_7_gram13 : Tree 12 := .close 27 0x932121303210219591a4a952925192319350213032109051904121303210915240a12150213091a451a4a183a083a053325081505130
private theorem box11982_7_gram13_checked : box11982_7_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram13_run (by decide +kernel)

def box11982_7_gram11 : Tree 12 := .split 53 0x51a4a183815021502130321051a4a1838073a25351327032815021502130321051a4a1838073815021502130321051a4a1837032815021502130321051a4a1838150215051a4a1838150928651a4a1838172213054a89687a875a3758275827380738753703232505130 0 5 (32651811861486) box11982_7_gram12 box11982_7_gram13
private theorem box11982_7_gram11_checked : box11982_7_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram11_run box11982_7_gram11_left_eq box11982_7_gram11_right_eq box11982_7_gram12_checked box11982_7_gram13_checked

private def box11982_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram10_right.bind (run row11982Orientation.signs 32 0xa194a183a953815351929372915292519231972191a4a1838172915292717230213032109286817591a4a1837053915281502150513096878276a98597857085a875a37593755183827381738753))).map Grid.toRows)
private def box11982_7_gram14_run0 : Option (Grid 12) := box11982_7_gram14_run0Rows.map Grid.ofRows
private theorem box11982_7_gram14_run0_eq : (box11982_7_gram10_right.bind (run row11982Orientation.signs 32 0xa194a183a953815351929372915292519231972191a4a1838172915292717230213032109286817591a4a1837053915281502150513096878276a98597857085a875a37593755183827381738753)) = box11982_7_gram14_run0 := by decide +kernel

private def box11982_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram14_run0.bind (run row11982Orientation.signs 7 0xa194a183a9538153519293729152))).map Grid.toRows)
private def box11982_7_gram14_run32 : Option (Grid 12) := box11982_7_gram14_run32Rows.map Grid.ofRows
private theorem box11982_7_gram14_run32_eq : (box11982_7_gram14_run0.bind (run row11982Orientation.signs 7 0xa194a183a9538153519293729152)) = box11982_7_gram14_run32 := by decide +kernel

private theorem box11982_7_gram14_run : box11982_7_gram10_right.bind (run row11982Orientation.signs 39 0xa194a183a953815351929372915292519231972191a4a1838172915292717230213032109286817591a4a1837053915281502150513096878276a98597857085a875a37593755183827381738753) = box11982_7_gram14_run32 :=
  run_from_eq row11982Orientation.signs 32 7 0xa194a183a953815351929372915292519231972191a4a1838172915292717230213032109286817591a4a1837053915281502150513096878276a98597857085a875a37593755183827381738753 box11982_7_gram14_run0_eq (box11982_7_gram14_run32_eq)

def box11982_7_gram14 : Tree 12 := .close 39 0xa194a183a953815351929372915292519231972191a4a1838172915292717230213032109286817591a4a1837053915281502150513096878276a98597857085a875a37593755183827381738753
private theorem box11982_7_gram14_checked : box11982_7_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram14_run (by decide +kernel)

def box11982_7_gram10 : Tree 12 := .split 1 0x5120 3 5 (-148233107582291) box11982_7_gram11 box11982_7_gram14
private theorem box11982_7_gram10_checked : box11982_7_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram10_run box11982_7_gram10_left_eq box11982_7_gram10_right_eq box11982_7_gram11_checked box11982_7_gram14_checked

private theorem box11982_7_gram15_run : box11982_7_gram9_right.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram9_right :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram9_right

private def box11982_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram9_right 0 0 3 5 (-148233107582291) false).map Grid.toRows)
private def box11982_7_gram15_left : Option (Grid 12) := box11982_7_gram15_leftRows.map Grid.ofRows
private theorem box11982_7_gram15_left_eq : splitChild? row11982Orientation.signs box11982_7_gram9_right 0 0 3 5 (-148233107582291) false = box11982_7_gram15_left := by decide +kernel

private def box11982_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram9_right 0 0 3 5 (-148233107582291) true).map Grid.toRows)
private def box11982_7_gram15_right : Option (Grid 12) := box11982_7_gram15_rightRows.map Grid.ofRows
private theorem box11982_7_gram15_right_eq : splitChild? row11982Orientation.signs box11982_7_gram9_right 0 0 3 5 (-148233107582291) true = box11982_7_gram15_right := by decide +kernel

private def box11982_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram15_left.bind (run row11982Orientation.signs 32 0xa194a963a65296529152925192316590958096509350605265719051904161989152613240a12150928691a451a4a183a083a673a253a053607281706170613096879085a875a375827570838273807387537053653232505130))).map Grid.toRows)
private def box11982_7_gram16_run0 : Option (Grid 12) := box11982_7_gram16_run0Rows.map Grid.ofRows
private theorem box11982_7_gram16_run0_eq : (box11982_7_gram15_left.bind (run row11982Orientation.signs 32 0xa194a963a65296529152925192316590958096509350605265719051904161989152613240a12150928691a451a4a183a083a673a253a053607281706170613096879085a875a375827570838273807387537053653232505130)) = box11982_7_gram16_run0 := by decide +kernel

private def box11982_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram16_run0.bind (run row11982Orientation.signs 13 0xa194a963a6529652915292519231659095809650935060526571))).map Grid.toRows)
private def box11982_7_gram16_run32 : Option (Grid 12) := box11982_7_gram16_run32Rows.map Grid.ofRows
private theorem box11982_7_gram16_run32_eq : (box11982_7_gram16_run0.bind (run row11982Orientation.signs 13 0xa194a963a6529652915292519231659095809650935060526571)) = box11982_7_gram16_run32 := by decide +kernel

private theorem box11982_7_gram16_run : box11982_7_gram15_left.bind (run row11982Orientation.signs 45 0xa194a963a65296529152925192316590958096509350605265719051904161989152613240a12150928691a451a4a183a083a673a253a053607281706170613096879085a875a375827570838273807387537053653232505130) = box11982_7_gram16_run32 :=
  run_from_eq row11982Orientation.signs 32 13 0xa194a963a65296529152925192316590958096509350605265719051904161989152613240a12150928691a451a4a183a083a673a253a053607281706170613096879085a875a375827570838273807387537053653232505130 box11982_7_gram16_run0_eq (box11982_7_gram16_run32_eq)

def box11982_7_gram16 : Tree 12 := .close 45 0xa194a963a65296529152925192316590958096509350605265719051904161989152613240a12150928691a451a4a183a083a673a253a053607281706170613096879085a875a375827570838273807387537053653232505130
private theorem box11982_7_gram16_checked : box11982_7_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram16_run (by decide +kernel)

private def box11982_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram15_right.bind (run row11982Orientation.signs 10 0x518381709687a98597857085a875a37582738753))).map Grid.toRows)
private def box11982_7_gram17_run0 : Option (Grid 12) := box11982_7_gram17_run0Rows.map Grid.ofRows
private theorem box11982_7_gram17_run0_eq : (box11982_7_gram15_right.bind (run row11982Orientation.signs 10 0x518381709687a98597857085a875a37582738753)) = box11982_7_gram17_run0 := by decide +kernel

private theorem box11982_7_gram17_run : box11982_7_gram15_right.bind (run row11982Orientation.signs 10 0x518381709687a98597857085a875a37582738753) = box11982_7_gram17_run0 :=
  box11982_7_gram17_run0_eq

private def box11982_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram17_run0 0 0 0 5 (55662232638898) false).map Grid.toRows)
private def box11982_7_gram17_left : Option (Grid 12) := box11982_7_gram17_leftRows.map Grid.ofRows
private theorem box11982_7_gram17_left_eq : splitChild? row11982Orientation.signs box11982_7_gram17_run0 0 0 0 5 (55662232638898) false = box11982_7_gram17_left := by decide +kernel

private def box11982_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram17_run0 0 0 0 5 (55662232638898) true).map Grid.toRows)
private def box11982_7_gram17_right : Option (Grid 12) := box11982_7_gram17_rightRows.map Grid.ofRows
private theorem box11982_7_gram17_right_eq : splitChild? row11982Orientation.signs box11982_7_gram17_run0 0 0 0 5 (55662232638898) true = box11982_7_gram17_right := by decide +kernel

private def box11982_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram17_left.bind (run row11982Orientation.signs 32 0x9286827691a451a4a1837632904191508150321091a451a4a183815021502130321051a4a18390418150215091a451a4a183815051a4a18381509085518381505130))).map Grid.toRows)
private def box11982_7_gram18_run0 : Option (Grid 12) := box11982_7_gram18_run0Rows.map Grid.ofRows
private theorem box11982_7_gram18_run0_eq : (box11982_7_gram17_left.bind (run row11982Orientation.signs 32 0x9286827691a451a4a1837632904191508150321091a451a4a183815021502130321051a4a18390418150215091a451a4a183815051a4a18381509085518381505130)) = box11982_7_gram18_run0 := by decide +kernel

private def box11982_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram18_run0.bind (run row11982Orientation.signs 1 0x9286))).map Grid.toRows)
private def box11982_7_gram18_run32 : Option (Grid 12) := box11982_7_gram18_run32Rows.map Grid.ofRows
private theorem box11982_7_gram18_run32_eq : (box11982_7_gram18_run0.bind (run row11982Orientation.signs 1 0x9286)) = box11982_7_gram18_run32 := by decide +kernel

private theorem box11982_7_gram18_run : box11982_7_gram17_left.bind (run row11982Orientation.signs 33 0x9286827691a451a4a1837632904191508150321091a451a4a183815021502130321051a4a18390418150215091a451a4a183815051a4a18381509085518381505130) = box11982_7_gram18_run32 :=
  run_from_eq row11982Orientation.signs 32 1 0x9286827691a451a4a1837632904191508150321091a451a4a183815021502130321051a4a18390418150215091a451a4a183815051a4a18381509085518381505130 box11982_7_gram18_run0_eq (box11982_7_gram18_run32_eq)

private def box11982_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram18_run32 0 0 3 5 (-138481397113677) false).map Grid.toRows)
private def box11982_7_gram18_left : Option (Grid 12) := box11982_7_gram18_leftRows.map Grid.ofRows
private theorem box11982_7_gram18_left_eq : splitChild? row11982Orientation.signs box11982_7_gram18_run32 0 0 3 5 (-138481397113677) false = box11982_7_gram18_left := by decide +kernel

private def box11982_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram18_run32 0 0 3 5 (-138481397113677) true).map Grid.toRows)
private def box11982_7_gram18_right : Option (Grid 12) := box11982_7_gram18_rightRows.map Grid.ofRows
private theorem box11982_7_gram18_right_eq : splitChild? row11982Orientation.signs box11982_7_gram18_run32 0 0 3 5 (-138481397113677) true = box11982_7_gram18_right := by decide +kernel

private def box11982_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram18_left.bind (run row11982Orientation.signs 20 0x9231935021303210928621959385827591a451a4a183827387538153927190519150815021505130))).map Grid.toRows)
private def box11982_7_gram19_run0 : Option (Grid 12) := box11982_7_gram19_run0Rows.map Grid.ofRows
private theorem box11982_7_gram19_run0_eq : (box11982_7_gram18_left.bind (run row11982Orientation.signs 20 0x9231935021303210928621959385827591a451a4a183827387538153927190519150815021505130)) = box11982_7_gram19_run0 := by decide +kernel

private theorem box11982_7_gram19_run : box11982_7_gram18_left.bind (run row11982Orientation.signs 20 0x9231935021303210928621959385827591a451a4a183827387538153927190519150815021505130) = box11982_7_gram19_run0 :=
  box11982_7_gram19_run0_eq

def box11982_7_gram19 : Tree 12 := .close 20 0x9231935021303210928621959385827591a451a4a183827387538153927190519150815021505130
private theorem box11982_7_gram19_checked : box11982_7_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram19_run (by decide +kernel)

private def box11982_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram18_right.bind (run row11982Orientation.signs 16 0x9321935021303210928682762195938591a4a183875381539271905181505130))).map Grid.toRows)
private def box11982_7_gram20_run0 : Option (Grid 12) := box11982_7_gram20_run0Rows.map Grid.ofRows
private theorem box11982_7_gram20_run0_eq : (box11982_7_gram18_right.bind (run row11982Orientation.signs 16 0x9321935021303210928682762195938591a4a183875381539271905181505130)) = box11982_7_gram20_run0 := by decide +kernel

private theorem box11982_7_gram20_run : box11982_7_gram18_right.bind (run row11982Orientation.signs 16 0x9321935021303210928682762195938591a4a183875381539271905181505130) = box11982_7_gram20_run0 :=
  box11982_7_gram20_run0_eq

def box11982_7_gram20 : Tree 12 := .close 16 0x9321935021303210928682762195938591a4a183875381539271905181505130
private theorem box11982_7_gram20_checked : box11982_7_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram20_run (by decide +kernel)

def box11982_7_gram18 : Tree 12 := .split 33 0x9286827691a451a4a1837632904191508150321091a451a4a183815021502130321051a4a18390418150215091a451a4a183815051a4a18381509085518381505130 3 5 (-138481397113677) box11982_7_gram19 box11982_7_gram20
private theorem box11982_7_gram18_checked : box11982_7_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram18_run box11982_7_gram18_left_eq box11982_7_gram18_right_eq box11982_7_gram19_checked box11982_7_gram20_checked

private def box11982_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram17_right.bind (run row11982Orientation.signs 17 0x9052925190519231903191529271215092868276908591a451a4a183325081505130))).map Grid.toRows)
private def box11982_7_gram21_run0 : Option (Grid 12) := box11982_7_gram21_run0Rows.map Grid.ofRows
private theorem box11982_7_gram21_run0_eq : (box11982_7_gram17_right.bind (run row11982Orientation.signs 17 0x9052925190519231903191529271215092868276908591a451a4a183325081505130)) = box11982_7_gram21_run0 := by decide +kernel

private theorem box11982_7_gram21_run : box11982_7_gram17_right.bind (run row11982Orientation.signs 17 0x9052925190519231903191529271215092868276908591a451a4a183325081505130) = box11982_7_gram21_run0 :=
  box11982_7_gram21_run0_eq

def box11982_7_gram21 : Tree 12 := .close 17 0x9052925190519231903191529271215092868276908591a451a4a183325081505130
private theorem box11982_7_gram21_checked : box11982_7_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram21_run (by decide +kernel)

def box11982_7_gram17 : Tree 12 := .split 10 0x518381709687a98597857085a875a37582738753 0 5 (55662232638898) box11982_7_gram18 box11982_7_gram21
private theorem box11982_7_gram17_checked : box11982_7_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram17_run box11982_7_gram17_left_eq box11982_7_gram17_right_eq box11982_7_gram18_checked box11982_7_gram21_checked

def box11982_7_gram15 : Tree 12 := .split 0 0x0 3 5 (-148233107582291) box11982_7_gram16 box11982_7_gram17
private theorem box11982_7_gram15_checked : box11982_7_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram15_run box11982_7_gram15_left_eq box11982_7_gram15_right_eq box11982_7_gram16_checked box11982_7_gram17_checked

def box11982_7_gram9 : Tree 12 := .split 4 0x92b6968787a3a375 0 5 (44157022250192) box11982_7_gram10 box11982_7_gram15
private theorem box11982_7_gram9_checked : box11982_7_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram9_run box11982_7_gram9_left_eq box11982_7_gram9_right_eq box11982_7_gram10_checked box11982_7_gram15_checked

def box11982_7_gram3 : Tree 12 := .split 0 0x0 3 5 (-167736528519519) box11982_7_gram4 box11982_7_gram9
private theorem box11982_7_gram3_checked : box11982_7_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram3_run box11982_7_gram3_left_eq box11982_7_gram3_right_eq box11982_7_gram4_checked box11982_7_gram9_checked

private theorem box11982_7_gram22_run : box11982_7_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram2_right

private def box11982_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram2_right 0 0 3 5 (-160193651222313) false).map Grid.toRows)
private def box11982_7_gram22_left : Option (Grid 12) := box11982_7_gram22_leftRows.map Grid.ofRows
private theorem box11982_7_gram22_left_eq : splitChild? row11982Orientation.signs box11982_7_gram2_right 0 0 3 5 (-160193651222313) false = box11982_7_gram22_left := by decide +kernel

private def box11982_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram2_right 0 0 3 5 (-160193651222313) true).map Grid.toRows)
private def box11982_7_gram22_right : Option (Grid 12) := box11982_7_gram22_rightRows.map Grid.ofRows
private theorem box11982_7_gram22_right_eq : splitChild? row11982Orientation.signs box11982_7_gram2_right 0 0 3 5 (-160193651222313) true = box11982_7_gram22_right := by decide +kernel

private def box11982_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram22_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_7_gram23_run0 : Option (Grid 12) := box11982_7_gram23_run0Rows.map Grid.ofRows
private theorem box11982_7_gram23_run0_eq : (box11982_7_gram22_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_7_gram23_run0 := by decide +kernel

private theorem box11982_7_gram23_run : box11982_7_gram22_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_7_gram23_run0 :=
  box11982_7_gram23_run0_eq

def box11982_7_gram23 : Tree 12 := .close 1 0x5130
private theorem box11982_7_gram23_checked : box11982_7_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram23_run (by decide +kernel)

private def box11982_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram22_right.bind (run row11982Orientation.signs 6 0x607281709687708387537053))).map Grid.toRows)
private def box11982_7_gram24_run0 : Option (Grid 12) := box11982_7_gram24_run0Rows.map Grid.ofRows
private theorem box11982_7_gram24_run0_eq : (box11982_7_gram22_right.bind (run row11982Orientation.signs 6 0x607281709687708387537053)) = box11982_7_gram24_run0 := by decide +kernel

private theorem box11982_7_gram24_run : box11982_7_gram22_right.bind (run row11982Orientation.signs 6 0x607281709687708387537053) = box11982_7_gram24_run0 :=
  box11982_7_gram24_run0_eq

private def box11982_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram24_run0 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box11982_7_gram24_left : Option (Grid 12) := box11982_7_gram24_leftRows.map Grid.ofRows
private theorem box11982_7_gram24_left_eq : splitChild? row11982Orientation.signs box11982_7_gram24_run0 0 0 0 5 (90177863805016) false = box11982_7_gram24_left := by decide +kernel

private def box11982_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram24_run0 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box11982_7_gram24_right : Option (Grid 12) := box11982_7_gram24_rightRows.map Grid.ofRows
private theorem box11982_7_gram24_right_eq : splitChild? row11982Orientation.signs box11982_7_gram24_run0 0 0 0 5 (90177863805016) true = box11982_7_gram24_right := by decide +kernel

private def box11982_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram24_left.bind (run row11982Orientation.signs 6 0x92b660527632653232505130))).map Grid.toRows)
private def box11982_7_gram25_run0 : Option (Grid 12) := box11982_7_gram25_run0Rows.map Grid.ofRows
private theorem box11982_7_gram25_run0_eq : (box11982_7_gram24_left.bind (run row11982Orientation.signs 6 0x92b660527632653232505130)) = box11982_7_gram25_run0 := by decide +kernel

private theorem box11982_7_gram25_run : box11982_7_gram24_left.bind (run row11982Orientation.signs 6 0x92b660527632653232505130) = box11982_7_gram25_run0 :=
  box11982_7_gram25_run0_eq

private def box11982_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram25_run0 0 0 3 5 (-144461668933688) false).map Grid.toRows)
private def box11982_7_gram25_left : Option (Grid 12) := box11982_7_gram25_leftRows.map Grid.ofRows
private theorem box11982_7_gram25_left_eq : splitChild? row11982Orientation.signs box11982_7_gram25_run0 0 0 3 5 (-144461668933688) false = box11982_7_gram25_left := by decide +kernel

private def box11982_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram25_run0 0 0 3 5 (-144461668933688) true).map Grid.toRows)
private def box11982_7_gram25_right : Option (Grid 12) := box11982_7_gram25_rightRows.map Grid.ofRows
private theorem box11982_7_gram25_right_eq : splitChild? row11982Orientation.signs box11982_7_gram25_run0 0 0 3 5 (-144461668933688) true = box11982_7_gram25_right := by decide +kernel

private def box11982_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram25_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_7_gram26_run0 : Option (Grid 12) := box11982_7_gram26_run0Rows.map Grid.ofRows
private theorem box11982_7_gram26_run0_eq : (box11982_7_gram25_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_7_gram26_run0 := by decide +kernel

private theorem box11982_7_gram26_run : box11982_7_gram25_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_7_gram26_run0 :=
  box11982_7_gram26_run0_eq

def box11982_7_gram26 : Tree 12 := .close 1 0x5130
private theorem box11982_7_gram26_checked : box11982_7_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram26_run (by decide +kernel)

private def box11982_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram25_right.bind (run row11982Orientation.signs 22 0x61986197817591a451a4a183718391726170215081309687a9859785a875a375718351837083807387537053))).map Grid.toRows)
private def box11982_7_gram27_run0 : Option (Grid 12) := box11982_7_gram27_run0Rows.map Grid.ofRows
private theorem box11982_7_gram27_run0_eq : (box11982_7_gram25_right.bind (run row11982Orientation.signs 22 0x61986197817591a451a4a183718391726170215081309687a9859785a875a375718351837083807387537053)) = box11982_7_gram27_run0 := by decide +kernel

private theorem box11982_7_gram27_run : box11982_7_gram25_right.bind (run row11982Orientation.signs 22 0x61986197817591a451a4a183718391726170215081309687a9859785a875a375718351837083807387537053) = box11982_7_gram27_run0 :=
  box11982_7_gram27_run0_eq

def box11982_7_gram27 : Tree 12 := .close 22 0x61986197817591a451a4a183718391726170215081309687a9859785a875a375718351837083807387537053
private theorem box11982_7_gram27_checked : box11982_7_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram27_run (by decide +kernel)

def box11982_7_gram25 : Tree 12 := .split 6 0x92b660527632653232505130 3 5 (-144461668933688) box11982_7_gram26 box11982_7_gram27
private theorem box11982_7_gram25_checked : box11982_7_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram25_run box11982_7_gram25_left_eq box11982_7_gram25_right_eq box11982_7_gram26_checked box11982_7_gram27_checked

private def box11982_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram24_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_7_gram28_run0 : Option (Grid 12) := box11982_7_gram28_run0Rows.map Grid.ofRows
private theorem box11982_7_gram28_run0_eq : (box11982_7_gram24_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_7_gram28_run0 := by decide +kernel

private theorem box11982_7_gram28_run : box11982_7_gram24_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_7_gram28_run0 :=
  box11982_7_gram28_run0_eq

def box11982_7_gram28 : Tree 12 := .close 1 0x5130
private theorem box11982_7_gram28_checked : box11982_7_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram28_run (by decide +kernel)

def box11982_7_gram24 : Tree 12 := .split 6 0x607281709687708387537053 0 5 (90177863805016) box11982_7_gram25 box11982_7_gram28
private theorem box11982_7_gram24_checked : box11982_7_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram24_run box11982_7_gram24_left_eq box11982_7_gram24_right_eq box11982_7_gram25_checked box11982_7_gram28_checked

def box11982_7_gram22 : Tree 12 := .split 0 0x0 3 5 (-160193651222313) box11982_7_gram23 box11982_7_gram24
private theorem box11982_7_gram22_checked : box11982_7_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram22_run box11982_7_gram22_left_eq box11982_7_gram22_right_eq box11982_7_gram23_checked box11982_7_gram24_checked

def box11982_7_gram2 : Tree 12 := .split 0 0x0 0 5 (67167443027604) box11982_7_gram3 box11982_7_gram22
private theorem box11982_7_gram2_checked : box11982_7_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram2_run box11982_7_gram2_left_eq box11982_7_gram2_right_eq box11982_7_gram3_checked box11982_7_gram22_checked

private def box11982_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram1_right.bind (run row11982Orientation.signs 2 0x93755173))).map Grid.toRows)
private def box11982_7_gram29_run0 : Option (Grid 12) := box11982_7_gram29_run0Rows.map Grid.ofRows
private theorem box11982_7_gram29_run0_eq : (box11982_7_gram1_right.bind (run row11982Orientation.signs 2 0x93755173)) = box11982_7_gram29_run0 := by decide +kernel

private theorem box11982_7_gram29_run : box11982_7_gram1_right.bind (run row11982Orientation.signs 2 0x93755173) = box11982_7_gram29_run0 :=
  box11982_7_gram29_run0_eq

private def box11982_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram29_run0 0 0 0 5 (67167443027604) false).map Grid.toRows)
private def box11982_7_gram29_left : Option (Grid 12) := box11982_7_gram29_leftRows.map Grid.ofRows
private theorem box11982_7_gram29_left_eq : splitChild? row11982Orientation.signs box11982_7_gram29_run0 0 0 0 5 (67167443027604) false = box11982_7_gram29_left := by decide +kernel

private def box11982_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram29_run0 0 0 0 5 (67167443027604) true).map Grid.toRows)
private def box11982_7_gram29_right : Option (Grid 12) := box11982_7_gram29_rightRows.map Grid.ofRows
private theorem box11982_7_gram29_right_eq : splitChild? row11982Orientation.signs box11982_7_gram29_run0 0 0 0 5 (67167443027604) true = box11982_7_gram29_right := by decide +kernel

private theorem box11982_7_gram30_run : box11982_7_gram29_left.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram29_left :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram29_left

private def box11982_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram29_left 0 0 3 5 (-89722844770605) false).map Grid.toRows)
private def box11982_7_gram30_left : Option (Grid 12) := box11982_7_gram30_leftRows.map Grid.ofRows
private theorem box11982_7_gram30_left_eq : splitChild? row11982Orientation.signs box11982_7_gram29_left 0 0 3 5 (-89722844770605) false = box11982_7_gram30_left := by decide +kernel

private def box11982_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram29_left 0 0 3 5 (-89722844770605) true).map Grid.toRows)
private def box11982_7_gram30_right : Option (Grid 12) := box11982_7_gram30_rightRows.map Grid.ofRows
private theorem box11982_7_gram30_right_eq : splitChild? row11982Orientation.signs box11982_7_gram29_left 0 0 3 5 (-89722844770605) true = box11982_7_gram30_right := by decide +kernel

private def box11982_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram30_left.bind (run row11982Orientation.signs 1 0x8753))).map Grid.toRows)
private def box11982_7_gram31_run0 : Option (Grid 12) := box11982_7_gram31_run0Rows.map Grid.ofRows
private theorem box11982_7_gram31_run0_eq : (box11982_7_gram30_left.bind (run row11982Orientation.signs 1 0x8753)) = box11982_7_gram31_run0 := by decide +kernel

private theorem box11982_7_gram31_run : box11982_7_gram30_left.bind (run row11982Orientation.signs 1 0x8753) = box11982_7_gram31_run0 :=
  box11982_7_gram31_run0_eq

private def box11982_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram31_run0 0 0 0 5 (44157022250192) false).map Grid.toRows)
private def box11982_7_gram31_left : Option (Grid 12) := box11982_7_gram31_leftRows.map Grid.ofRows
private theorem box11982_7_gram31_left_eq : splitChild? row11982Orientation.signs box11982_7_gram31_run0 0 0 0 5 (44157022250192) false = box11982_7_gram31_left := by decide +kernel

private def box11982_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram31_run0 0 0 0 5 (44157022250192) true).map Grid.toRows)
private def box11982_7_gram31_right : Option (Grid 12) := box11982_7_gram31_rightRows.map Grid.ofRows
private theorem box11982_7_gram31_right_eq : splitChild? row11982Orientation.signs box11982_7_gram31_run0 0 0 0 5 (44157022250192) true = box11982_7_gram31_right := by decide +kernel

private def box11982_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram31_left.bind (run row11982Orientation.signs 10 0x3120215051305183813080737053708581755120))).map Grid.toRows)
private def box11982_7_gram32_run0 : Option (Grid 12) := box11982_7_gram32_run0Rows.map Grid.ofRows
private theorem box11982_7_gram32_run0_eq : (box11982_7_gram31_left.bind (run row11982Orientation.signs 10 0x3120215051305183813080737053708581755120)) = box11982_7_gram32_run0 := by decide +kernel

private theorem box11982_7_gram32_run : box11982_7_gram31_left.bind (run row11982Orientation.signs 10 0x3120215051305183813080737053708581755120) = box11982_7_gram32_run0 :=
  box11982_7_gram32_run0_eq

def box11982_7_gram32 : Tree 12 := .close 10 0x3120215051305183813080737053708581755120
private theorem box11982_7_gram32_checked : box11982_7_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram32_run (by decide +kernel)

private def box11982_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram31_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_7_gram33_run0 : Option (Grid 12) := box11982_7_gram33_run0Rows.map Grid.ofRows
private theorem box11982_7_gram33_run0_eq : (box11982_7_gram31_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_7_gram33_run0 := by decide +kernel

private theorem box11982_7_gram33_run : box11982_7_gram31_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_7_gram33_run0 :=
  box11982_7_gram33_run0_eq

private def box11982_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram33_run0 0 0 3 5 (-109226265707834) false).map Grid.toRows)
private def box11982_7_gram33_left : Option (Grid 12) := box11982_7_gram33_leftRows.map Grid.ofRows
private theorem box11982_7_gram33_left_eq : splitChild? row11982Orientation.signs box11982_7_gram33_run0 0 0 3 5 (-109226265707834) false = box11982_7_gram33_left := by decide +kernel

private def box11982_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram33_run0 0 0 3 5 (-109226265707834) true).map Grid.toRows)
private def box11982_7_gram33_right : Option (Grid 12) := box11982_7_gram33_rightRows.map Grid.ofRows
private theorem box11982_7_gram33_right_eq : splitChild? row11982Orientation.signs box11982_7_gram33_run0 0 0 3 5 (-109226265707834) true = box11982_7_gram33_right := by decide +kernel

private def box11982_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram33_left.bind (run row11982Orientation.signs 12 0x917292b6b263a9539687978593857085a875b375a3758753))).map Grid.toRows)
private def box11982_7_gram34_run0 : Option (Grid 12) := box11982_7_gram34_run0Rows.map Grid.ofRows
private theorem box11982_7_gram34_run0_eq : (box11982_7_gram33_left.bind (run row11982Orientation.signs 12 0x917292b6b263a9539687978593857085a875b375a3758753)) = box11982_7_gram34_run0 := by decide +kernel

private theorem box11982_7_gram34_run : box11982_7_gram33_left.bind (run row11982Orientation.signs 12 0x917292b6b263a9539687978593857085a875b375a3758753) = box11982_7_gram34_run0 :=
  box11982_7_gram34_run0_eq

private def box11982_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram34_run0 0 0 0 5 (55662232638898) false).map Grid.toRows)
private def box11982_7_gram34_left : Option (Grid 12) := box11982_7_gram34_leftRows.map Grid.ofRows
private theorem box11982_7_gram34_left_eq : splitChild? row11982Orientation.signs box11982_7_gram34_run0 0 0 0 5 (55662232638898) false = box11982_7_gram34_left := by decide +kernel

private def box11982_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram34_run0 0 0 0 5 (55662232638898) true).map Grid.toRows)
private def box11982_7_gram34_right : Option (Grid 12) := box11982_7_gram34_rightRows.map Grid.ofRows
private theorem box11982_7_gram34_right_eq : splitChild? row11982Orientation.signs box11982_7_gram34_run0 0 0 0 5 (55662232638898) true = box11982_7_gram34_right := by decide +kernel

private def box11982_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram34_left.bind (run row11982Orientation.signs 8 0xa031a130a194a05391727230a0737053))).map Grid.toRows)
private def box11982_7_gram35_run0 : Option (Grid 12) := box11982_7_gram35_run0Rows.map Grid.ofRows
private theorem box11982_7_gram35_run0_eq : (box11982_7_gram34_left.bind (run row11982Orientation.signs 8 0xa031a130a194a05391727230a0737053)) = box11982_7_gram35_run0 := by decide +kernel

private theorem box11982_7_gram35_run : box11982_7_gram34_left.bind (run row11982Orientation.signs 8 0xa031a130a194a05391727230a0737053) = box11982_7_gram35_run0 :=
  box11982_7_gram35_run0_eq

def box11982_7_gram35 : Tree 12 := .close 8 0xa031a130a194a05391727230a0737053
private theorem box11982_7_gram35_checked : box11982_7_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram35_run (by decide +kernel)

private def box11982_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram34_right.bind (run row11982Orientation.signs 15 0x9052927190519031907691a4a18351836072817090857085807370535130))).map Grid.toRows)
private def box11982_7_gram36_run0 : Option (Grid 12) := box11982_7_gram36_run0Rows.map Grid.ofRows
private theorem box11982_7_gram36_run0_eq : (box11982_7_gram34_right.bind (run row11982Orientation.signs 15 0x9052927190519031907691a4a18351836072817090857085807370535130)) = box11982_7_gram36_run0 := by decide +kernel

private theorem box11982_7_gram36_run : box11982_7_gram34_right.bind (run row11982Orientation.signs 15 0x9052927190519031907691a4a18351836072817090857085807370535130) = box11982_7_gram36_run0 :=
  box11982_7_gram36_run0_eq

def box11982_7_gram36 : Tree 12 := .close 15 0x9052927190519031907691a4a18351836072817090857085807370535130
private theorem box11982_7_gram36_checked : box11982_7_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram36_run (by decide +kernel)

def box11982_7_gram34 : Tree 12 := .split 12 0x917292b6b263a9539687978593857085a875b375a3758753 0 5 (55662232638898) box11982_7_gram35 box11982_7_gram36
private theorem box11982_7_gram34_checked : box11982_7_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram34_run box11982_7_gram34_left_eq box11982_7_gram34_right_eq box11982_7_gram35_checked box11982_7_gram36_checked

private def box11982_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram33_right.bind (run row11982Orientation.signs 32 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a953705360727032603265b99687827693857085a3759375657387538053))).map Grid.toRows)
private def box11982_7_gram37_run0 : Option (Grid 12) := box11982_7_gram37_run0Rows.map Grid.ofRows
private theorem box11982_7_gram37_run0_eq : (box11982_7_gram33_right.bind (run row11982Orientation.signs 32 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a953705360727032603265b99687827693857085a3759375657387538053)) = box11982_7_gram37_run0 := by decide +kernel

private def box11982_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram37_run0.bind (run row11982Orientation.signs 2 0x93219350))).map Grid.toRows)
private def box11982_7_gram37_run32 : Option (Grid 12) := box11982_7_gram37_run32Rows.map Grid.ofRows
private theorem box11982_7_gram37_run32_eq : (box11982_7_gram37_run0.bind (run row11982Orientation.signs 2 0x93219350)) = box11982_7_gram37_run32 := by decide +kernel

private theorem box11982_7_gram37_run : box11982_7_gram33_right.bind (run row11982Orientation.signs 34 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a953705360727032603265b99687827693857085a3759375657387538053) = box11982_7_gram37_run32 :=
  run_from_eq row11982Orientation.signs 32 2 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a953705360727032603265b99687827693857085a3759375657387538053 box11982_7_gram37_run0_eq (box11982_7_gram37_run32_eq)

def box11982_7_gram37 : Tree 12 := .close 34 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a953705360727032603265b99687827693857085a3759375657387538053
private theorem box11982_7_gram37_checked : box11982_7_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram37_run (by decide +kernel)

def box11982_7_gram33 : Tree 12 := .split 1 0x9085 3 5 (-109226265707834) box11982_7_gram34 box11982_7_gram37
private theorem box11982_7_gram33_checked : box11982_7_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram33_run box11982_7_gram33_left_eq box11982_7_gram33_right_eq box11982_7_gram34_checked box11982_7_gram37_checked

def box11982_7_gram31 : Tree 12 := .split 1 0x8753 0 5 (44157022250192) box11982_7_gram32 box11982_7_gram33
private theorem box11982_7_gram31_checked : box11982_7_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram31_run box11982_7_gram31_left_eq box11982_7_gram31_right_eq box11982_7_gram32_checked box11982_7_gram33_checked

private def box11982_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram30_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_7_gram38_run0 : Option (Grid 12) := box11982_7_gram38_run0Rows.map Grid.ofRows
private theorem box11982_7_gram38_run0_eq : (box11982_7_gram30_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_7_gram38_run0 := by decide +kernel

private theorem box11982_7_gram38_run : box11982_7_gram30_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_7_gram38_run0 :=
  box11982_7_gram38_run0_eq

def box11982_7_gram38 : Tree 12 := .close 2 0x96878753
private theorem box11982_7_gram38_checked : box11982_7_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram38_run (by decide +kernel)

def box11982_7_gram30 : Tree 12 := .split 0 0x0 3 5 (-89722844770605) box11982_7_gram31 box11982_7_gram38
private theorem box11982_7_gram30_checked : box11982_7_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram30_run box11982_7_gram30_left_eq box11982_7_gram30_right_eq box11982_7_gram31_checked box11982_7_gram38_checked

private theorem box11982_7_gram39_run : box11982_7_gram29_right.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram29_right :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram29_right

private def box11982_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram29_right 0 0 3 5 (-89722844770605) false).map Grid.toRows)
private def box11982_7_gram39_left : Option (Grid 12) := box11982_7_gram39_leftRows.map Grid.ofRows
private theorem box11982_7_gram39_left_eq : splitChild? row11982Orientation.signs box11982_7_gram29_right 0 0 3 5 (-89722844770605) false = box11982_7_gram39_left := by decide +kernel

private def box11982_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram29_right 0 0 3 5 (-89722844770605) true).map Grid.toRows)
private def box11982_7_gram39_right : Option (Grid 12) := box11982_7_gram39_rightRows.map Grid.ofRows
private theorem box11982_7_gram39_right_eq : splitChild? row11982Orientation.signs box11982_7_gram29_right 0 0 3 5 (-89722844770605) true = box11982_7_gram39_right := by decide +kernel

private def box11982_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram39_left.bind (run row11982Orientation.signs 3 0x92b696878753))).map Grid.toRows)
private def box11982_7_gram40_run0 : Option (Grid 12) := box11982_7_gram40_run0Rows.map Grid.ofRows
private theorem box11982_7_gram40_run0_eq : (box11982_7_gram39_left.bind (run row11982Orientation.signs 3 0x92b696878753)) = box11982_7_gram40_run0 := by decide +kernel

private theorem box11982_7_gram40_run : box11982_7_gram39_left.bind (run row11982Orientation.signs 3 0x92b696878753) = box11982_7_gram40_run0 :=
  box11982_7_gram40_run0_eq

private def box11982_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram40_run0 0 0 0 5 (90177863805016) false).map Grid.toRows)
private def box11982_7_gram40_left : Option (Grid 12) := box11982_7_gram40_leftRows.map Grid.ofRows
private theorem box11982_7_gram40_left_eq : splitChild? row11982Orientation.signs box11982_7_gram40_run0 0 0 0 5 (90177863805016) false = box11982_7_gram40_left := by decide +kernel

private def box11982_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram40_run0 0 0 0 5 (90177863805016) true).map Grid.toRows)
private def box11982_7_gram40_right : Option (Grid 12) := box11982_7_gram40_rightRows.map Grid.ofRows
private theorem box11982_7_gram40_right_eq : splitChild? row11982Orientation.signs box11982_7_gram40_run0 0 0 0 5 (90177863805016) true = box11982_7_gram40_right := by decide +kernel

private theorem box11982_7_gram41_run : box11982_7_gram40_left.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram40_left :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram40_left

private def box11982_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram40_left 0 0 3 5 (-109226265707834) false).map Grid.toRows)
private def box11982_7_gram41_left : Option (Grid 12) := box11982_7_gram41_leftRows.map Grid.ofRows
private theorem box11982_7_gram41_left_eq : splitChild? row11982Orientation.signs box11982_7_gram40_left 0 0 3 5 (-109226265707834) false = box11982_7_gram41_left := by decide +kernel

private def box11982_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram40_left 0 0 3 5 (-109226265707834) true).map Grid.toRows)
private def box11982_7_gram41_right : Option (Grid 12) := box11982_7_gram41_rightRows.map Grid.ofRows
private theorem box11982_7_gram41_right_eq : splitChild? row11982Orientation.signs box11982_7_gram40_left 0 0 3 5 (-109226265707834) true = box11982_7_gram41_right := by decide +kernel

private def box11982_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram41_left.bind (run row11982Orientation.signs 21 0x97319721932121303210219792b692b591a4a183b263a9539172817097859385a875b375a37587537053))).map Grid.toRows)
private def box11982_7_gram42_run0 : Option (Grid 12) := box11982_7_gram42_run0Rows.map Grid.ofRows
private theorem box11982_7_gram42_run0_eq : (box11982_7_gram41_left.bind (run row11982Orientation.signs 21 0x97319721932121303210219792b692b591a4a183b263a9539172817097859385a875b375a37587537053)) = box11982_7_gram42_run0 := by decide +kernel

private theorem box11982_7_gram42_run : box11982_7_gram41_left.bind (run row11982Orientation.signs 21 0x97319721932121303210219792b692b591a4a183b263a9539172817097859385a875b375a37587537053) = box11982_7_gram42_run0 :=
  box11982_7_gram42_run0_eq

def box11982_7_gram42 : Tree 12 := .close 21 0x97319721932121303210219792b692b591a4a183b263a9539172817097859385a875b375a37587537053
private theorem box11982_7_gram42_checked : box11982_7_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram42_run (by decide +kernel)

private def box11982_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram41_right.bind (run row11982Orientation.signs 19 0xa051a031513051202197928691a4a194a173a953a05391729687827697859385a37593758753))).map Grid.toRows)
private def box11982_7_gram43_run0 : Option (Grid 12) := box11982_7_gram43_run0Rows.map Grid.ofRows
private theorem box11982_7_gram43_run0_eq : (box11982_7_gram41_right.bind (run row11982Orientation.signs 19 0xa051a031513051202197928691a4a194a173a953a05391729687827697859385a37593758753)) = box11982_7_gram43_run0 := by decide +kernel

private theorem box11982_7_gram43_run : box11982_7_gram41_right.bind (run row11982Orientation.signs 19 0xa051a031513051202197928691a4a194a173a953a05391729687827697859385a37593758753) = box11982_7_gram43_run0 :=
  box11982_7_gram43_run0_eq

def box11982_7_gram43 : Tree 12 := .close 19 0xa051a031513051202197928691a4a194a173a953a05391729687827697859385a37593758753
private theorem box11982_7_gram43_checked : box11982_7_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram43_run (by decide +kernel)

def box11982_7_gram41 : Tree 12 := .split 0 0x0 3 5 (-109226265707834) box11982_7_gram42 box11982_7_gram43
private theorem box11982_7_gram41_checked : box11982_7_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram41_run box11982_7_gram41_left_eq box11982_7_gram41_right_eq box11982_7_gram42_checked box11982_7_gram43_checked

private theorem box11982_7_gram44_run : box11982_7_gram40_right.bind (run row11982Orientation.signs 0 0x0) = box11982_7_gram40_right :=
  run_from_zero row11982Orientation.signs 0 box11982_7_gram40_right

private def box11982_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram40_right 0 0 3 5 (-109226265707834) false).map Grid.toRows)
private def box11982_7_gram44_left : Option (Grid 12) := box11982_7_gram44_leftRows.map Grid.ofRows
private theorem box11982_7_gram44_left_eq : splitChild? row11982Orientation.signs box11982_7_gram40_right 0 0 3 5 (-109226265707834) false = box11982_7_gram44_left := by decide +kernel

private def box11982_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_7_gram40_right 0 0 3 5 (-109226265707834) true).map Grid.toRows)
private def box11982_7_gram44_right : Option (Grid 12) := box11982_7_gram44_rightRows.map Grid.ofRows
private theorem box11982_7_gram44_right_eq : splitChild? row11982Orientation.signs box11982_7_gram40_right 0 0 3 5 (-109226265707834) true = box11982_7_gram44_right := by decide +kernel

private def box11982_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram44_left.bind (run row11982Orientation.signs 14 0x6198619791a4a1837183a95391728170617061309785a37587537053))).map Grid.toRows)
private def box11982_7_gram45_run0 : Option (Grid 12) := box11982_7_gram45_run0Rows.map Grid.ofRows
private theorem box11982_7_gram45_run0_eq : (box11982_7_gram44_left.bind (run row11982Orientation.signs 14 0x6198619791a4a1837183a95391728170617061309785a37587537053)) = box11982_7_gram45_run0 := by decide +kernel

private theorem box11982_7_gram45_run : box11982_7_gram44_left.bind (run row11982Orientation.signs 14 0x6198619791a4a1837183a95391728170617061309785a37587537053) = box11982_7_gram45_run0 :=
  box11982_7_gram45_run0_eq

def box11982_7_gram45 : Tree 12 := .close 14 0x6198619791a4a1837183a95391728170617061309785a37587537053
private theorem box11982_7_gram45_checked : box11982_7_gram45.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box11982_7_gram45_run (by decide +kernel)

private def box11982_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram44_right.bind (run row11982Orientation.signs 17 0xa194a183a95391728170213092b6b276327697859385a875a3759375768387537053))).map Grid.toRows)
private def box11982_7_gram46_run0 : Option (Grid 12) := box11982_7_gram46_run0Rows.map Grid.ofRows
private theorem box11982_7_gram46_run0_eq : (box11982_7_gram44_right.bind (run row11982Orientation.signs 17 0xa194a183a95391728170213092b6b276327697859385a875a3759375768387537053)) = box11982_7_gram46_run0 := by decide +kernel

private theorem box11982_7_gram46_run : box11982_7_gram44_right.bind (run row11982Orientation.signs 17 0xa194a183a95391728170213092b6b276327697859385a875a3759375768387537053) = box11982_7_gram46_run0 :=
  box11982_7_gram46_run0_eq

def box11982_7_gram46 : Tree 12 := .close 17 0xa194a183a95391728170213092b6b276327697859385a875a3759375768387537053
private theorem box11982_7_gram46_checked : box11982_7_gram46.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram46_run (by decide +kernel)

def box11982_7_gram44 : Tree 12 := .split 0 0x0 3 5 (-109226265707834) box11982_7_gram45 box11982_7_gram46
private theorem box11982_7_gram44_checked : box11982_7_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram44_run box11982_7_gram44_left_eq box11982_7_gram44_right_eq box11982_7_gram45_checked box11982_7_gram46_checked

def box11982_7_gram40 : Tree 12 := .split 3 0x92b696878753 0 5 (90177863805016) box11982_7_gram41 box11982_7_gram44
private theorem box11982_7_gram40_checked : box11982_7_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram40_run box11982_7_gram40_left_eq box11982_7_gram40_right_eq box11982_7_gram41_checked box11982_7_gram44_checked

private def box11982_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram39_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_7_gram47_run0 : Option (Grid 12) := box11982_7_gram47_run0Rows.map Grid.ofRows
private theorem box11982_7_gram47_run0_eq : (box11982_7_gram39_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_7_gram47_run0 := by decide +kernel

private theorem box11982_7_gram47_run : box11982_7_gram39_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_7_gram47_run0 :=
  box11982_7_gram47_run0_eq

def box11982_7_gram47 : Tree 12 := .close 2 0x96878753
private theorem box11982_7_gram47_checked : box11982_7_gram47.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram47_run (by decide +kernel)

def box11982_7_gram39 : Tree 12 := .split 0 0x0 3 5 (-89722844770605) box11982_7_gram40 box11982_7_gram47
private theorem box11982_7_gram39_checked : box11982_7_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram39_run box11982_7_gram39_left_eq box11982_7_gram39_right_eq box11982_7_gram40_checked box11982_7_gram47_checked

def box11982_7_gram29 : Tree 12 := .split 2 0x93755173 0 5 (67167443027604) box11982_7_gram30 box11982_7_gram39
private theorem box11982_7_gram29_checked : box11982_7_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_7_gram29_run box11982_7_gram29_left_eq box11982_7_gram29_right_eq box11982_7_gram30_checked box11982_7_gram39_checked

def box11982_7_gram1 : Tree 12 := .split 0 0x0 3 5 (-128729686645062) box11982_7_gram2 box11982_7_gram29
private theorem box11982_7_gram1_checked : box11982_7_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_7_gram1_run box11982_7_gram1_left_eq box11982_7_gram1_right_eq box11982_7_gram2_checked box11982_7_gram29_checked

private def box11982_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram0_right.bind (run row11982Orientation.signs 32 0x91309310908691a4a983a1838163917260529780938021706130509792b6908670959375905260525310968792b6907696b5709597859085907550626052658087505120))).map Grid.toRows)
private def box11982_7_gram48_run0 : Option (Grid 12) := box11982_7_gram48_run0Rows.map Grid.ofRows
private theorem box11982_7_gram48_run0_eq : (box11982_7_gram0_right.bind (run row11982Orientation.signs 32 0x91309310908691a4a983a1838163917260529780938021706130509792b6908670959375905260525310968792b6907696b5709597859085907550626052658087505120)) = box11982_7_gram48_run0 := by decide +kernel

private def box11982_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_7_gram48_run0.bind (run row11982Orientation.signs 2 0x91309310))).map Grid.toRows)
private def box11982_7_gram48_run32 : Option (Grid 12) := box11982_7_gram48_run32Rows.map Grid.ofRows
private theorem box11982_7_gram48_run32_eq : (box11982_7_gram48_run0.bind (run row11982Orientation.signs 2 0x91309310)) = box11982_7_gram48_run32 := by decide +kernel

private theorem box11982_7_gram48_run : box11982_7_gram0_right.bind (run row11982Orientation.signs 34 0x91309310908691a4a983a1838163917260529780938021706130509792b6908670959375905260525310968792b6907696b5709597859085907550626052658087505120) = box11982_7_gram48_run32 :=
  run_from_eq row11982Orientation.signs 32 2 0x91309310908691a4a983a1838163917260529780938021706130509792b6908670959375905260525310968792b6907696b5709597859085907550626052658087505120 box11982_7_gram48_run0_eq (box11982_7_gram48_run32_eq)

def box11982_7_gram48 : Tree 12 := .close 34 0x91309310908691a4a983a1838163917260529780938021706130509792b6908670959375905260525310968792b6907696b5709597859085907550626052658087505120
private theorem box11982_7_gram48_checked : box11982_7_gram48.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_7_gram48_run (by decide +kernel)

def box11982_7_gram0 : Tree 12 := .split 14 0x2130b276327692b5b263763232766072706276326032403132706130 0 5 (113188284582429) box11982_7_gram1 box11982_7_gram48
private theorem box11982_7_gram0_checked : box11982_7_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_7_start = true :=
  Tree.checkToFrom_split_eq box11982_7_gram0_run box11982_7_gram0_left_eq box11982_7_gram0_right_eq box11982_7_gram1_checked box11982_7_gram48_checked

def box11982_7 : CoherenceTree 12 := .box box11982_7_gram0

theorem box11982_7_checked : box11982_7.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11982_7_gram0)
    box11982_7_start_eq box11982_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

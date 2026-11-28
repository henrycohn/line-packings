module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box9409_9_start : Option (Grid 12) := box9409_9_startRows.map Grid.ofRows
private theorem box9409_9_start_eq : (some (angleStart row9409Pattern row9409Cuts (207112806300908, 207482242207841))) = box9409_9_start := by decide +kernel

private def box9409_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_start.bind (run row9409Orientation.signs 2 0x90425042))).map Grid.toRows)
private def box9409_9_gram0_run0 : Option (Grid 12) := box9409_9_gram0_run0Rows.map Grid.ofRows
private theorem box9409_9_gram0_run0_eq : (box9409_9_start.bind (run row9409Orientation.signs 2 0x90425042)) = box9409_9_gram0_run0 := by decide +kernel

private theorem box9409_9_gram0_run : box9409_9_start.bind (run row9409Orientation.signs 2 0x90425042) = box9409_9_gram0_run0 :=
  box9409_9_gram0_run0_eq

private def box9409_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram0_run0 0 0 6 9 (-117528569079969) false).map Grid.toRows)
private def box9409_9_gram0_left : Option (Grid 12) := box9409_9_gram0_leftRows.map Grid.ofRows
private theorem box9409_9_gram0_left_eq : splitChild? row9409Orientation.signs box9409_9_gram0_run0 0 0 6 9 (-117528569079969) false = box9409_9_gram0_left := by decide +kernel

private def box9409_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram0_run0 0 0 6 9 (-117528569079969) true).map Grid.toRows)
private def box9409_9_gram0_right : Option (Grid 12) := box9409_9_gram0_rightRows.map Grid.ofRows
private theorem box9409_9_gram0_right_eq : splitChild? row9409Orientation.signs box9409_9_gram0_run0 0 0 6 9 (-117528569079969) true = box9409_9_gram0_right := by decide +kernel

private def box9409_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram0_left.bind (run row9409Orientation.signs 18 0x40314380431040314380431040314380431040314380431040314380431086a940314380))).map Grid.toRows)
private def box9409_9_gram1_run0 : Option (Grid 12) := box9409_9_gram1_run0Rows.map Grid.ofRows
private theorem box9409_9_gram1_run0_eq : (box9409_9_gram0_left.bind (run row9409Orientation.signs 18 0x40314380431040314380431040314380431040314380431040314380431086a940314380)) = box9409_9_gram1_run0 := by decide +kernel

private theorem box9409_9_gram1_run : box9409_9_gram0_left.bind (run row9409Orientation.signs 18 0x40314380431040314380431040314380431040314380431040314380431086a940314380) = box9409_9_gram1_run0 :=
  box9409_9_gram1_run0_eq

private def box9409_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram1_run0 0 0 5 6 (89979159301593) false).map Grid.toRows)
private def box9409_9_gram1_left : Option (Grid 12) := box9409_9_gram1_leftRows.map Grid.ofRows
private theorem box9409_9_gram1_left_eq : splitChild? row9409Orientation.signs box9409_9_gram1_run0 0 0 5 6 (89979159301593) false = box9409_9_gram1_left := by decide +kernel

private def box9409_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram1_run0 0 0 5 6 (89979159301593) true).map Grid.toRows)
private def box9409_9_gram1_right : Option (Grid 12) := box9409_9_gram1_rightRows.map Grid.ofRows
private theorem box9409_9_gram1_right_eq : splitChild? row9409Orientation.signs box9409_9_gram1_run0 0 0 5 6 (89979159301593) true = box9409_9_gram1_right := by decide +kernel

private def box9409_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram1_left.bind (run row9409Orientation.signs 4 0x8143403121404310))).map Grid.toRows)
private def box9409_9_gram2_run0 : Option (Grid 12) := box9409_9_gram2_run0Rows.map Grid.ofRows
private theorem box9409_9_gram2_run0_eq : (box9409_9_gram1_left.bind (run row9409Orientation.signs 4 0x8143403121404310)) = box9409_9_gram2_run0 := by decide +kernel

private theorem box9409_9_gram2_run : box9409_9_gram1_left.bind (run row9409Orientation.signs 4 0x8143403121404310) = box9409_9_gram2_run0 :=
  box9409_9_gram2_run0_eq

private def box9409_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram2_run0 0 0 6 9 (-162505405643905) false).map Grid.toRows)
private def box9409_9_gram2_left : Option (Grid 12) := box9409_9_gram2_leftRows.map Grid.ofRows
private theorem box9409_9_gram2_left_eq : splitChild? row9409Orientation.signs box9409_9_gram2_run0 0 0 6 9 (-162505405643905) false = box9409_9_gram2_left := by decide +kernel

private def box9409_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram2_run0 0 0 6 9 (-162505405643905) true).map Grid.toRows)
private def box9409_9_gram2_right : Option (Grid 12) := box9409_9_gram2_rightRows.map Grid.ofRows
private theorem box9409_9_gram2_right_eq : splitChild? row9409Orientation.signs box9409_9_gram2_run0 0 0 6 9 (-162505405643905) true = box9409_9_gram2_right := by decide +kernel

private def box9409_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram2_left.bind (run row9409Orientation.signs 1 0xa296))).map Grid.toRows)
private def box9409_9_gram3_run0 : Option (Grid 12) := box9409_9_gram3_run0Rows.map Grid.ofRows
private theorem box9409_9_gram3_run0_eq : (box9409_9_gram2_left.bind (run row9409Orientation.signs 1 0xa296)) = box9409_9_gram3_run0 := by decide +kernel

private theorem box9409_9_gram3_run : box9409_9_gram2_left.bind (run row9409Orientation.signs 1 0xa296) = box9409_9_gram3_run0 :=
  box9409_9_gram3_run0_eq

def box9409_9_gram3 : Tree 12 := .close 1 0xa296
private theorem box9409_9_gram3_checked : box9409_9_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_9_gram3_run (by decide +kernel)

private def box9409_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram2_right.bind (run row9409Orientation.signs 1 0x9864))).map Grid.toRows)
private def box9409_9_gram4_run0 : Option (Grid 12) := box9409_9_gram4_run0Rows.map Grid.ofRows
private theorem box9409_9_gram4_run0_eq : (box9409_9_gram2_right.bind (run row9409Orientation.signs 1 0x9864)) = box9409_9_gram4_run0 := by decide +kernel

private theorem box9409_9_gram4_run : box9409_9_gram2_right.bind (run row9409Orientation.signs 1 0x9864) = box9409_9_gram4_run0 :=
  box9409_9_gram4_run0_eq

private def box9409_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram4_run0 0 0 5 6 (56648283081753) false).map Grid.toRows)
private def box9409_9_gram4_left : Option (Grid 12) := box9409_9_gram4_leftRows.map Grid.ofRows
private theorem box9409_9_gram4_left_eq : splitChild? row9409Orientation.signs box9409_9_gram4_run0 0 0 5 6 (56648283081753) false = box9409_9_gram4_left := by decide +kernel

private def box9409_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram4_run0 0 0 5 6 (56648283081753) true).map Grid.toRows)
private def box9409_9_gram4_right : Option (Grid 12) := box9409_9_gram4_rightRows.map Grid.ofRows
private theorem box9409_9_gram4_right_eq : splitChild? row9409Orientation.signs box9409_9_gram4_run0 0 0 5 6 (56648283081753) true = box9409_9_gram4_right := by decide +kernel

private def box9409_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram4_left.bind (run row9409Orientation.signs 1 0xa652))).map Grid.toRows)
private def box9409_9_gram5_run0 : Option (Grid 12) := box9409_9_gram5_run0Rows.map Grid.ofRows
private theorem box9409_9_gram5_run0_eq : (box9409_9_gram4_left.bind (run row9409Orientation.signs 1 0xa652)) = box9409_9_gram5_run0 := by decide +kernel

private theorem box9409_9_gram5_run : box9409_9_gram4_left.bind (run row9409Orientation.signs 1 0xa652) = box9409_9_gram5_run0 :=
  box9409_9_gram5_run0_eq

def box9409_9_gram5 : Tree 12 := .close 1 0xa652
private theorem box9409_9_gram5_checked : box9409_9_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_9_gram5_run (by decide +kernel)

private def box9409_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram4_right.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265))).map Grid.toRows)
private def box9409_9_gram6_run0 : Option (Grid 12) := box9409_9_gram6_run0Rows.map Grid.ofRows
private theorem box9409_9_gram6_run0_eq : (box9409_9_gram4_right.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265)) = box9409_9_gram6_run0 := by decide +kernel

private theorem box9409_9_gram6_run : box9409_9_gram4_right.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265) = box9409_9_gram6_run0 :=
  box9409_9_gram6_run0_eq

private def box9409_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram6_run0 0 0 6 9 (-140016987361937) false).map Grid.toRows)
private def box9409_9_gram6_left : Option (Grid 12) := box9409_9_gram6_leftRows.map Grid.ofRows
private theorem box9409_9_gram6_left_eq : splitChild? row9409Orientation.signs box9409_9_gram6_run0 0 0 6 9 (-140016987361937) false = box9409_9_gram6_left := by decide +kernel

private def box9409_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram6_run0 0 0 6 9 (-140016987361937) true).map Grid.toRows)
private def box9409_9_gram6_right : Option (Grid 12) := box9409_9_gram6_rightRows.map Grid.ofRows
private theorem box9409_9_gram6_right_eq : splitChild? row9409Orientation.signs box9409_9_gram6_run0 0 0 6 9 (-140016987361937) true = box9409_9_gram6_right := by decide +kernel

private def box9409_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram6_left.bind (run row9409Orientation.signs 14 0x40a8a4b2a0929082a062904282a942b6b496a496a296b27676959265))).map Grid.toRows)
private def box9409_9_gram7_run0 : Option (Grid 12) := box9409_9_gram7_run0Rows.map Grid.ofRows
private theorem box9409_9_gram7_run0_eq : (box9409_9_gram6_left.bind (run row9409Orientation.signs 14 0x40a8a4b2a0929082a062904282a942b6b496a496a296b27676959265)) = box9409_9_gram7_run0 := by decide +kernel

private theorem box9409_9_gram7_run : box9409_9_gram6_left.bind (run row9409Orientation.signs 14 0x40a8a4b2a0929082a062904282a942b6b496a496a296b27676959265) = box9409_9_gram7_run0 :=
  box9409_9_gram7_run0_eq

def box9409_9_gram7 : Tree 12 := .close 14 0x40a8a4b2a0929082a062904282a942b6b496a496a296b27676959265
private theorem box9409_9_gram7_checked : box9409_9_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_9_gram7_run (by decide +kernel)

private def box9409_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram6_right.bind (run row9409Orientation.signs 21 0x804240714280824071838273704374824382708240828172874287327032823121303210217474b9b496))).map Grid.toRows)
private def box9409_9_gram8_run0 : Option (Grid 12) := box9409_9_gram8_run0Rows.map Grid.ofRows
private theorem box9409_9_gram8_run0_eq : (box9409_9_gram6_right.bind (run row9409Orientation.signs 21 0x804240714280824071838273704374824382708240828172874287327032823121303210217474b9b496)) = box9409_9_gram8_run0 := by decide +kernel

private theorem box9409_9_gram8_run : box9409_9_gram6_right.bind (run row9409Orientation.signs 21 0x804240714280824071838273704374824382708240828172874287327032823121303210217474b9b496) = box9409_9_gram8_run0 :=
  box9409_9_gram8_run0_eq

def box9409_9_gram8 : Tree 12 := .close 21 0x804240714280824071838273704374824382708240828172874287327032823121303210217474b9b496
private theorem box9409_9_gram8_checked : box9409_9_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box9409_9_gram8_run (by decide +kernel)

def box9409_9_gram6 : Tree 12 := .split 6 0x82a982a697657465a2659265 6 9 (-140016987361937) box9409_9_gram7 box9409_9_gram8
private theorem box9409_9_gram6_checked : box9409_9_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_9_gram6_run box9409_9_gram6_left_eq box9409_9_gram6_right_eq box9409_9_gram7_checked box9409_9_gram8_checked

def box9409_9_gram4 : Tree 12 := .split 1 0x9864 5 6 (56648283081753) box9409_9_gram5 box9409_9_gram6
private theorem box9409_9_gram4_checked : box9409_9_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_9_gram4_run box9409_9_gram4_left_eq box9409_9_gram4_right_eq box9409_9_gram5_checked box9409_9_gram6_checked

def box9409_9_gram2 : Tree 12 := .split 4 0x8143403121404310 6 9 (-162505405643905) box9409_9_gram3 box9409_9_gram4
private theorem box9409_9_gram2_checked : box9409_9_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_9_gram2_run box9409_9_gram2_left_eq box9409_9_gram2_right_eq box9409_9_gram3_checked box9409_9_gram4_checked

private def box9409_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram1_right.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_9_gram9_run0 : Option (Grid 12) := box9409_9_gram9_run0Rows.map Grid.ofRows
private theorem box9409_9_gram9_run0_eq : (box9409_9_gram1_right.bind (run row9409Orientation.signs 1 0x9065)) = box9409_9_gram9_run0 := by decide +kernel

private theorem box9409_9_gram9_run : box9409_9_gram1_right.bind (run row9409Orientation.signs 1 0x9065) = box9409_9_gram9_run0 :=
  box9409_9_gram9_run0_eq

def box9409_9_gram9 : Tree 12 := .close 1 0x9065
private theorem box9409_9_gram9_checked : box9409_9_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box9409_9_gram9_run (by decide +kernel)

def box9409_9_gram1 : Tree 12 := .split 18 0x40314380431040314380431040314380431040314380431040314380431086a940314380 5 6 (89979159301593) box9409_9_gram2 box9409_9_gram9
private theorem box9409_9_gram1_checked : box9409_9_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_9_gram1_run box9409_9_gram1_left_eq box9409_9_gram1_right_eq box9409_9_gram2_checked box9409_9_gram9_checked

private def box9409_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram0_right.bind (run row9409Orientation.signs 22 0x403143804310403143804310403143804310403143804310403143804310403143804310b496869440314380))).map Grid.toRows)
private def box9409_9_gram10_run0 : Option (Grid 12) := box9409_9_gram10_run0Rows.map Grid.ofRows
private theorem box9409_9_gram10_run0_eq : (box9409_9_gram0_right.bind (run row9409Orientation.signs 22 0x403143804310403143804310403143804310403143804310403143804310403143804310b496869440314380)) = box9409_9_gram10_run0 := by decide +kernel

private theorem box9409_9_gram10_run : box9409_9_gram0_right.bind (run row9409Orientation.signs 22 0x403143804310403143804310403143804310403143804310403143804310403143804310b496869440314380) = box9409_9_gram10_run0 :=
  box9409_9_gram10_run0_eq

private def box9409_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram10_run0 0 0 5 6 (113205829305604) false).map Grid.toRows)
private def box9409_9_gram10_left : Option (Grid 12) := box9409_9_gram10_leftRows.map Grid.ofRows
private theorem box9409_9_gram10_left_eq : splitChild? row9409Orientation.signs box9409_9_gram10_run0 0 0 5 6 (113205829305604) false = box9409_9_gram10_left := by decide +kernel

private def box9409_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram10_run0 0 0 5 6 (113205829305604) true).map Grid.toRows)
private def box9409_9_gram10_right : Option (Grid 12) := box9409_9_gram10_rightRows.map Grid.ofRows
private theorem box9409_9_gram10_right_eq : splitChild? row9409Orientation.signs box9409_9_gram10_run0 0 0 5 6 (113205829305604) true = box9409_9_gram10_right := by decide +kernel

private def box9409_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram10_left.bind (run row9409Orientation.signs 4 0xa265608481432140))).map Grid.toRows)
private def box9409_9_gram11_run0 : Option (Grid 12) := box9409_9_gram11_run0Rows.map Grid.ofRows
private theorem box9409_9_gram11_run0_eq : (box9409_9_gram10_left.bind (run row9409Orientation.signs 4 0xa265608481432140)) = box9409_9_gram11_run0 := by decide +kernel

private theorem box9409_9_gram11_run : box9409_9_gram10_left.bind (run row9409Orientation.signs 4 0xa265608481432140) = box9409_9_gram11_run0 :=
  box9409_9_gram11_run0_eq

private def box9409_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram11_run0 0 0 6 9 (-72551732516033) false).map Grid.toRows)
private def box9409_9_gram11_left : Option (Grid 12) := box9409_9_gram11_leftRows.map Grid.ofRows
private theorem box9409_9_gram11_left_eq : splitChild? row9409Orientation.signs box9409_9_gram11_run0 0 0 6 9 (-72551732516033) false = box9409_9_gram11_left := by decide +kernel

private def box9409_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram11_run0 0 0 6 9 (-72551732516033) true).map Grid.toRows)
private def box9409_9_gram11_right : Option (Grid 12) := box9409_9_gram11_rightRows.map Grid.ofRows
private theorem box9409_9_gram11_right_eq : splitChild? row9409Orientation.signs box9409_9_gram11_run0 0 0 6 9 (-72551732516033) true = box9409_9_gram11_right := by decide +kernel

private theorem box9409_9_gram12_run : box9409_9_gram11_left.bind (run row9409Orientation.signs 0 0x0) = box9409_9_gram11_left :=
  run_from_zero row9409Orientation.signs 0 box9409_9_gram11_left

private def box9409_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram11_left 0 0 5 6 (68261618083759) false).map Grid.toRows)
private def box9409_9_gram12_left : Option (Grid 12) := box9409_9_gram12_leftRows.map Grid.ofRows
private theorem box9409_9_gram12_left_eq : splitChild? row9409Orientation.signs box9409_9_gram11_left 0 0 5 6 (68261618083759) false = box9409_9_gram12_left := by decide +kernel

private def box9409_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram11_left 0 0 5 6 (68261618083759) true).map Grid.toRows)
private def box9409_9_gram12_right : Option (Grid 12) := box9409_9_gram12_rightRows.map Grid.ofRows
private theorem box9409_9_gram12_right_eq : splitChild? row9409Orientation.signs box9409_9_gram11_left 0 0 5 6 (68261618083759) true = box9409_9_gram12_right := by decide +kernel

private def box9409_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram12_left.bind (run row9409Orientation.signs 5 0xa26565a2a26565a2a265))).map Grid.toRows)
private def box9409_9_gram13_run0 : Option (Grid 12) := box9409_9_gram13_run0Rows.map Grid.ofRows
private theorem box9409_9_gram13_run0_eq : (box9409_9_gram12_left.bind (run row9409Orientation.signs 5 0xa26565a2a26565a2a265)) = box9409_9_gram13_run0 := by decide +kernel

private theorem box9409_9_gram13_run : box9409_9_gram12_left.bind (run row9409Orientation.signs 5 0xa26565a2a26565a2a265) = box9409_9_gram13_run0 :=
  box9409_9_gram13_run0_eq

def box9409_9_gram13 : Tree 12 := .close 5 0xa26565a2a26565a2a265
private theorem box9409_9_gram13_checked : box9409_9_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box9409_9_gram13_run (by decide +kernel)

private theorem box9409_9_gram14_run : box9409_9_gram12_right.bind (run row9409Orientation.signs 0 0x0) = box9409_9_gram12_right :=
  run_from_zero row9409Orientation.signs 0 box9409_9_gram12_right

private def box9409_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram12_right 0 0 6 9 (-95040150798001) false).map Grid.toRows)
private def box9409_9_gram14_left : Option (Grid 12) := box9409_9_gram14_leftRows.map Grid.ofRows
private theorem box9409_9_gram14_left_eq : splitChild? row9409Orientation.signs box9409_9_gram12_right 0 0 6 9 (-95040150798001) false = box9409_9_gram14_left := by decide +kernel

private def box9409_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram12_right 0 0 6 9 (-95040150798001) true).map Grid.toRows)
private def box9409_9_gram14_right : Option (Grid 12) := box9409_9_gram14_rightRows.map Grid.ofRows
private theorem box9409_9_gram14_right_eq : splitChild? row9409Orientation.signs box9409_9_gram12_right 0 0 6 9 (-95040150798001) true = box9409_9_gram14_right := by decide +kernel

private def box9409_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram14_left.bind (run row9409Orientation.signs 2 0xa4b9b496))).map Grid.toRows)
private def box9409_9_gram15_run0 : Option (Grid 12) := box9409_9_gram15_run0Rows.map Grid.ofRows
private theorem box9409_9_gram15_run0_eq : (box9409_9_gram14_left.bind (run row9409Orientation.signs 2 0xa4b9b496)) = box9409_9_gram15_run0 := by decide +kernel

private theorem box9409_9_gram15_run : box9409_9_gram14_left.bind (run row9409Orientation.signs 2 0xa4b9b496) = box9409_9_gram15_run0 :=
  box9409_9_gram15_run0_eq

private def box9409_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram15_run0 0 0 5 6 (90733723694681) false).map Grid.toRows)
private def box9409_9_gram15_left : Option (Grid 12) := box9409_9_gram15_leftRows.map Grid.ofRows
private theorem box9409_9_gram15_left_eq : splitChild? row9409Orientation.signs box9409_9_gram15_run0 0 0 5 6 (90733723694681) false = box9409_9_gram15_left := by decide +kernel

private def box9409_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram15_run0 0 0 5 6 (90733723694681) true).map Grid.toRows)
private def box9409_9_gram15_right : Option (Grid 12) := box9409_9_gram15_rightRows.map Grid.ofRows
private theorem box9409_9_gram15_right_eq : splitChild? row9409Orientation.signs box9409_9_gram15_run0 0 0 5 6 (90733723694681) true = box9409_9_gram15_right := by decide +kernel

private def box9409_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram15_left.bind (run row9409Orientation.signs 4 0x82a982a6a2659265))).map Grid.toRows)
private def box9409_9_gram16_run0 : Option (Grid 12) := box9409_9_gram16_run0Rows.map Grid.ofRows
private theorem box9409_9_gram16_run0_eq : (box9409_9_gram15_left.bind (run row9409Orientation.signs 4 0x82a982a6a2659265)) = box9409_9_gram16_run0 := by decide +kernel

private theorem box9409_9_gram16_run : box9409_9_gram15_left.bind (run row9409Orientation.signs 4 0x82a982a6a2659265) = box9409_9_gram16_run0 :=
  box9409_9_gram16_run0_eq

private def box9409_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram16_run0 0 0 6 9 (-106284359938985) false).map Grid.toRows)
private def box9409_9_gram16_left : Option (Grid 12) := box9409_9_gram16_leftRows.map Grid.ofRows
private theorem box9409_9_gram16_left_eq : splitChild? row9409Orientation.signs box9409_9_gram16_run0 0 0 6 9 (-106284359938985) false = box9409_9_gram16_left := by decide +kernel

private def box9409_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram16_run0 0 0 6 9 (-106284359938985) true).map Grid.toRows)
private def box9409_9_gram16_right : Option (Grid 12) := box9409_9_gram16_rightRows.map Grid.ofRows
private theorem box9409_9_gram16_right_eq : splitChild? row9409Orientation.signs box9409_9_gram16_run0 0 0 6 9 (-106284359938985) true = box9409_9_gram16_right := by decide +kernel

private def box9409_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram16_left.bind (run row9409Orientation.signs 19 0x208482734082874280428241403143212130321042a6a4962174a4b974b982a9b49697659265))).map Grid.toRows)
private def box9409_9_gram17_run0 : Option (Grid 12) := box9409_9_gram17_run0Rows.map Grid.ofRows
private theorem box9409_9_gram17_run0_eq : (box9409_9_gram16_left.bind (run row9409Orientation.signs 19 0x208482734082874280428241403143212130321042a6a4962174a4b974b982a9b49697659265)) = box9409_9_gram17_run0 := by decide +kernel

private theorem box9409_9_gram17_run : box9409_9_gram16_left.bind (run row9409Orientation.signs 19 0x208482734082874280428241403143212130321042a6a4962174a4b974b982a9b49697659265) = box9409_9_gram17_run0 :=
  box9409_9_gram17_run0_eq

def box9409_9_gram17 : Tree 12 := .close 19 0x208482734082874280428241403143212130321042a6a4962174a4b974b982a9b49697659265
private theorem box9409_9_gram17_checked : box9409_9_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box9409_9_gram17_run (by decide +kernel)

private def box9409_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram16_right.bind (run row9409Orientation.signs 9 0x421040a821848172a0626042824142a6a496))).map Grid.toRows)
private def box9409_9_gram18_run0 : Option (Grid 12) := box9409_9_gram18_run0Rows.map Grid.ofRows
private theorem box9409_9_gram18_run0_eq : (box9409_9_gram16_right.bind (run row9409Orientation.signs 9 0x421040a821848172a0626042824142a6a496)) = box9409_9_gram18_run0 := by decide +kernel

private theorem box9409_9_gram18_run : box9409_9_gram16_right.bind (run row9409Orientation.signs 9 0x421040a821848172a0626042824142a6a496) = box9409_9_gram18_run0 :=
  box9409_9_gram18_run0_eq

def box9409_9_gram18 : Tree 12 := .close 9 0x421040a821848172a0626042824142a6a496
private theorem box9409_9_gram18_checked : box9409_9_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box9409_9_gram18_run (by decide +kernel)

def box9409_9_gram16 : Tree 12 := .split 4 0x82a982a6a2659265 6 9 (-106284359938985) box9409_9_gram17 box9409_9_gram18
private theorem box9409_9_gram16_checked : box9409_9_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box9409_9_gram16_run box9409_9_gram16_left_eq box9409_9_gram16_right_eq box9409_9_gram17_checked box9409_9_gram18_checked

private def box9409_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram15_right.bind (run row9409Orientation.signs 19 0x408280428231403121303210218381434382824121303210217474b982a982a69765a2659265))).map Grid.toRows)
private def box9409_9_gram19_run0 : Option (Grid 12) := box9409_9_gram19_run0Rows.map Grid.ofRows
private theorem box9409_9_gram19_run0_eq : (box9409_9_gram15_right.bind (run row9409Orientation.signs 19 0x408280428231403121303210218381434382824121303210217474b982a982a69765a2659265)) = box9409_9_gram19_run0 := by decide +kernel

private theorem box9409_9_gram19_run : box9409_9_gram15_right.bind (run row9409Orientation.signs 19 0x408280428231403121303210218381434382824121303210217474b982a982a69765a2659265) = box9409_9_gram19_run0 :=
  box9409_9_gram19_run0_eq

def box9409_9_gram19 : Tree 12 := .close 19 0x408280428231403121303210218381434382824121303210217474b982a982a69765a2659265
private theorem box9409_9_gram19_checked : box9409_9_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box9409_9_gram19_run (by decide +kernel)

def box9409_9_gram15 : Tree 12 := .split 2 0xa4b9b496 5 6 (90733723694681) box9409_9_gram16 box9409_9_gram19
private theorem box9409_9_gram15_checked : box9409_9_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box9409_9_gram15_run box9409_9_gram15_left_eq box9409_9_gram15_right_eq box9409_9_gram16_checked box9409_9_gram19_checked

private def box9409_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram14_right.bind (run row9409Orientation.signs 14 0x421040a82184a062824182a642a6a49681966084a4b986a9b4968694))).map Grid.toRows)
private def box9409_9_gram20_run0 : Option (Grid 12) := box9409_9_gram20_run0Rows.map Grid.ofRows
private theorem box9409_9_gram20_run0_eq : (box9409_9_gram14_right.bind (run row9409Orientation.signs 14 0x421040a82184a062824182a642a6a49681966084a4b986a9b4968694)) = box9409_9_gram20_run0 := by decide +kernel

private theorem box9409_9_gram20_run : box9409_9_gram14_right.bind (run row9409Orientation.signs 14 0x421040a82184a062824182a642a6a49681966084a4b986a9b4968694) = box9409_9_gram20_run0 :=
  box9409_9_gram20_run0_eq

def box9409_9_gram20 : Tree 12 := .close 14 0x421040a82184a062824182a642a6a49681966084a4b986a9b4968694
private theorem box9409_9_gram20_checked : box9409_9_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box9409_9_gram20_run (by decide +kernel)

def box9409_9_gram14 : Tree 12 := .split 0 0x0 6 9 (-95040150798001) box9409_9_gram15 box9409_9_gram20
private theorem box9409_9_gram14_checked : box9409_9_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box9409_9_gram14_run box9409_9_gram14_left_eq box9409_9_gram14_right_eq box9409_9_gram15_checked box9409_9_gram20_checked

def box9409_9_gram12 : Tree 12 := .split 0 0x0 5 6 (68261618083759) box9409_9_gram13 box9409_9_gram14
private theorem box9409_9_gram12_checked : box9409_9_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box9409_9_gram12_run box9409_9_gram12_left_eq box9409_9_gram12_right_eq box9409_9_gram13_checked box9409_9_gram14_checked

private def box9409_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram11_right.bind (run row9409Orientation.signs 16 0x312021a6a196a986a18661949684a18491849864a4b986a9b496819686949164))).map Grid.toRows)
private def box9409_9_gram21_run0 : Option (Grid 12) := box9409_9_gram21_run0Rows.map Grid.ofRows
private theorem box9409_9_gram21_run0_eq : (box9409_9_gram11_right.bind (run row9409Orientation.signs 16 0x312021a6a196a986a18661949684a18491849864a4b986a9b496819686949164)) = box9409_9_gram21_run0 := by decide +kernel

private theorem box9409_9_gram21_run : box9409_9_gram11_right.bind (run row9409Orientation.signs 16 0x312021a6a196a986a18661949684a18491849864a4b986a9b496819686949164) = box9409_9_gram21_run0 :=
  box9409_9_gram21_run0_eq

def box9409_9_gram21 : Tree 12 := .close 16 0x312021a6a196a986a18661949684a18491849864a4b986a9b496819686949164
private theorem box9409_9_gram21_checked : box9409_9_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box9409_9_gram21_run (by decide +kernel)

def box9409_9_gram11 : Tree 12 := .split 4 0xa265608481432140 6 9 (-72551732516033) box9409_9_gram12 box9409_9_gram21
private theorem box9409_9_gram11_checked : box9409_9_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box9409_9_gram11_run box9409_9_gram11_left_eq box9409_9_gram11_right_eq box9409_9_gram12_checked box9409_9_gram21_checked

private def box9409_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram10_right.bind (run row9409Orientation.signs 30 0x54767654547676545476765474b9547697656574765474b9547697656574765474b99765657450626052657174b99765746560845164546240314310))).map Grid.toRows)
private def box9409_9_gram22_run0 : Option (Grid 12) := box9409_9_gram22_run0Rows.map Grid.ofRows
private theorem box9409_9_gram22_run0_eq : (box9409_9_gram10_right.bind (run row9409Orientation.signs 30 0x54767654547676545476765474b9547697656574765474b9547697656574765474b99765657450626052657174b99765746560845164546240314310)) = box9409_9_gram22_run0 := by decide +kernel

private theorem box9409_9_gram22_run : box9409_9_gram10_right.bind (run row9409Orientation.signs 30 0x54767654547676545476765474b9547697656574765474b9547697656574765474b99765657450626052657174b99765746560845164546240314310) = box9409_9_gram22_run0 :=
  box9409_9_gram22_run0_eq

private def box9409_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram22_run0 0 0 6 9 (-72551732516033) false).map Grid.toRows)
private def box9409_9_gram22_left : Option (Grid 12) := box9409_9_gram22_leftRows.map Grid.ofRows
private theorem box9409_9_gram22_left_eq : splitChild? row9409Orientation.signs box9409_9_gram22_run0 0 0 6 9 (-72551732516033) false = box9409_9_gram22_left := by decide +kernel

private def box9409_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_9_gram22_run0 0 0 6 9 (-72551732516033) true).map Grid.toRows)
private def box9409_9_gram22_right : Option (Grid 12) := box9409_9_gram22_rightRows.map Grid.ofRows
private theorem box9409_9_gram22_right_eq : splitChild? row9409Orientation.signs box9409_9_gram22_run0 0 0 6 9 (-72551732516033) true = box9409_9_gram22_right := by decide +kernel

private def box9409_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram22_left.bind (run row9409Orientation.signs 18 0x8430431040a8a096a486908686a560848654a062854085a65476a2656574765474b99765))).map Grid.toRows)
private def box9409_9_gram23_run0 : Option (Grid 12) := box9409_9_gram23_run0Rows.map Grid.ofRows
private theorem box9409_9_gram23_run0_eq : (box9409_9_gram22_left.bind (run row9409Orientation.signs 18 0x8430431040a8a096a486908686a560848654a062854085a65476a2656574765474b99765)) = box9409_9_gram23_run0 := by decide +kernel

private theorem box9409_9_gram23_run : box9409_9_gram22_left.bind (run row9409Orientation.signs 18 0x8430431040a8a096a486908686a560848654a062854085a65476a2656574765474b99765) = box9409_9_gram23_run0 :=
  box9409_9_gram23_run0_eq

def box9409_9_gram23 : Tree 12 := .close 18 0x8430431040a8a096a486908686a560848654a062854085a65476a2656574765474b99765
private theorem box9409_9_gram23_checked : box9409_9_gram23.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box9409_9_gram23_run (by decide +kernel)

private def box9409_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_9_gram22_right.bind (run row9409Orientation.signs 9 0x509885a69086508665849864856486a98694))).map Grid.toRows)
private def box9409_9_gram24_run0 : Option (Grid 12) := box9409_9_gram24_run0Rows.map Grid.ofRows
private theorem box9409_9_gram24_run0_eq : (box9409_9_gram22_right.bind (run row9409Orientation.signs 9 0x509885a69086508665849864856486a98694)) = box9409_9_gram24_run0 := by decide +kernel

private theorem box9409_9_gram24_run : box9409_9_gram22_right.bind (run row9409Orientation.signs 9 0x509885a69086508665849864856486a98694) = box9409_9_gram24_run0 :=
  box9409_9_gram24_run0_eq

def box9409_9_gram24 : Tree 12 := .close 9 0x509885a69086508665849864856486a98694
private theorem box9409_9_gram24_checked : box9409_9_gram24.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box9409_9_gram24_run (by decide +kernel)

def box9409_9_gram22 : Tree 12 := .split 30 0x54767654547676545476765474b9547697656574765474b9547697656574765474b99765657450626052657174b99765746560845164546240314310 6 9 (-72551732516033) box9409_9_gram23 box9409_9_gram24
private theorem box9409_9_gram22_checked : box9409_9_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box9409_9_gram22_run box9409_9_gram22_left_eq box9409_9_gram22_right_eq box9409_9_gram23_checked box9409_9_gram24_checked

def box9409_9_gram10 : Tree 12 := .split 22 0x403143804310403143804310403143804310403143804310403143804310403143804310b496869440314380 5 6 (113205829305604) box9409_9_gram11 box9409_9_gram22
private theorem box9409_9_gram10_checked : box9409_9_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_9_gram10_run box9409_9_gram10_left_eq box9409_9_gram10_right_eq box9409_9_gram11_checked box9409_9_gram22_checked

def box9409_9_gram0 : Tree 12 := .split 2 0x90425042 6 9 (-117528569079969) box9409_9_gram1 box9409_9_gram10
private theorem box9409_9_gram0_checked : box9409_9_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_9_start = true :=
  Tree.checkToFrom_split_eq box9409_9_gram0_run box9409_9_gram0_left_eq box9409_9_gram0_right_eq box9409_9_gram1_checked box9409_9_gram10_checked

def box9409_9 : CoherenceTree 12 := .box box9409_9_gram0

theorem box9409_9_checked : box9409_9.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box9409_9_gram0)
    box9409_9_start_eq box9409_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

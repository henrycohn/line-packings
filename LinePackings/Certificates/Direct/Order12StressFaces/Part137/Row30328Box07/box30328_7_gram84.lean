module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_7_gram84_run : box30328_7_gram83_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram83_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram83_left

private def box30328_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram83_left 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram84_left : Option (Grid 12) := box30328_7_gram84_leftRows.map Grid.ofRows
private theorem box30328_7_gram84_left_eq : splitChild? row30328Orientation.signs box30328_7_gram83_left 0 0 5 7 (-160155246073441) false = box30328_7_gram84_left := by decide +kernel

private def box30328_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram83_left 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram84_right : Option (Grid 12) := box30328_7_gram84_rightRows.map Grid.ofRows
private theorem box30328_7_gram84_right_eq : splitChild? row30328Orientation.signs box30328_7_gram83_left 0 0 5 7 (-160155246073441) true = box30328_7_gram84_right := by decide +kernel

private def box30328_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram84_left.bind (run row30328Orientation.signs 32 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b5b2a571a5b0a5a072a05172a0ba70a120a0726072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_7_gram85_run0 : Option (Grid 12) := box30328_7_gram85_run0Rows.map Grid.ofRows
private theorem box30328_7_gram85_run0_eq : (box30328_7_gram84_left.bind (run row30328Orientation.signs 32 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b5b2a571a5b0a5a072a05172a0ba70a120a0726072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_7_gram85_run0 := by decide +kernel

private def box30328_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram85_run0.bind (run row30328Orientation.signs 32 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b0))).map Grid.toRows)
private def box30328_7_gram85_run32 : Option (Grid 12) := box30328_7_gram85_run32Rows.map Grid.ofRows
private theorem box30328_7_gram85_run32_eq : (box30328_7_gram85_run0.bind (run row30328Orientation.signs 32 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b0)) = box30328_7_gram85_run32 := by decide +kernel

private def box30328_7_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram85_run32.bind (run row30328Orientation.signs 26 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70))).map Grid.toRows)
private def box30328_7_gram85_run64 : Option (Grid 12) := box30328_7_gram85_run64Rows.map Grid.ofRows
private theorem box30328_7_gram85_run64_eq : (box30328_7_gram85_run32.bind (run row30328Orientation.signs 26 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70)) = box30328_7_gram85_run64 := by decide +kernel

private theorem box30328_7_gram85_run : box30328_7_gram84_left.bind (run row30328Orientation.signs 90 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b5b2a571a5b0a5a072a05172a0ba70a120a0726072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_7_gram85_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b5b2a571a5b0a5a072a05172a0ba70a120a0726072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 box30328_7_gram85_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b0 box30328_7_gram85_run32_eq (box30328_7_gram85_run64_eq))

def box30328_7_gram85 : Tree 12 := .close 90 0x972171b097a0b17091702170712090a721979276907672b571a597a2b0a270a29172a072b271b071a051a1b071b097a072a0ba70a270b1702170712075ba21ba90a750a79276b0a597a2b0a290a270a2a0726072b271a051a1b072a0ba70a27092a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b5b2a571a5b0a5a072a05172a0ba70a120a0726072b052a05172a072b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_7_gram85_checked : box30328_7_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram85_run (by decide +kernel)

private def box30328_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram84_right.bind (run row30328Orientation.signs 7 0xa072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_7_gram86_run0 : Option (Grid 12) := box30328_7_gram86_run0Rows.map Grid.ofRows
private theorem box30328_7_gram86_run0_eq : (box30328_7_gram84_right.bind (run row30328Orientation.signs 7 0xa072a05172b5a1b5b2a572a5ba75)) = box30328_7_gram86_run0 := by decide +kernel

private theorem box30328_7_gram86_run : box30328_7_gram84_right.bind (run row30328Orientation.signs 7 0xa072a05172b5a1b5b2a572a5ba75) = box30328_7_gram86_run0 :=
  box30328_7_gram86_run0_eq

private def box30328_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram86_run0 0 0 0 5 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram86_left : Option (Grid 12) := box30328_7_gram86_leftRows.map Grid.ofRows
private theorem box30328_7_gram86_left_eq : splitChild? row30328Orientation.signs box30328_7_gram86_run0 0 0 0 5 (134803401766387) false = box30328_7_gram86_left := by decide +kernel

private def box30328_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram86_run0 0 0 0 5 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram86_right : Option (Grid 12) := box30328_7_gram86_rightRows.map Grid.ofRows
private theorem box30328_7_gram86_right_eq : splitChild? row30328Orientation.signs box30328_7_gram86_run0 0 0 0 5 (134803401766387) true = box30328_7_gram86_right := by decide +kernel

private def box30328_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram86_left.bind (run row30328Orientation.signs 13 0xa210a0b7b075a072b05272a0b210b0a7a072b052a05172a02150))).map Grid.toRows)
private def box30328_7_gram87_run0 : Option (Grid 12) := box30328_7_gram87_run0Rows.map Grid.ofRows
private theorem box30328_7_gram87_run0_eq : (box30328_7_gram86_left.bind (run row30328Orientation.signs 13 0xa210a0b7b075a072b05272a0b210b0a7a072b052a05172a02150)) = box30328_7_gram87_run0 := by decide +kernel

private theorem box30328_7_gram87_run : box30328_7_gram86_left.bind (run row30328Orientation.signs 13 0xa210a0b7b075a072b05272a0b210b0a7a072b052a05172a02150) = box30328_7_gram87_run0 :=
  box30328_7_gram87_run0_eq

def box30328_7_gram87 : Tree 12 := .close 13 0xa210a0b7b075a072b05272a0b210b0a7a072b052a05172a02150
private theorem box30328_7_gram87_checked : box30328_7_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram87_run (by decide +kernel)

private def box30328_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram86_right.bind (run row30328Orientation.signs 11 0xa07272a072b5b052b210b0a7a05171a5a152b0522150))).map Grid.toRows)
private def box30328_7_gram88_run0 : Option (Grid 12) := box30328_7_gram88_run0Rows.map Grid.ofRows
private theorem box30328_7_gram88_run0_eq : (box30328_7_gram86_right.bind (run row30328Orientation.signs 11 0xa07272a072b5b052b210b0a7a05171a5a152b0522150)) = box30328_7_gram88_run0 := by decide +kernel

private theorem box30328_7_gram88_run : box30328_7_gram86_right.bind (run row30328Orientation.signs 11 0xa07272a072b5b052b210b0a7a05171a5a152b0522150) = box30328_7_gram88_run0 :=
  box30328_7_gram88_run0_eq

private def box30328_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram88_run0 0 0 0 7 (40853768433245) false).map Grid.toRows)
private def box30328_7_gram88_left : Option (Grid 12) := box30328_7_gram88_leftRows.map Grid.ofRows
private theorem box30328_7_gram88_left_eq : splitChild? row30328Orientation.signs box30328_7_gram88_run0 0 0 0 7 (40853768433245) false = box30328_7_gram88_left := by decide +kernel

private def box30328_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram88_run0 0 0 0 7 (40853768433245) true).map Grid.toRows)
private def box30328_7_gram88_right : Option (Grid 12) := box30328_7_gram88_rightRows.map Grid.ofRows
private theorem box30328_7_gram88_right_eq : splitChild? row30328Orientation.signs box30328_7_gram88_run0 0 0 0 7 (40853768433245) true = box30328_7_gram88_right := by decide +kernel

private def box30328_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram88_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_7_gram89_run0 : Option (Grid 12) := box30328_7_gram89_run0Rows.map Grid.ofRows
private theorem box30328_7_gram89_run0_eq : (box30328_7_gram88_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_7_gram89_run0 := by decide +kernel

private theorem box30328_7_gram89_run : box30328_7_gram88_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_7_gram89_run0 :=
  box30328_7_gram89_run0_eq

def box30328_7_gram89 : Tree 12 := .close 3 0x517071507120
private theorem box30328_7_gram89_checked : box30328_7_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram89_run (by decide +kernel)

private def box30328_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram88_right.bind (run row30328Orientation.signs 10 0x70517150712072b5b210b0a771a5a051a120a0b7))).map Grid.toRows)
private def box30328_7_gram90_run0 : Option (Grid 12) := box30328_7_gram90_run0Rows.map Grid.ofRows
private theorem box30328_7_gram90_run0_eq : (box30328_7_gram88_right.bind (run row30328Orientation.signs 10 0x70517150712072b5b210b0a771a5a051a120a0b7)) = box30328_7_gram90_run0 := by decide +kernel

private theorem box30328_7_gram90_run : box30328_7_gram88_right.bind (run row30328Orientation.signs 10 0x70517150712072b5b210b0a771a5a051a120a0b7) = box30328_7_gram90_run0 :=
  box30328_7_gram90_run0_eq

def box30328_7_gram90 : Tree 12 := .close 10 0x70517150712072b5b210b0a771a5a051a120a0b7
private theorem box30328_7_gram90_checked : box30328_7_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram90_run (by decide +kernel)

def box30328_7_gram88 : Tree 12 := .split 11 0xa07272a072b5b052b210b0a7a05171a5a152b0522150 0 7 (40853768433245) box30328_7_gram89 box30328_7_gram90
private theorem box30328_7_gram88_checked : box30328_7_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram88_run box30328_7_gram88_left_eq box30328_7_gram88_right_eq box30328_7_gram89_checked box30328_7_gram90_checked

def box30328_7_gram86 : Tree 12 := .split 7 0xa072a05172b5a1b5b2a572a5ba75 0 5 (134803401766387) box30328_7_gram87 box30328_7_gram88
private theorem box30328_7_gram86_checked : box30328_7_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram86_run box30328_7_gram86_left_eq box30328_7_gram86_right_eq box30328_7_gram87_checked box30328_7_gram88_checked

def box30328_7_gram84 : Tree 12 := .split 0 0x0 5 7 (-160155246073441) box30328_7_gram85 box30328_7_gram86
theorem box30328_7_gram84_checked : box30328_7_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram84_run box30328_7_gram84_left_eq box30328_7_gram84_right_eq box30328_7_gram85_checked box30328_7_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

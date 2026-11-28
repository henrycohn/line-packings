module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box9409_14_start : Option (Grid 12) := box9409_14_startRows.map Grid.ofRows
private theorem box9409_14_start_eq : (some (angleStart row9409Pattern row9409Cuts (208959985835573, 209329421742506))) = box9409_14_start := by decide +kernel

private def box9409_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_start.bind (run row9409Orientation.signs 2 0xb0725042))).map Grid.toRows)
private def box9409_14_gram0_run0 : Option (Grid 12) := box9409_14_gram0_run0Rows.map Grid.ofRows
private theorem box9409_14_gram0_run0_eq : (box9409_14_start.bind (run row9409Orientation.signs 2 0xb0725042)) = box9409_14_gram0_run0 := by decide +kernel

private theorem box9409_14_gram0_run : box9409_14_start.bind (run row9409Orientation.signs 2 0xb0725042) = box9409_14_gram0_run0 :=
  box9409_14_gram0_run0_eq

private def box9409_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram0_run0 0 0 6 9 (-121023470286590) false).map Grid.toRows)
private def box9409_14_gram0_left : Option (Grid 12) := box9409_14_gram0_leftRows.map Grid.ofRows
private theorem box9409_14_gram0_left_eq : splitChild? row9409Orientation.signs box9409_14_gram0_run0 0 0 6 9 (-121023470286590) false = box9409_14_gram0_left := by decide +kernel

private def box9409_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram0_run0 0 0 6 9 (-121023470286590) true).map Grid.toRows)
private def box9409_14_gram0_right : Option (Grid 12) := box9409_14_gram0_rightRows.map Grid.ofRows
private theorem box9409_14_gram0_right_eq : splitChild? row9409Orientation.signs box9409_14_gram0_run0 0 0 6 9 (-121023470286590) true = box9409_14_gram0_right := by decide +kernel

private def box9409_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram0_left.bind (run row9409Orientation.signs 10 0x40314380431040314380431040314380403186a9))).map Grid.toRows)
private def box9409_14_gram1_run0 : Option (Grid 12) := box9409_14_gram1_run0Rows.map Grid.ofRows
private theorem box9409_14_gram1_run0_eq : (box9409_14_gram0_left.bind (run row9409Orientation.signs 10 0x40314380431040314380431040314380403186a9)) = box9409_14_gram1_run0 := by decide +kernel

private theorem box9409_14_gram1_run : box9409_14_gram0_left.bind (run row9409Orientation.signs 10 0x40314380431040314380431040314380403186a9) = box9409_14_gram1_run0 :=
  box9409_14_gram1_run0_eq

private def box9409_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram1_run0 0 0 5 6 (90527862938919) false).map Grid.toRows)
private def box9409_14_gram1_left : Option (Grid 12) := box9409_14_gram1_leftRows.map Grid.ofRows
private theorem box9409_14_gram1_left_eq : splitChild? row9409Orientation.signs box9409_14_gram1_run0 0 0 5 6 (90527862938919) false = box9409_14_gram1_left := by decide +kernel

private def box9409_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram1_run0 0 0 5 6 (90527862938919) true).map Grid.toRows)
private def box9409_14_gram1_right : Option (Grid 12) := box9409_14_gram1_rightRows.map Grid.ofRows
private theorem box9409_14_gram1_right_eq : splitChild? row9409Orientation.signs box9409_14_gram1_run0 0 0 5 6 (90527862938919) true = box9409_14_gram1_right := by decide +kernel

private def box9409_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram1_left.bind (run row9409Orientation.signs 6 0x403143104031438021404310))).map Grid.toRows)
private def box9409_14_gram2_run0 : Option (Grid 12) := box9409_14_gram2_run0Rows.map Grid.ofRows
private theorem box9409_14_gram2_run0_eq : (box9409_14_gram1_left.bind (run row9409Orientation.signs 6 0x403143104031438021404310)) = box9409_14_gram2_run0 := by decide +kernel

private theorem box9409_14_gram2_run : box9409_14_gram1_left.bind (run row9409Orientation.signs 6 0x403143104031438021404310) = box9409_14_gram2_run0 :=
  box9409_14_gram2_run0_eq

private def box9409_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram2_run0 0 0 6 9 (-165176446014548) false).map Grid.toRows)
private def box9409_14_gram2_left : Option (Grid 12) := box9409_14_gram2_leftRows.map Grid.ofRows
private theorem box9409_14_gram2_left_eq : splitChild? row9409Orientation.signs box9409_14_gram2_run0 0 0 6 9 (-165176446014548) false = box9409_14_gram2_left := by decide +kernel

private def box9409_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram2_run0 0 0 6 9 (-165176446014548) true).map Grid.toRows)
private def box9409_14_gram2_right : Option (Grid 12) := box9409_14_gram2_rightRows.map Grid.ofRows
private theorem box9409_14_gram2_right_eq : splitChild? row9409Orientation.signs box9409_14_gram2_run0 0 0 6 9 (-165176446014548) true = box9409_14_gram2_right := by decide +kernel

private def box9409_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram2_left.bind (run row9409Orientation.signs 1 0x9062))).map Grid.toRows)
private def box9409_14_gram3_run0 : Option (Grid 12) := box9409_14_gram3_run0Rows.map Grid.ofRows
private theorem box9409_14_gram3_run0_eq : (box9409_14_gram2_left.bind (run row9409Orientation.signs 1 0x9062)) = box9409_14_gram3_run0 := by decide +kernel

private theorem box9409_14_gram3_run : box9409_14_gram2_left.bind (run row9409Orientation.signs 1 0x9062) = box9409_14_gram3_run0 :=
  box9409_14_gram3_run0_eq

def box9409_14_gram3 : Tree 12 := .close 1 0x9062
private theorem box9409_14_gram3_checked : box9409_14_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram3_run (by decide +kernel)

private def box9409_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram2_right.bind (run row9409Orientation.signs 1 0x9864))).map Grid.toRows)
private def box9409_14_gram4_run0 : Option (Grid 12) := box9409_14_gram4_run0Rows.map Grid.ofRows
private theorem box9409_14_gram4_run0_eq : (box9409_14_gram2_right.bind (run row9409Orientation.signs 1 0x9864)) = box9409_14_gram4_run0 := by decide +kernel

private theorem box9409_14_gram4_run : box9409_14_gram2_right.bind (run row9409Orientation.signs 1 0x9864) = box9409_14_gram4_run0 :=
  box9409_14_gram4_run0_eq

private def box9409_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram4_run0 0 0 5 6 (59653112598814) false).map Grid.toRows)
private def box9409_14_gram4_left : Option (Grid 12) := box9409_14_gram4_leftRows.map Grid.ofRows
private theorem box9409_14_gram4_left_eq : splitChild? row9409Orientation.signs box9409_14_gram4_run0 0 0 5 6 (59653112598814) false = box9409_14_gram4_left := by decide +kernel

private def box9409_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram4_run0 0 0 5 6 (59653112598814) true).map Grid.toRows)
private def box9409_14_gram4_right : Option (Grid 12) := box9409_14_gram4_rightRows.map Grid.ofRows
private theorem box9409_14_gram4_right_eq : splitChild? row9409Orientation.signs box9409_14_gram4_run0 0 0 5 6 (59653112598814) true = box9409_14_gram4_right := by decide +kernel

private def box9409_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram4_left.bind (run row9409Orientation.signs 1 0xa652))).map Grid.toRows)
private def box9409_14_gram5_run0 : Option (Grid 12) := box9409_14_gram5_run0Rows.map Grid.ofRows
private theorem box9409_14_gram5_run0_eq : (box9409_14_gram4_left.bind (run row9409Orientation.signs 1 0xa652)) = box9409_14_gram5_run0 := by decide +kernel

private theorem box9409_14_gram5_run : box9409_14_gram4_left.bind (run row9409Orientation.signs 1 0xa652) = box9409_14_gram5_run0 :=
  box9409_14_gram5_run0_eq

def box9409_14_gram5 : Tree 12 := .close 1 0xa652
private theorem box9409_14_gram5_checked : box9409_14_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram5_run (by decide +kernel)

private def box9409_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram4_right.bind (run row9409Orientation.signs 4 0xa7929765a2659265))).map Grid.toRows)
private def box9409_14_gram6_run0 : Option (Grid 12) := box9409_14_gram6_run0Rows.map Grid.ofRows
private theorem box9409_14_gram6_run0_eq : (box9409_14_gram4_right.bind (run row9409Orientation.signs 4 0xa7929765a2659265)) = box9409_14_gram6_run0 := by decide +kernel

private theorem box9409_14_gram6_run : box9409_14_gram4_right.bind (run row9409Orientation.signs 4 0xa7929765a2659265) = box9409_14_gram6_run0 :=
  box9409_14_gram6_run0_eq

private def box9409_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram6_run0 0 0 6 9 (-143099958150569) false).map Grid.toRows)
private def box9409_14_gram6_left : Option (Grid 12) := box9409_14_gram6_leftRows.map Grid.ofRows
private theorem box9409_14_gram6_left_eq : splitChild? row9409Orientation.signs box9409_14_gram6_run0 0 0 6 9 (-143099958150569) false = box9409_14_gram6_left := by decide +kernel

private def box9409_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram6_run0 0 0 6 9 (-143099958150569) true).map Grid.toRows)
private def box9409_14_gram6_right : Option (Grid 12) := box9409_14_gram6_rightRows.map Grid.ofRows
private theorem box9409_14_gram6_right_eq : splitChild? row9409Orientation.signs box9409_14_gram6_run0 0 0 6 9 (-143099958150569) true = box9409_14_gram6_right := by decide +kernel

private def box9409_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram6_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_14_gram7_run0 : Option (Grid 12) := box9409_14_gram7_run0Rows.map Grid.ofRows
private theorem box9409_14_gram7_run0_eq : (box9409_14_gram6_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_14_gram7_run0 := by decide +kernel

private theorem box9409_14_gram7_run : box9409_14_gram6_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_14_gram7_run0 :=
  box9409_14_gram7_run0_eq

def box9409_14_gram7 : Tree 12 := .close 1 0x9065
private theorem box9409_14_gram7_checked : box9409_14_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram7_run (by decide +kernel)

private def box9409_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram6_right.bind (run row9409Orientation.signs 10 0x42a62174a4b242a6a4b2b27676b9a4b974b9b496))).map Grid.toRows)
private def box9409_14_gram8_run0 : Option (Grid 12) := box9409_14_gram8_run0Rows.map Grid.ofRows
private theorem box9409_14_gram8_run0_eq : (box9409_14_gram6_right.bind (run row9409Orientation.signs 10 0x42a62174a4b242a6a4b2b27676b9a4b974b9b496)) = box9409_14_gram8_run0 := by decide +kernel

private theorem box9409_14_gram8_run : box9409_14_gram6_right.bind (run row9409Orientation.signs 10 0x42a62174a4b242a6a4b2b27676b9a4b974b9b496) = box9409_14_gram8_run0 :=
  box9409_14_gram8_run0_eq

private def box9409_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram8_run0 0 0 5 6 (75090487768866) false).map Grid.toRows)
private def box9409_14_gram8_left : Option (Grid 12) := box9409_14_gram8_leftRows.map Grid.ofRows
private theorem box9409_14_gram8_left_eq : splitChild? row9409Orientation.signs box9409_14_gram8_run0 0 0 5 6 (75090487768866) false = box9409_14_gram8_left := by decide +kernel

private def box9409_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram8_run0 0 0 5 6 (75090487768866) true).map Grid.toRows)
private def box9409_14_gram8_right : Option (Grid 12) := box9409_14_gram8_rightRows.map Grid.ofRows
private theorem box9409_14_gram8_right_eq : splitChild? row9409Orientation.signs box9409_14_gram8_run0 0 0 5 6 (75090487768866) true = box9409_14_gram8_right := by decide +kernel

private def box9409_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram8_left.bind (run row9409Orientation.signs 32 0x704374824382708240824372874280428732703282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a281728742b2a982a982a672a5a975a765a2659265))).map Grid.toRows)
private def box9409_14_gram9_run0 : Option (Grid 12) := box9409_14_gram9_run0Rows.map Grid.ofRows
private theorem box9409_14_gram9_run0_eq : (box9409_14_gram8_left.bind (run row9409Orientation.signs 32 0x704374824382708240824372874280428732703282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a281728742b2a982a982a672a5a975a765a2659265)) = box9409_14_gram9_run0 := by decide +kernel

private def box9409_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram9_run0.bind (run row9409Orientation.signs 5 0x70437482438270824082))).map Grid.toRows)
private def box9409_14_gram9_run32 : Option (Grid 12) := box9409_14_gram9_run32Rows.map Grid.ofRows
private theorem box9409_14_gram9_run32_eq : (box9409_14_gram9_run0.bind (run row9409Orientation.signs 5 0x70437482438270824082)) = box9409_14_gram9_run32 := by decide +kernel

private theorem box9409_14_gram9_run : box9409_14_gram8_left.bind (run row9409Orientation.signs 37 0x704374824382708240824372874280428732703282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a281728742b2a982a982a672a5a975a765a2659265) = box9409_14_gram9_run32 :=
  run_from_eq row9409Orientation.signs 32 5 0x704374824382708240824372874280428732703282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a281728742b2a982a982a672a5a975a765a2659265 box9409_14_gram9_run0_eq (box9409_14_gram9_run32_eq)

def box9409_14_gram9 : Tree 12 := .close 37 0x704374824382708240824372874280428732703282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a281728742b2a982a982a672a5a975a765a2659265
private theorem box9409_14_gram9_checked : box9409_14_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram9_run (by decide +kernel)

private def box9409_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram8_right.bind (run row9409Orientation.signs 16 0x409290824082829082a990a8a098a975a765a092a062904276b982a697659265))).map Grid.toRows)
private def box9409_14_gram10_run0 : Option (Grid 12) := box9409_14_gram10_run0Rows.map Grid.ofRows
private theorem box9409_14_gram10_run0_eq : (box9409_14_gram8_right.bind (run row9409Orientation.signs 16 0x409290824082829082a990a8a098a975a765a092a062904276b982a697659265)) = box9409_14_gram10_run0 := by decide +kernel

private theorem box9409_14_gram10_run : box9409_14_gram8_right.bind (run row9409Orientation.signs 16 0x409290824082829082a990a8a098a975a765a092a062904276b982a697659265) = box9409_14_gram10_run0 :=
  box9409_14_gram10_run0_eq

def box9409_14_gram10 : Tree 12 := .close 16 0x409290824082829082a990a8a098a975a765a092a062904276b982a697659265
private theorem box9409_14_gram10_checked : box9409_14_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram10_run (by decide +kernel)

def box9409_14_gram8 : Tree 12 := .split 10 0x42a62174a4b242a6a4b2b27676b9a4b974b9b496 5 6 (75090487768866) box9409_14_gram9 box9409_14_gram10
private theorem box9409_14_gram8_checked : box9409_14_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram8_run box9409_14_gram8_left_eq box9409_14_gram8_right_eq box9409_14_gram9_checked box9409_14_gram10_checked

def box9409_14_gram6 : Tree 12 := .split 4 0xa7929765a2659265 6 9 (-143099958150569) box9409_14_gram7 box9409_14_gram8
private theorem box9409_14_gram6_checked : box9409_14_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram6_run box9409_14_gram6_left_eq box9409_14_gram6_right_eq box9409_14_gram7_checked box9409_14_gram8_checked

def box9409_14_gram4 : Tree 12 := .split 1 0x9864 5 6 (59653112598814) box9409_14_gram5 box9409_14_gram6
private theorem box9409_14_gram4_checked : box9409_14_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram4_run box9409_14_gram4_left_eq box9409_14_gram4_right_eq box9409_14_gram5_checked box9409_14_gram6_checked

def box9409_14_gram2 : Tree 12 := .split 6 0x403143104031438021404310 6 9 (-165176446014548) box9409_14_gram3 box9409_14_gram4
private theorem box9409_14_gram2_checked : box9409_14_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_14_gram2_run box9409_14_gram2_left_eq box9409_14_gram2_right_eq box9409_14_gram3_checked box9409_14_gram4_checked

private def box9409_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram1_right.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_14_gram11_run0 : Option (Grid 12) := box9409_14_gram11_run0Rows.map Grid.ofRows
private theorem box9409_14_gram11_run0_eq : (box9409_14_gram1_right.bind (run row9409Orientation.signs 1 0x9065)) = box9409_14_gram11_run0 := by decide +kernel

private theorem box9409_14_gram11_run : box9409_14_gram1_right.bind (run row9409Orientation.signs 1 0x9065) = box9409_14_gram11_run0 :=
  box9409_14_gram11_run0_eq

def box9409_14_gram11 : Tree 12 := .close 1 0x9065
private theorem box9409_14_gram11_checked : box9409_14_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram11_run (by decide +kernel)

def box9409_14_gram1 : Tree 12 := .split 10 0x40314380431040314380431040314380403186a9 5 6 (90527862938919) box9409_14_gram2 box9409_14_gram11
private theorem box9409_14_gram1_checked : box9409_14_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_14_gram1_run box9409_14_gram1_left_eq box9409_14_gram1_right_eq box9409_14_gram2_checked box9409_14_gram11_checked

private def box9409_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram0_right.bind (run row9409Orientation.signs 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310916440314380))).map Grid.toRows)
private def box9409_14_gram12_run0 : Option (Grid 12) := box9409_14_gram12_run0Rows.map Grid.ofRows
private theorem box9409_14_gram12_run0_eq : (box9409_14_gram0_right.bind (run row9409Orientation.signs 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310916440314380)) = box9409_14_gram12_run0 := by decide +kernel

private theorem box9409_14_gram12_run : box9409_14_gram0_right.bind (run row9409Orientation.signs 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310916440314380) = box9409_14_gram12_run0 :=
  box9409_14_gram12_run0_eq

private def box9409_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram12_run0 0 0 5 6 (110595550966917) false).map Grid.toRows)
private def box9409_14_gram12_left : Option (Grid 12) := box9409_14_gram12_leftRows.map Grid.ofRows
private theorem box9409_14_gram12_left_eq : splitChild? row9409Orientation.signs box9409_14_gram12_run0 0 0 5 6 (110595550966917) false = box9409_14_gram12_left := by decide +kernel

private def box9409_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram12_run0 0 0 5 6 (110595550966917) true).map Grid.toRows)
private def box9409_14_gram12_right : Option (Grid 12) := box9409_14_gram12_rightRows.map Grid.ofRows
private theorem box9409_14_gram12_right_eq : splitChild? row9409Orientation.signs box9409_14_gram12_run0 0 0 5 6 (110595550966917) true = box9409_14_gram12_right := by decide +kernel

private def box9409_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram12_left.bind (run row9409Orientation.signs 7 0x81434310a2654031438021404310))).map Grid.toRows)
private def box9409_14_gram13_run0 : Option (Grid 12) := box9409_14_gram13_run0Rows.map Grid.ofRows
private theorem box9409_14_gram13_run0_eq : (box9409_14_gram12_left.bind (run row9409Orientation.signs 7 0x81434310a2654031438021404310)) = box9409_14_gram13_run0 := by decide +kernel

private theorem box9409_14_gram13_run : box9409_14_gram12_left.bind (run row9409Orientation.signs 7 0x81434310a2654031438021404310) = box9409_14_gram13_run0 :=
  box9409_14_gram13_run0_eq

private def box9409_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram13_run0 0 0 6 9 (-76870494558632) false).map Grid.toRows)
private def box9409_14_gram13_left : Option (Grid 12) := box9409_14_gram13_leftRows.map Grid.ofRows
private theorem box9409_14_gram13_left_eq : splitChild? row9409Orientation.signs box9409_14_gram13_run0 0 0 6 9 (-76870494558632) false = box9409_14_gram13_left := by decide +kernel

private def box9409_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram13_run0 0 0 6 9 (-76870494558632) true).map Grid.toRows)
private def box9409_14_gram13_right : Option (Grid 12) := box9409_14_gram13_rightRows.map Grid.ofRows
private theorem box9409_14_gram13_right_eq : splitChild? row9409Orientation.signs box9409_14_gram13_run0 0 0 6 9 (-76870494558632) true = box9409_14_gram13_right := by decide +kernel

private theorem box9409_14_gram14_run : box9409_14_gram13_left.bind (run row9409Orientation.signs 0 0x0) = box9409_14_gram13_left :=
  run_from_zero row9409Orientation.signs 0 box9409_14_gram13_left

private def box9409_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram13_left 0 0 5 6 (69686956612813) false).map Grid.toRows)
private def box9409_14_gram14_left : Option (Grid 12) := box9409_14_gram14_leftRows.map Grid.ofRows
private theorem box9409_14_gram14_left_eq : splitChild? row9409Orientation.signs box9409_14_gram13_left 0 0 5 6 (69686956612813) false = box9409_14_gram14_left := by decide +kernel

private def box9409_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram13_left 0 0 5 6 (69686956612813) true).map Grid.toRows)
private def box9409_14_gram14_right : Option (Grid 12) := box9409_14_gram14_rightRows.map Grid.ofRows
private theorem box9409_14_gram14_right_eq : splitChild? row9409Orientation.signs box9409_14_gram13_left 0 0 5 6 (69686956612813) true = box9409_14_gram14_right := by decide +kernel

private def box9409_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9409_14_gram15_run0 : Option (Grid 12) := box9409_14_gram15_run0Rows.map Grid.ofRows
private theorem box9409_14_gram15_run0_eq : (box9409_14_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265)) = box9409_14_gram15_run0 := by decide +kernel

private theorem box9409_14_gram15_run : box9409_14_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265) = box9409_14_gram15_run0 :=
  box9409_14_gram15_run0_eq

def box9409_14_gram15 : Tree 12 := .close 2 0xa652a265
private theorem box9409_14_gram15_checked : box9409_14_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram15_run (by decide +kernel)

private def box9409_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram14_right.bind (run row9409Orientation.signs 1 0x5164))).map Grid.toRows)
private def box9409_14_gram16_run0 : Option (Grid 12) := box9409_14_gram16_run0Rows.map Grid.ofRows
private theorem box9409_14_gram16_run0_eq : (box9409_14_gram14_right.bind (run row9409Orientation.signs 1 0x5164)) = box9409_14_gram16_run0 := by decide +kernel

private theorem box9409_14_gram16_run : box9409_14_gram14_right.bind (run row9409Orientation.signs 1 0x5164) = box9409_14_gram16_run0 :=
  box9409_14_gram16_run0_eq

private def box9409_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram16_run0 0 0 6 9 (-98946982422611) false).map Grid.toRows)
private def box9409_14_gram16_left : Option (Grid 12) := box9409_14_gram16_leftRows.map Grid.ofRows
private theorem box9409_14_gram16_left_eq : splitChild? row9409Orientation.signs box9409_14_gram16_run0 0 0 6 9 (-98946982422611) false = box9409_14_gram16_left := by decide +kernel

private def box9409_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram16_run0 0 0 6 9 (-98946982422611) true).map Grid.toRows)
private def box9409_14_gram16_right : Option (Grid 12) := box9409_14_gram16_rightRows.map Grid.ofRows
private theorem box9409_14_gram16_right_eq : splitChild? row9409Orientation.signs box9409_14_gram16_run0 0 0 6 9 (-98946982422611) true = box9409_14_gram16_right := by decide +kernel

private def box9409_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram16_left.bind (run row9409Orientation.signs 4 0xb19486a9b496a496))).map Grid.toRows)
private def box9409_14_gram17_run0 : Option (Grid 12) := box9409_14_gram17_run0Rows.map Grid.ofRows
private theorem box9409_14_gram17_run0_eq : (box9409_14_gram16_left.bind (run row9409Orientation.signs 4 0xb19486a9b496a496)) = box9409_14_gram17_run0 := by decide +kernel

private theorem box9409_14_gram17_run : box9409_14_gram16_left.bind (run row9409Orientation.signs 4 0xb19486a9b496a496) = box9409_14_gram17_run0 :=
  box9409_14_gram17_run0_eq

private def box9409_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram17_run0 0 0 5 6 (90141253789865) false).map Grid.toRows)
private def box9409_14_gram17_left : Option (Grid 12) := box9409_14_gram17_leftRows.map Grid.ofRows
private theorem box9409_14_gram17_left_eq : splitChild? row9409Orientation.signs box9409_14_gram17_run0 0 0 5 6 (90141253789865) false = box9409_14_gram17_left := by decide +kernel

private def box9409_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram17_run0 0 0 5 6 (90141253789865) true).map Grid.toRows)
private def box9409_14_gram17_right : Option (Grid 12) := box9409_14_gram17_rightRows.map Grid.ofRows
private theorem box9409_14_gram17_right_eq : splitChild? row9409Orientation.signs box9409_14_gram17_run0 0 0 5 6 (90141253789865) true = box9409_14_gram17_right := by decide +kernel

private def box9409_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram17_left.bind (run row9409Orientation.signs 1 0x9765))).map Grid.toRows)
private def box9409_14_gram18_run0 : Option (Grid 12) := box9409_14_gram18_run0Rows.map Grid.ofRows
private theorem box9409_14_gram18_run0_eq : (box9409_14_gram17_left.bind (run row9409Orientation.signs 1 0x9765)) = box9409_14_gram18_run0 := by decide +kernel

private theorem box9409_14_gram18_run : box9409_14_gram17_left.bind (run row9409Orientation.signs 1 0x9765) = box9409_14_gram18_run0 :=
  box9409_14_gram18_run0_eq

private def box9409_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram18_run0 0 0 6 9 (-109985226354601) false).map Grid.toRows)
private def box9409_14_gram18_left : Option (Grid 12) := box9409_14_gram18_leftRows.map Grid.ofRows
private theorem box9409_14_gram18_left_eq : splitChild? row9409Orientation.signs box9409_14_gram18_run0 0 0 6 9 (-109985226354601) false = box9409_14_gram18_left := by decide +kernel

private def box9409_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram18_run0 0 0 6 9 (-109985226354601) true).map Grid.toRows)
private def box9409_14_gram18_right : Option (Grid 12) := box9409_14_gram18_rightRows.map Grid.ofRows
private theorem box9409_14_gram18_right_eq : splitChild? row9409Orientation.signs box9409_14_gram18_run0 0 0 6 9 (-109985226354601) true = box9409_14_gram18_right := by decide +kernel

private def box9409_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram18_left.bind (run row9409Orientation.signs 6 0xa4b2b276a79276b997659265))).map Grid.toRows)
private def box9409_14_gram19_run0 : Option (Grid 12) := box9409_14_gram19_run0Rows.map Grid.ofRows
private theorem box9409_14_gram19_run0_eq : (box9409_14_gram18_left.bind (run row9409Orientation.signs 6 0xa4b2b276a79276b997659265)) = box9409_14_gram19_run0 := by decide +kernel

private theorem box9409_14_gram19_run : box9409_14_gram18_left.bind (run row9409Orientation.signs 6 0xa4b2b276a79276b997659265) = box9409_14_gram19_run0 :=
  box9409_14_gram19_run0_eq

private def box9409_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram19_run0 0 0 5 6 (79914105201339) false).map Grid.toRows)
private def box9409_14_gram19_left : Option (Grid 12) := box9409_14_gram19_leftRows.map Grid.ofRows
private theorem box9409_14_gram19_left_eq : splitChild? row9409Orientation.signs box9409_14_gram19_run0 0 0 5 6 (79914105201339) false = box9409_14_gram19_left := by decide +kernel

private def box9409_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram19_run0 0 0 5 6 (79914105201339) true).map Grid.toRows)
private def box9409_14_gram19_right : Option (Grid 12) := box9409_14_gram19_rightRows.map Grid.ofRows
private theorem box9409_14_gram19_right_eq : splitChild? row9409Orientation.signs box9409_14_gram19_run0 0 0 5 6 (79914105201339) true = box9409_14_gram19_right := by decide +kernel

private def box9409_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram19_left.bind (run row9409Orientation.signs 15 0x421040a82184a0924082a062904282a982a642a6a496a975a765a2659265))).map Grid.toRows)
private def box9409_14_gram20_run0 : Option (Grid 12) := box9409_14_gram20_run0Rows.map Grid.ofRows
private theorem box9409_14_gram20_run0_eq : (box9409_14_gram19_left.bind (run row9409Orientation.signs 15 0x421040a82184a0924082a062904282a982a642a6a496a975a765a2659265)) = box9409_14_gram20_run0 := by decide +kernel

private theorem box9409_14_gram20_run : box9409_14_gram19_left.bind (run row9409Orientation.signs 15 0x421040a82184a0924082a062904282a982a642a6a496a975a765a2659265) = box9409_14_gram20_run0 :=
  box9409_14_gram20_run0_eq

def box9409_14_gram20 : Tree 12 := .close 15 0x421040a82184a0924082a062904282a982a642a6a496a975a765a2659265
private theorem box9409_14_gram20_checked : box9409_14_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram20_run (by decide +kernel)

private def box9409_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram19_right.bind (run row9409Orientation.signs 15 0x40a8a496a975a765a084a092a052904276b942a6a496a975a76597659265))).map Grid.toRows)
private def box9409_14_gram21_run0 : Option (Grid 12) := box9409_14_gram21_run0Rows.map Grid.ofRows
private theorem box9409_14_gram21_run0_eq : (box9409_14_gram19_right.bind (run row9409Orientation.signs 15 0x40a8a496a975a765a084a092a052904276b942a6a496a975a76597659265)) = box9409_14_gram21_run0 := by decide +kernel

private theorem box9409_14_gram21_run : box9409_14_gram19_right.bind (run row9409Orientation.signs 15 0x40a8a496a975a765a084a092a052904276b942a6a496a975a76597659265) = box9409_14_gram21_run0 :=
  box9409_14_gram21_run0_eq

def box9409_14_gram21 : Tree 12 := .close 15 0x40a8a496a975a765a084a092a052904276b942a6a496a975a76597659265
private theorem box9409_14_gram21_checked : box9409_14_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram21_run (by decide +kernel)

def box9409_14_gram19 : Tree 12 := .split 6 0xa4b2b276a79276b997659265 5 6 (79914105201339) box9409_14_gram20 box9409_14_gram21
private theorem box9409_14_gram19_checked : box9409_14_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box9409_14_gram19_run box9409_14_gram19_left_eq box9409_14_gram19_right_eq box9409_14_gram20_checked box9409_14_gram21_checked

private def box9409_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram18_right.bind (run row9409Orientation.signs 11 0xb276b1946084b86476b9ba96b496a496819686949164))).map Grid.toRows)
private def box9409_14_gram22_run0 : Option (Grid 12) := box9409_14_gram22_run0Rows.map Grid.ofRows
private theorem box9409_14_gram22_run0_eq : (box9409_14_gram18_right.bind (run row9409Orientation.signs 11 0xb276b1946084b86476b9ba96b496a496819686949164)) = box9409_14_gram22_run0 := by decide +kernel

private theorem box9409_14_gram22_run : box9409_14_gram18_right.bind (run row9409Orientation.signs 11 0xb276b1946084b86476b9ba96b496a496819686949164) = box9409_14_gram22_run0 :=
  box9409_14_gram22_run0_eq

private def box9409_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram22_run0 0 0 5 6 (79914105201339) false).map Grid.toRows)
private def box9409_14_gram22_left : Option (Grid 12) := box9409_14_gram22_leftRows.map Grid.ofRows
private theorem box9409_14_gram22_left_eq : splitChild? row9409Orientation.signs box9409_14_gram22_run0 0 0 5 6 (79914105201339) false = box9409_14_gram22_left := by decide +kernel

private def box9409_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram22_run0 0 0 5 6 (79914105201339) true).map Grid.toRows)
private def box9409_14_gram22_right : Option (Grid 12) := box9409_14_gram22_rightRows.map Grid.ofRows
private theorem box9409_14_gram22_right_eq : splitChild? row9409Orientation.signs box9409_14_gram22_run0 0 0 5 6 (79914105201339) true = box9409_14_gram22_right := by decide +kernel

private def box9409_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram22_left.bind (run row9409Orientation.signs 32 0x824082a992a840a8986486a2a042804282314031438021303210218481434382823140312130321021848143438282312130321081ba21a6a184a17282ba42a621a6a496a184a4b2a1b2a792a062a15282a65176a765a2659265))).map Grid.toRows)
private def box9409_14_gram23_run0 : Option (Grid 12) := box9409_14_gram23_run0Rows.map Grid.ofRows
private theorem box9409_14_gram23_run0_eq : (box9409_14_gram22_left.bind (run row9409Orientation.signs 32 0x824082a992a840a8986486a2a042804282314031438021303210218481434382823140312130321021848143438282312130321081ba21a6a184a17282ba42a621a6a496a184a4b2a1b2a792a062a15282a65176a765a2659265)) = box9409_14_gram23_run0 := by decide +kernel

private def box9409_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram23_run0.bind (run row9409Orientation.signs 13 0x824082a992a840a8986486a2a042804282314031438021303210))).map Grid.toRows)
private def box9409_14_gram23_run32 : Option (Grid 12) := box9409_14_gram23_run32Rows.map Grid.ofRows
private theorem box9409_14_gram23_run32_eq : (box9409_14_gram23_run0.bind (run row9409Orientation.signs 13 0x824082a992a840a8986486a2a042804282314031438021303210)) = box9409_14_gram23_run32 := by decide +kernel

private theorem box9409_14_gram23_run : box9409_14_gram22_left.bind (run row9409Orientation.signs 45 0x824082a992a840a8986486a2a042804282314031438021303210218481434382823140312130321021848143438282312130321081ba21a6a184a17282ba42a621a6a496a184a4b2a1b2a792a062a15282a65176a765a2659265) = box9409_14_gram23_run32 :=
  run_from_eq row9409Orientation.signs 32 13 0x824082a992a840a8986486a2a042804282314031438021303210218481434382823140312130321021848143438282312130321081ba21a6a184a17282ba42a621a6a496a184a4b2a1b2a792a062a15282a65176a765a2659265 box9409_14_gram23_run0_eq (box9409_14_gram23_run32_eq)

def box9409_14_gram23 : Tree 12 := .close 45 0x824082a992a840a8986486a2a042804282314031438021303210218481434382823140312130321021848143438282312130321081ba21a6a184a17282ba42a621a6a496a184a4b2a1b2a792a062a15282a65176a765a2659265
private theorem box9409_14_gram23_checked : box9409_14_gram23.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram23_run (by decide +kernel)

private def box9409_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram22_right.bind (run row9409Orientation.signs 22 0x421040a821848172a06260528742504242a6a49672a5a975a765a4b2a79282ba76b974b982a69765a2659265))).map Grid.toRows)
private def box9409_14_gram24_run0 : Option (Grid 12) := box9409_14_gram24_run0Rows.map Grid.ofRows
private theorem box9409_14_gram24_run0_eq : (box9409_14_gram22_right.bind (run row9409Orientation.signs 22 0x421040a821848172a06260528742504242a6a49672a5a975a765a4b2a79282ba76b974b982a69765a2659265)) = box9409_14_gram24_run0 := by decide +kernel

private theorem box9409_14_gram24_run : box9409_14_gram22_right.bind (run row9409Orientation.signs 22 0x421040a821848172a06260528742504242a6a49672a5a975a765a4b2a79282ba76b974b982a69765a2659265) = box9409_14_gram24_run0 :=
  box9409_14_gram24_run0_eq

def box9409_14_gram24 : Tree 12 := .close 22 0x421040a821848172a06260528742504242a6a49672a5a975a765a4b2a79282ba76b974b982a69765a2659265
private theorem box9409_14_gram24_checked : box9409_14_gram24.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram24_run (by decide +kernel)

def box9409_14_gram22 : Tree 12 := .split 11 0xb276b1946084b86476b9ba96b496a496819686949164 5 6 (79914105201339) box9409_14_gram23 box9409_14_gram24
private theorem box9409_14_gram22_checked : box9409_14_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram22_run box9409_14_gram22_left_eq box9409_14_gram22_right_eq box9409_14_gram23_checked box9409_14_gram24_checked

def box9409_14_gram18 : Tree 12 := .split 1 0x9765 6 9 (-109985226354601) box9409_14_gram19 box9409_14_gram22
private theorem box9409_14_gram18_checked : box9409_14_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box9409_14_gram18_run box9409_14_gram18_left_eq box9409_14_gram18_right_eq box9409_14_gram19_checked box9409_14_gram22_checked

private def box9409_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram17_right.bind (run row9409Orientation.signs 32 0x20844083438240828042823140312130321042a621848143a4b2438282312130321042a621a6a184a4b28172874282a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164))).map Grid.toRows)
private def box9409_14_gram25_run0 : Option (Grid 12) := box9409_14_gram25_run0Rows.map Grid.ofRows
private theorem box9409_14_gram25_run0_eq : (box9409_14_gram17_right.bind (run row9409Orientation.signs 32 0x20844083438240828042823140312130321042a621848143a4b2438282312130321042a621a6a184a4b28172874282a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164)) = box9409_14_gram25_run0 := by decide +kernel

private def box9409_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram25_run0.bind (run row9409Orientation.signs 14 0x20844083438240828042823140312130321042a621848143a4b24382))).map Grid.toRows)
private def box9409_14_gram25_run32 : Option (Grid 12) := box9409_14_gram25_run32Rows.map Grid.ofRows
private theorem box9409_14_gram25_run32_eq : (box9409_14_gram25_run0.bind (run row9409Orientation.signs 14 0x20844083438240828042823140312130321042a621848143a4b24382)) = box9409_14_gram25_run32 := by decide +kernel

private theorem box9409_14_gram25_run : box9409_14_gram17_right.bind (run row9409Orientation.signs 46 0x20844083438240828042823140312130321042a621848143a4b2438282312130321042a621a6a184a4b28172874282a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164) = box9409_14_gram25_run32 :=
  run_from_eq row9409Orientation.signs 32 14 0x20844083438240828042823140312130321042a621848143a4b2438282312130321042a621a6a184a4b28172874282a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164 box9409_14_gram25_run0_eq (box9409_14_gram25_run32_eq)

def box9409_14_gram25 : Tree 12 := .close 46 0x20844083438240828042823140312130321042a621848143a4b2438282312130321042a621a6a184a4b28172874282a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164
private theorem box9409_14_gram25_checked : box9409_14_gram25.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram25_run (by decide +kernel)

def box9409_14_gram17 : Tree 12 := .split 4 0xb19486a9b496a496 5 6 (90141253789865) box9409_14_gram18 box9409_14_gram25
private theorem box9409_14_gram17_checked : box9409_14_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box9409_14_gram17_run box9409_14_gram17_left_eq box9409_14_gram17_right_eq box9409_14_gram18_checked box9409_14_gram25_checked

private def box9409_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram16_right.bind (run row9409Orientation.signs 7 0x81966084a4b986a9b496a4968694))).map Grid.toRows)
private def box9409_14_gram26_run0 : Option (Grid 12) := box9409_14_gram26_run0Rows.map Grid.ofRows
private theorem box9409_14_gram26_run0_eq : (box9409_14_gram16_right.bind (run row9409Orientation.signs 7 0x81966084a4b986a9b496a4968694)) = box9409_14_gram26_run0 := by decide +kernel

private theorem box9409_14_gram26_run : box9409_14_gram16_right.bind (run row9409Orientation.signs 7 0x81966084a4b986a9b496a4968694) = box9409_14_gram26_run0 :=
  box9409_14_gram26_run0_eq

private def box9409_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram26_run0 0 0 5 6 (90141253789865) false).map Grid.toRows)
private def box9409_14_gram26_left : Option (Grid 12) := box9409_14_gram26_leftRows.map Grid.ofRows
private theorem box9409_14_gram26_left_eq : splitChild? row9409Orientation.signs box9409_14_gram26_run0 0 0 5 6 (90141253789865) false = box9409_14_gram26_left := by decide +kernel

private def box9409_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram26_run0 0 0 5 6 (90141253789865) true).map Grid.toRows)
private def box9409_14_gram26_right : Option (Grid 12) := box9409_14_gram26_rightRows.map Grid.ofRows
private theorem box9409_14_gram26_right_eq : splitChild? row9409Orientation.signs box9409_14_gram26_run0 0 0 5 6 (90141253789865) true = box9409_14_gram26_right := by decide +kernel

private def box9409_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram26_left.bind (run row9409Orientation.signs 26 0x4280824082a642a686a4a480a084a062804240314380608443824031321043828231213032102184823121303210218482a6a265))).map Grid.toRows)
private def box9409_14_gram27_run0 : Option (Grid 12) := box9409_14_gram27_run0Rows.map Grid.ofRows
private theorem box9409_14_gram27_run0_eq : (box9409_14_gram26_left.bind (run row9409Orientation.signs 26 0x4280824082a642a686a4a480a084a062804240314380608443824031321043828231213032102184823121303210218482a6a265)) = box9409_14_gram27_run0 := by decide +kernel

private theorem box9409_14_gram27_run : box9409_14_gram26_left.bind (run row9409Orientation.signs 26 0x4280824082a642a686a4a480a084a062804240314380608443824031321043828231213032102184823121303210218482a6a265) = box9409_14_gram27_run0 :=
  box9409_14_gram27_run0_eq

def box9409_14_gram27 : Tree 12 := .close 26 0x4280824082a642a686a4a480a084a062804240314380608443824031321043828231213032102184823121303210218482a6a265
private theorem box9409_14_gram27_checked : box9409_14_gram27.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram27_run (by decide +kernel)

private def box9409_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram26_right.bind (run row9409Orientation.signs 3 0xa062a2656052))).map Grid.toRows)
private def box9409_14_gram28_run0 : Option (Grid 12) := box9409_14_gram28_run0Rows.map Grid.ofRows
private theorem box9409_14_gram28_run0_eq : (box9409_14_gram26_right.bind (run row9409Orientation.signs 3 0xa062a2656052)) = box9409_14_gram28_run0 := by decide +kernel

private theorem box9409_14_gram28_run : box9409_14_gram26_right.bind (run row9409Orientation.signs 3 0xa062a2656052) = box9409_14_gram28_run0 :=
  box9409_14_gram28_run0_eq

private def box9409_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram28_run0 0 0 6 9 (-87908738490622) false).map Grid.toRows)
private def box9409_14_gram28_left : Option (Grid 12) := box9409_14_gram28_leftRows.map Grid.ofRows
private theorem box9409_14_gram28_left_eq : splitChild? row9409Orientation.signs box9409_14_gram28_run0 0 0 6 9 (-87908738490622) false = box9409_14_gram28_left := by decide +kernel

private def box9409_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram28_run0 0 0 6 9 (-87908738490622) true).map Grid.toRows)
private def box9409_14_gram28_right : Option (Grid 12) := box9409_14_gram28_rightRows.map Grid.ofRows
private theorem box9409_14_gram28_right_eq : splitChild? row9409Orientation.signs box9409_14_gram28_run0 0 0 6 9 (-87908738490622) true = box9409_14_gram28_right := by decide +kernel

private def box9409_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram28_left.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496))).map Grid.toRows)
private def box9409_14_gram29_run0 : Option (Grid 12) := box9409_14_gram29_run0Rows.map Grid.ofRows
private theorem box9409_14_gram29_run0_eq : (box9409_14_gram28_left.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496)) = box9409_14_gram29_run0 := by decide +kernel

private theorem box9409_14_gram29_run : box9409_14_gram28_left.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496) = box9409_14_gram29_run0 :=
  box9409_14_gram29_run0_eq

def box9409_14_gram29 : Tree 12 := .close 5 0x40a8a496a4b9ba96b496
private theorem box9409_14_gram29_checked : box9409_14_gram29.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram29_run (by decide +kernel)

private def box9409_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram28_right.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496))).map Grid.toRows)
private def box9409_14_gram30_run0 : Option (Grid 12) := box9409_14_gram30_run0Rows.map Grid.ofRows
private theorem box9409_14_gram30_run0_eq : (box9409_14_gram28_right.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496)) = box9409_14_gram30_run0 := by decide +kernel

private theorem box9409_14_gram30_run : box9409_14_gram28_right.bind (run row9409Orientation.signs 5 0x40a8a496a4b9ba96b496) = box9409_14_gram30_run0 :=
  box9409_14_gram30_run0_eq

def box9409_14_gram30 : Tree 12 := .close 5 0x40a8a496a4b9ba96b496
private theorem box9409_14_gram30_checked : box9409_14_gram30.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram30_run (by decide +kernel)

def box9409_14_gram28 : Tree 12 := .split 3 0xa062a2656052 6 9 (-87908738490622) box9409_14_gram29 box9409_14_gram30
private theorem box9409_14_gram28_checked : box9409_14_gram28.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram28_run box9409_14_gram28_left_eq box9409_14_gram28_right_eq box9409_14_gram29_checked box9409_14_gram30_checked

def box9409_14_gram26 : Tree 12 := .split 7 0x81966084a4b986a9b496a4968694 5 6 (90141253789865) box9409_14_gram27 box9409_14_gram28
private theorem box9409_14_gram26_checked : box9409_14_gram26.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram26_run box9409_14_gram26_left_eq box9409_14_gram26_right_eq box9409_14_gram27_checked box9409_14_gram28_checked

def box9409_14_gram16 : Tree 12 := .split 1 0x5164 6 9 (-98946982422611) box9409_14_gram17 box9409_14_gram26
private theorem box9409_14_gram16_checked : box9409_14_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram16_run box9409_14_gram16_left_eq box9409_14_gram16_right_eq box9409_14_gram17_checked box9409_14_gram26_checked

def box9409_14_gram14 : Tree 12 := .split 0 0x0 5 6 (69686956612813) box9409_14_gram15 box9409_14_gram16
private theorem box9409_14_gram14_checked : box9409_14_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box9409_14_gram14_run box9409_14_gram14_left_eq box9409_14_gram14_right_eq box9409_14_gram15_checked box9409_14_gram16_checked

private def box9409_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram13_right.bind (run row9409Orientation.signs 19 0x208440834382408282312130321021b882a642a68196a486b276b194b86486a9b49686949164))).map Grid.toRows)
private def box9409_14_gram31_run0 : Option (Grid 12) := box9409_14_gram31_run0Rows.map Grid.ofRows
private theorem box9409_14_gram31_run0_eq : (box9409_14_gram13_right.bind (run row9409Orientation.signs 19 0x208440834382408282312130321021b882a642a68196a486b276b194b86486a9b49686949164)) = box9409_14_gram31_run0 := by decide +kernel

private theorem box9409_14_gram31_run : box9409_14_gram13_right.bind (run row9409Orientation.signs 19 0x208440834382408282312130321021b882a642a68196a486b276b194b86486a9b49686949164) = box9409_14_gram31_run0 :=
  box9409_14_gram31_run0_eq

def box9409_14_gram31 : Tree 12 := .close 19 0x208440834382408282312130321021b882a642a68196a486b276b194b86486a9b49686949164
private theorem box9409_14_gram31_checked : box9409_14_gram31.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram31_run (by decide +kernel)

def box9409_14_gram13 : Tree 12 := .split 7 0x81434310a2654031438021404310 6 9 (-76870494558632) box9409_14_gram14 box9409_14_gram31
private theorem box9409_14_gram13_checked : box9409_14_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box9409_14_gram13_run box9409_14_gram13_left_eq box9409_14_gram13_right_eq box9409_14_gram14_checked box9409_14_gram31_checked

private def box9409_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram12_right.bind (run row9409Orientation.signs 31 0xa06250625476b276608486547654825440314380214054767654403143805476a26565747654403174b9547697656574437274b99765b465746576526052))).map Grid.toRows)
private def box9409_14_gram32_run0 : Option (Grid 12) := box9409_14_gram32_run0Rows.map Grid.ofRows
private theorem box9409_14_gram32_run0_eq : (box9409_14_gram12_right.bind (run row9409Orientation.signs 31 0xa06250625476b276608486547654825440314380214054767654403143805476a26565747654403174b9547697656574437274b99765b465746576526052)) = box9409_14_gram32_run0 := by decide +kernel

private theorem box9409_14_gram32_run : box9409_14_gram12_right.bind (run row9409Orientation.signs 31 0xa06250625476b276608486547654825440314380214054767654403143805476a26565747654403174b9547697656574437274b99765b465746576526052) = box9409_14_gram32_run0 :=
  box9409_14_gram32_run0_eq

private def box9409_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram32_run0 0 0 6 9 (-76870494558632) false).map Grid.toRows)
private def box9409_14_gram32_left : Option (Grid 12) := box9409_14_gram32_leftRows.map Grid.ofRows
private theorem box9409_14_gram32_left_eq : splitChild? row9409Orientation.signs box9409_14_gram32_run0 0 0 6 9 (-76870494558632) false = box9409_14_gram32_left := by decide +kernel

private def box9409_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_14_gram32_run0 0 0 6 9 (-76870494558632) true).map Grid.toRows)
private def box9409_14_gram32_right : Option (Grid 12) := box9409_14_gram32_rightRows.map Grid.ofRows
private theorem box9409_14_gram32_right_eq : splitChild? row9409Orientation.signs box9409_14_gram32_run0 0 0 6 9 (-76870494558632) true = box9409_14_gram32_right := by decide +kernel

private def box9409_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram32_left.bind (run row9409Orientation.signs 25 0x823182402130321082a6427686a5218486547654825481728542854082a982a654764276a265926565748764765474b99765))).map Grid.toRows)
private def box9409_14_gram33_run0 : Option (Grid 12) := box9409_14_gram33_run0Rows.map Grid.ofRows
private theorem box9409_14_gram33_run0_eq : (box9409_14_gram32_left.bind (run row9409Orientation.signs 25 0x823182402130321082a6427686a5218486547654825481728542854082a982a654764276a265926565748764765474b99765)) = box9409_14_gram33_run0 := by decide +kernel

private theorem box9409_14_gram33_run : box9409_14_gram32_left.bind (run row9409Orientation.signs 25 0x823182402130321082a6427686a5218486547654825481728542854082a982a654764276a265926565748764765474b99765) = box9409_14_gram33_run0 :=
  box9409_14_gram33_run0_eq

def box9409_14_gram33 : Tree 12 := .close 25 0x823182402130321082a6427686a5218486547654825481728542854082a982a654764276a265926565748764765474b99765
private theorem box9409_14_gram33_checked : box9409_14_gram33.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box9409_14_gram33_run (by decide +kernel)

private def box9409_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_14_gram32_right.bind (run row9409Orientation.signs 19 0xba42a480b280a0b8b0a8b09882a6a096a486908696b46084b8649864904186a9b49686949164))).map Grid.toRows)
private def box9409_14_gram34_run0 : Option (Grid 12) := box9409_14_gram34_run0Rows.map Grid.ofRows
private theorem box9409_14_gram34_run0_eq : (box9409_14_gram32_right.bind (run row9409Orientation.signs 19 0xba42a480b280a0b8b0a8b09882a6a096a486908696b46084b8649864904186a9b49686949164)) = box9409_14_gram34_run0 := by decide +kernel

private theorem box9409_14_gram34_run : box9409_14_gram32_right.bind (run row9409Orientation.signs 19 0xba42a480b280a0b8b0a8b09882a6a096a486908696b46084b8649864904186a9b49686949164) = box9409_14_gram34_run0 :=
  box9409_14_gram34_run0_eq

def box9409_14_gram34 : Tree 12 := .close 19 0xba42a480b280a0b8b0a8b09882a6a096a486908696b46084b8649864904186a9b49686949164
private theorem box9409_14_gram34_checked : box9409_14_gram34.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box9409_14_gram34_run (by decide +kernel)

def box9409_14_gram32 : Tree 12 := .split 31 0xa06250625476b276608486547654825440314380214054767654403143805476a26565747654403174b9547697656574437274b99765b465746576526052 6 9 (-76870494558632) box9409_14_gram33 box9409_14_gram34
private theorem box9409_14_gram32_checked : box9409_14_gram32.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram32_run box9409_14_gram32_left_eq box9409_14_gram32_right_eq box9409_14_gram33_checked box9409_14_gram34_checked

def box9409_14_gram12 : Tree 12 := .split 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310916440314380 5 6 (110595550966917) box9409_14_gram13 box9409_14_gram32
private theorem box9409_14_gram12_checked : box9409_14_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_14_gram12_run box9409_14_gram12_left_eq box9409_14_gram12_right_eq box9409_14_gram13_checked box9409_14_gram32_checked

def box9409_14_gram0 : Tree 12 := .split 2 0xb0725042 6 9 (-121023470286590) box9409_14_gram1 box9409_14_gram12
private theorem box9409_14_gram0_checked : box9409_14_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_14_start = true :=
  Tree.checkToFrom_split_eq box9409_14_gram0_run box9409_14_gram0_left_eq box9409_14_gram0_right_eq box9409_14_gram1_checked box9409_14_gram12_checked

def box9409_14 : CoherenceTree 12 := .box box9409_14_gram0

theorem box9409_14_checked : box9409_14.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9409_14_gram0)
    box9409_14_start_eq box9409_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

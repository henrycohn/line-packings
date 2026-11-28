module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box9409_13_start : Option (Grid 12) := box9409_13_startRows.map Grid.ofRows
private theorem box9409_13_start_eq : (some (angleStart row9409Pattern row9409Cuts (208590549928640, 208959985835573))) = box9409_13_start := by decide +kernel

private def box9409_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_start.bind (run row9409Orientation.signs 2 0xb0725042))).map Grid.toRows)
private def box9409_13_gram0_run0 : Option (Grid 12) := box9409_13_gram0_run0Rows.map Grid.ofRows
private theorem box9409_13_gram0_run0_eq : (box9409_13_start.bind (run row9409Orientation.signs 2 0xb0725042)) = box9409_13_gram0_run0 := by decide +kernel

private theorem box9409_13_gram0_run : box9409_13_start.bind (run row9409Orientation.signs 2 0xb0725042) = box9409_13_gram0_run0 :=
  box9409_13_gram0_run0_eq

private def box9409_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram0_run0 0 0 6 9 (-120321873988821) false).map Grid.toRows)
private def box9409_13_gram0_left : Option (Grid 12) := box9409_13_gram0_leftRows.map Grid.ofRows
private theorem box9409_13_gram0_left_eq : splitChild? row9409Orientation.signs box9409_13_gram0_run0 0 0 6 9 (-120321873988821) false = box9409_13_gram0_left := by decide +kernel

private def box9409_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram0_run0 0 0 6 9 (-120321873988821) true).map Grid.toRows)
private def box9409_13_gram0_right : Option (Grid 12) := box9409_13_gram0_rightRows.map Grid.ofRows
private theorem box9409_13_gram0_right_eq : splitChild? row9409Orientation.signs box9409_13_gram0_run0 0 0 6 9 (-120321873988821) true = box9409_13_gram0_right := by decide +kernel

private def box9409_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram0_left.bind (run row9409Orientation.signs 12 0x4031438043104031438043104031438043104031438086a9))).map Grid.toRows)
private def box9409_13_gram1_run0 : Option (Grid 12) := box9409_13_gram1_run0Rows.map Grid.ofRows
private theorem box9409_13_gram1_run0_eq : (box9409_13_gram0_left.bind (run row9409Orientation.signs 12 0x4031438043104031438043104031438043104031438086a9)) = box9409_13_gram1_run0 := by decide +kernel

private theorem box9409_13_gram1_run : box9409_13_gram0_left.bind (run row9409Orientation.signs 12 0x4031438043104031438043104031438043104031438086a9) = box9409_13_gram1_run0 :=
  box9409_13_gram1_run0_eq

private def box9409_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram1_run0 0 0 5 6 (90449076803931) false).map Grid.toRows)
private def box9409_13_gram1_left : Option (Grid 12) := box9409_13_gram1_leftRows.map Grid.ofRows
private theorem box9409_13_gram1_left_eq : splitChild? row9409Orientation.signs box9409_13_gram1_run0 0 0 5 6 (90449076803931) false = box9409_13_gram1_left := by decide +kernel

private def box9409_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram1_run0 0 0 5 6 (90449076803931) true).map Grid.toRows)
private def box9409_13_gram1_right : Option (Grid 12) := box9409_13_gram1_rightRows.map Grid.ofRows
private theorem box9409_13_gram1_right_eq : splitChild? row9409Orientation.signs box9409_13_gram1_run0 0 0 5 6 (90449076803931) true = box9409_13_gram1_right := by decide +kernel

private def box9409_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram1_left.bind (run row9409Orientation.signs 6 0x403121404310403143804310))).map Grid.toRows)
private def box9409_13_gram2_run0 : Option (Grid 12) := box9409_13_gram2_run0Rows.map Grid.ofRows
private theorem box9409_13_gram2_run0_eq : (box9409_13_gram1_left.bind (run row9409Orientation.signs 6 0x403121404310403143804310)) = box9409_13_gram2_run0 := by decide +kernel

private theorem box9409_13_gram2_run : box9409_13_gram1_left.bind (run row9409Orientation.signs 6 0x403121404310403143804310) = box9409_13_gram2_run0 :=
  box9409_13_gram2_run0_eq

private def box9409_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram2_run0 0 0 6 9 (-164640929912197) false).map Grid.toRows)
private def box9409_13_gram2_left : Option (Grid 12) := box9409_13_gram2_leftRows.map Grid.ofRows
private theorem box9409_13_gram2_left_eq : splitChild? row9409Orientation.signs box9409_13_gram2_run0 0 0 6 9 (-164640929912197) false = box9409_13_gram2_left := by decide +kernel

private def box9409_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram2_run0 0 0 6 9 (-164640929912197) true).map Grid.toRows)
private def box9409_13_gram2_right : Option (Grid 12) := box9409_13_gram2_rightRows.map Grid.ofRows
private theorem box9409_13_gram2_right_eq : splitChild? row9409Orientation.signs box9409_13_gram2_run0 0 0 6 9 (-164640929912197) true = box9409_13_gram2_right := by decide +kernel

private def box9409_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram2_left.bind (run row9409Orientation.signs 1 0x9062))).map Grid.toRows)
private def box9409_13_gram3_run0 : Option (Grid 12) := box9409_13_gram3_run0Rows.map Grid.ofRows
private theorem box9409_13_gram3_run0_eq : (box9409_13_gram2_left.bind (run row9409Orientation.signs 1 0x9062)) = box9409_13_gram3_run0 := by decide +kernel

private theorem box9409_13_gram3_run : box9409_13_gram2_left.bind (run row9409Orientation.signs 1 0x9062) = box9409_13_gram3_run0 :=
  box9409_13_gram3_run0_eq

def box9409_13_gram3 : Tree 12 := .close 1 0x9062
private theorem box9409_13_gram3_checked : box9409_13_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram3_run (by decide +kernel)

private def box9409_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram2_right.bind (run row9409Orientation.signs 1 0x9864))).map Grid.toRows)
private def box9409_13_gram4_run0 : Option (Grid 12) := box9409_13_gram4_run0Rows.map Grid.ofRows
private theorem box9409_13_gram4_run0_eq : (box9409_13_gram2_right.bind (run row9409Orientation.signs 1 0x9864)) = box9409_13_gram4_run0 := by decide +kernel

private theorem box9409_13_gram4_run : box9409_13_gram2_right.bind (run row9409Orientation.signs 1 0x9864) = box9409_13_gram4_run0 :=
  box9409_13_gram4_run0_eq

private def box9409_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram4_run0 0 0 5 6 (59065684453129) false).map Grid.toRows)
private def box9409_13_gram4_left : Option (Grid 12) := box9409_13_gram4_leftRows.map Grid.ofRows
private theorem box9409_13_gram4_left_eq : splitChild? row9409Orientation.signs box9409_13_gram4_run0 0 0 5 6 (59065684453129) false = box9409_13_gram4_left := by decide +kernel

private def box9409_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram4_run0 0 0 5 6 (59065684453129) true).map Grid.toRows)
private def box9409_13_gram4_right : Option (Grid 12) := box9409_13_gram4_rightRows.map Grid.ofRows
private theorem box9409_13_gram4_right_eq : splitChild? row9409Orientation.signs box9409_13_gram4_run0 0 0 5 6 (59065684453129) true = box9409_13_gram4_right := by decide +kernel

private def box9409_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram4_left.bind (run row9409Orientation.signs 1 0xa652))).map Grid.toRows)
private def box9409_13_gram5_run0 : Option (Grid 12) := box9409_13_gram5_run0Rows.map Grid.ofRows
private theorem box9409_13_gram5_run0_eq : (box9409_13_gram4_left.bind (run row9409Orientation.signs 1 0xa652)) = box9409_13_gram5_run0 := by decide +kernel

private theorem box9409_13_gram5_run : box9409_13_gram4_left.bind (run row9409Orientation.signs 1 0xa652) = box9409_13_gram5_run0 :=
  box9409_13_gram5_run0_eq

def box9409_13_gram5 : Tree 12 := .close 1 0xa652
private theorem box9409_13_gram5_checked : box9409_13_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram5_run (by decide +kernel)

private def box9409_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram4_right.bind (run row9409Orientation.signs 2 0x9765a265))).map Grid.toRows)
private def box9409_13_gram6_run0 : Option (Grid 12) := box9409_13_gram6_run0Rows.map Grid.ofRows
private theorem box9409_13_gram6_run0_eq : (box9409_13_gram4_right.bind (run row9409Orientation.signs 2 0x9765a265)) = box9409_13_gram6_run0 := by decide +kernel

private theorem box9409_13_gram6_run : box9409_13_gram4_right.bind (run row9409Orientation.signs 2 0x9765a265) = box9409_13_gram6_run0 :=
  box9409_13_gram6_run0_eq

private def box9409_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram6_run0 0 0 6 9 (-142481401950509) false).map Grid.toRows)
private def box9409_13_gram6_left : Option (Grid 12) := box9409_13_gram6_leftRows.map Grid.ofRows
private theorem box9409_13_gram6_left_eq : splitChild? row9409Orientation.signs box9409_13_gram6_run0 0 0 6 9 (-142481401950509) false = box9409_13_gram6_left := by decide +kernel

private def box9409_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram6_run0 0 0 6 9 (-142481401950509) true).map Grid.toRows)
private def box9409_13_gram6_right : Option (Grid 12) := box9409_13_gram6_rightRows.map Grid.ofRows
private theorem box9409_13_gram6_right_eq : splitChild? row9409Orientation.signs box9409_13_gram6_run0 0 0 6 9 (-142481401950509) true = box9409_13_gram6_right := by decide +kernel

private def box9409_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram6_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_13_gram7_run0 : Option (Grid 12) := box9409_13_gram7_run0Rows.map Grid.ofRows
private theorem box9409_13_gram7_run0_eq : (box9409_13_gram6_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_13_gram7_run0 := by decide +kernel

private theorem box9409_13_gram7_run : box9409_13_gram6_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_13_gram7_run0 :=
  box9409_13_gram7_run0_eq

def box9409_13_gram7 : Tree 12 := .close 1 0x9065
private theorem box9409_13_gram7_checked : box9409_13_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram7_run (by decide +kernel)

private def box9409_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram6_right.bind (run row9409Orientation.signs 8 0x42a6a4b242a6a4b2b27676b9a4b9b496))).map Grid.toRows)
private def box9409_13_gram8_run0 : Option (Grid 12) := box9409_13_gram8_run0Rows.map Grid.ofRows
private theorem box9409_13_gram8_run0_eq : (box9409_13_gram6_right.bind (run row9409Orientation.signs 8 0x42a6a4b242a6a4b2b27676b9a4b9b496)) = box9409_13_gram8_run0 := by decide +kernel

private theorem box9409_13_gram8_run : box9409_13_gram6_right.bind (run row9409Orientation.signs 8 0x42a6a4b242a6a4b2b27676b9a4b9b496) = box9409_13_gram8_run0 :=
  box9409_13_gram8_run0_eq

private def box9409_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram8_run0 0 0 5 6 (74757380628530) false).map Grid.toRows)
private def box9409_13_gram8_left : Option (Grid 12) := box9409_13_gram8_leftRows.map Grid.ofRows
private theorem box9409_13_gram8_left_eq : splitChild? row9409Orientation.signs box9409_13_gram8_run0 0 0 5 6 (74757380628530) false = box9409_13_gram8_left := by decide +kernel

private def box9409_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram8_run0 0 0 5 6 (74757380628530) true).map Grid.toRows)
private def box9409_13_gram8_right : Option (Grid 12) := box9409_13_gram8_rightRows.map Grid.ofRows
private theorem box9409_13_gram8_right_eq : splitChild? row9409Orientation.signs box9409_13_gram8_run0 0 0 5 6 (74757380628530) true = box9409_13_gram8_right := by decide +kernel

private def box9409_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram8_left.bind (run row9409Orientation.signs 32 0x70437482438270824082437287428042873282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a2a7928172874276b974b9b2a982a982a69765a2659265))).map Grid.toRows)
private def box9409_13_gram9_run0 : Option (Grid 12) := box9409_13_gram9_run0Rows.map Grid.ofRows
private theorem box9409_13_gram9_run0_eq : (box9409_13_gram8_left.bind (run row9409Orientation.signs 32 0x70437482438270824082437287428042873282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a2a7928172874276b974b9b2a982a982a69765a2659265)) = box9409_13_gram9_run0 := by decide +kernel

private def box9409_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram9_run0.bind (run row9409Orientation.signs 5 0x70437482438270824082))).map Grid.toRows)
private def box9409_13_gram9_run32 : Option (Grid 12) := box9409_13_gram9_run32Rows.map Grid.ofRows
private theorem box9409_13_gram9_run32_eq : (box9409_13_gram9_run0.bind (run row9409Orientation.signs 5 0x70437482438270824082)) = box9409_13_gram9_run32 := by decide +kernel

private theorem box9409_13_gram9_run : box9409_13_gram8_left.bind (run row9409Orientation.signs 37 0x70437482438270824082437287428042873282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a2a7928172874276b974b9b2a982a982a69765a2659265) = box9409_13_gram9_run32 :=
  run_from_eq row9409Orientation.signs 32 5 0x70437482438270824082437287428042873282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a2a7928172874276b974b9b2a982a982a69765a2659265 box9409_13_gram9_run0_eq (box9409_13_gram9_run32_eq)

def box9409_13_gram9 : Tree 12 := .close 37 0x70437482438270824082437287428042873282314031432121308120321074b982a942a672a5a975a765976592652184a4b265a2a7928172874276b974b9b2a982a982a69765a2659265
private theorem box9409_13_gram9_checked : box9409_13_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram9_run (by decide +kernel)

private def box9409_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram8_right.bind (run row9409Orientation.signs 20 0x4092908240828042829082a980a990a8a098a975a765a792a092a062904276b982a69765a2659265))).map Grid.toRows)
private def box9409_13_gram10_run0 : Option (Grid 12) := box9409_13_gram10_run0Rows.map Grid.ofRows
private theorem box9409_13_gram10_run0_eq : (box9409_13_gram8_right.bind (run row9409Orientation.signs 20 0x4092908240828042829082a980a990a8a098a975a765a792a092a062904276b982a69765a2659265)) = box9409_13_gram10_run0 := by decide +kernel

private theorem box9409_13_gram10_run : box9409_13_gram8_right.bind (run row9409Orientation.signs 20 0x4092908240828042829082a980a990a8a098a975a765a792a092a062904276b982a69765a2659265) = box9409_13_gram10_run0 :=
  box9409_13_gram10_run0_eq

def box9409_13_gram10 : Tree 12 := .close 20 0x4092908240828042829082a980a990a8a098a975a765a792a092a062904276b982a69765a2659265
private theorem box9409_13_gram10_checked : box9409_13_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box9409_13_gram10_run (by decide +kernel)

def box9409_13_gram8 : Tree 12 := .split 8 0x42a6a4b242a6a4b2b27676b9a4b9b496 5 6 (74757380628530) box9409_13_gram9 box9409_13_gram10
private theorem box9409_13_gram8_checked : box9409_13_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box9409_13_gram8_run box9409_13_gram8_left_eq box9409_13_gram8_right_eq box9409_13_gram9_checked box9409_13_gram10_checked

def box9409_13_gram6 : Tree 12 := .split 2 0x9765a265 6 9 (-142481401950509) box9409_13_gram7 box9409_13_gram8
private theorem box9409_13_gram6_checked : box9409_13_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_13_gram6_run box9409_13_gram6_left_eq box9409_13_gram6_right_eq box9409_13_gram7_checked box9409_13_gram8_checked

def box9409_13_gram4 : Tree 12 := .split 1 0x9864 5 6 (59065684453129) box9409_13_gram5 box9409_13_gram6
private theorem box9409_13_gram4_checked : box9409_13_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_13_gram4_run box9409_13_gram4_left_eq box9409_13_gram4_right_eq box9409_13_gram5_checked box9409_13_gram6_checked

def box9409_13_gram2 : Tree 12 := .split 6 0x403121404310403143804310 6 9 (-164640929912197) box9409_13_gram3 box9409_13_gram4
private theorem box9409_13_gram2_checked : box9409_13_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_13_gram2_run box9409_13_gram2_left_eq box9409_13_gram2_right_eq box9409_13_gram3_checked box9409_13_gram4_checked

private def box9409_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram1_right.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_13_gram11_run0 : Option (Grid 12) := box9409_13_gram11_run0Rows.map Grid.ofRows
private theorem box9409_13_gram11_run0_eq : (box9409_13_gram1_right.bind (run row9409Orientation.signs 1 0x9065)) = box9409_13_gram11_run0 := by decide +kernel

private theorem box9409_13_gram11_run : box9409_13_gram1_right.bind (run row9409Orientation.signs 1 0x9065) = box9409_13_gram11_run0 :=
  box9409_13_gram11_run0_eq

def box9409_13_gram11 : Tree 12 := .close 1 0x9065
private theorem box9409_13_gram11_checked : box9409_13_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box9409_13_gram11_run (by decide +kernel)

def box9409_13_gram1 : Tree 12 := .split 12 0x4031438043104031438043104031438043104031438086a9 5 6 (90449076803931) box9409_13_gram2 box9409_13_gram11
private theorem box9409_13_gram1_checked : box9409_13_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_13_gram1_run box9409_13_gram1_left_eq box9409_13_gram1_right_eq box9409_13_gram2_checked box9409_13_gram11_checked

private def box9409_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram0_right.bind (run row9409Orientation.signs 20 0x40314380431040314380431040314380431040314380431040314380431040314380403186949164))).map Grid.toRows)
private def box9409_13_gram12_run0 : Option (Grid 12) := box9409_13_gram12_run0Rows.map Grid.ofRows
private theorem box9409_13_gram12_run0_eq : (box9409_13_gram0_right.bind (run row9409Orientation.signs 20 0x40314380431040314380431040314380431040314380431040314380431040314380403186949164)) = box9409_13_gram12_run0 := by decide +kernel

private theorem box9409_13_gram12_run : box9409_13_gram0_right.bind (run row9409Orientation.signs 20 0x40314380431040314380431040314380431040314380431040314380431040314380403186949164) = box9409_13_gram12_run0 :=
  box9409_13_gram12_run0_eq

private def box9409_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram12_run0 0 0 5 6 (111197217646257) false).map Grid.toRows)
private def box9409_13_gram12_left : Option (Grid 12) := box9409_13_gram12_leftRows.map Grid.ofRows
private theorem box9409_13_gram12_left_eq : splitChild? row9409Orientation.signs box9409_13_gram12_run0 0 0 5 6 (111197217646257) false = box9409_13_gram12_left := by decide +kernel

private def box9409_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram12_run0 0 0 5 6 (111197217646257) true).map Grid.toRows)
private def box9409_13_gram12_right : Option (Grid 12) := box9409_13_gram12_rightRows.map Grid.ofRows
private theorem box9409_13_gram12_right_eq : splitChild? row9409Orientation.signs box9409_13_gram12_run0 0 0 5 6 (111197217646257) true = box9409_13_gram12_right := by decide +kernel

private def box9409_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram12_left.bind (run row9409Orientation.signs 7 0x814321404310a265403143804310))).map Grid.toRows)
private def box9409_13_gram13_run0 : Option (Grid 12) := box9409_13_gram13_run0Rows.map Grid.ofRows
private theorem box9409_13_gram13_run0_eq : (box9409_13_gram12_left.bind (run row9409Orientation.signs 7 0x814321404310a265403143804310)) = box9409_13_gram13_run0 := by decide +kernel

private theorem box9409_13_gram13_run : box9409_13_gram12_left.bind (run row9409Orientation.signs 7 0x814321404310a265403143804310) = box9409_13_gram13_run0 :=
  box9409_13_gram13_run0_eq

private def box9409_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram13_run0 0 0 6 9 (-76002818065445) false).map Grid.toRows)
private def box9409_13_gram13_left : Option (Grid 12) := box9409_13_gram13_leftRows.map Grid.ofRows
private theorem box9409_13_gram13_left_eq : splitChild? row9409Orientation.signs box9409_13_gram13_run0 0 0 6 9 (-76002818065445) false = box9409_13_gram13_left := by decide +kernel

private def box9409_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram13_run0 0 0 6 9 (-76002818065445) true).map Grid.toRows)
private def box9409_13_gram13_right : Option (Grid 12) := box9409_13_gram13_rightRows.map Grid.ofRows
private theorem box9409_13_gram13_right_eq : splitChild? row9409Orientation.signs box9409_13_gram13_run0 0 0 6 9 (-76002818065445) true = box9409_13_gram13_right := by decide +kernel

private theorem box9409_13_gram14_run : box9409_13_gram13_left.bind (run row9409Orientation.signs 0 0x0) = box9409_13_gram13_left :=
  run_from_zero row9409Orientation.signs 0 box9409_13_gram13_left

private def box9409_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram13_left 0 0 5 6 (69439754874292) false).map Grid.toRows)
private def box9409_13_gram14_left : Option (Grid 12) := box9409_13_gram14_leftRows.map Grid.ofRows
private theorem box9409_13_gram14_left_eq : splitChild? row9409Orientation.signs box9409_13_gram13_left 0 0 5 6 (69439754874292) false = box9409_13_gram14_left := by decide +kernel

private def box9409_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram13_left 0 0 5 6 (69439754874292) true).map Grid.toRows)
private def box9409_13_gram14_right : Option (Grid 12) := box9409_13_gram14_rightRows.map Grid.ofRows
private theorem box9409_13_gram14_right_eq : splitChild? row9409Orientation.signs box9409_13_gram13_left 0 0 5 6 (69439754874292) true = box9409_13_gram14_right := by decide +kernel

private def box9409_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9409_13_gram15_run0 : Option (Grid 12) := box9409_13_gram15_run0Rows.map Grid.ofRows
private theorem box9409_13_gram15_run0_eq : (box9409_13_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265)) = box9409_13_gram15_run0 := by decide +kernel

private theorem box9409_13_gram15_run : box9409_13_gram14_left.bind (run row9409Orientation.signs 2 0xa652a265) = box9409_13_gram15_run0 :=
  box9409_13_gram15_run0_eq

def box9409_13_gram15 : Tree 12 := .close 2 0xa652a265
private theorem box9409_13_gram15_checked : box9409_13_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram15_run (by decide +kernel)

private def box9409_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram14_right.bind (run row9409Orientation.signs 1 0x5164))).map Grid.toRows)
private def box9409_13_gram16_run0 : Option (Grid 12) := box9409_13_gram16_run0Rows.map Grid.ofRows
private theorem box9409_13_gram16_run0_eq : (box9409_13_gram14_right.bind (run row9409Orientation.signs 1 0x5164)) = box9409_13_gram16_run0 := by decide +kernel

private theorem box9409_13_gram16_run : box9409_13_gram14_right.bind (run row9409Orientation.signs 1 0x5164) = box9409_13_gram16_run0 :=
  box9409_13_gram16_run0_eq

private def box9409_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram16_run0 0 0 6 9 (-98162346027133) false).map Grid.toRows)
private def box9409_13_gram16_left : Option (Grid 12) := box9409_13_gram16_leftRows.map Grid.ofRows
private theorem box9409_13_gram16_left_eq : splitChild? row9409Orientation.signs box9409_13_gram16_run0 0 0 6 9 (-98162346027133) false = box9409_13_gram16_left := by decide +kernel

private def box9409_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram16_run0 0 0 6 9 (-98162346027133) true).map Grid.toRows)
private def box9409_13_gram16_right : Option (Grid 12) := box9409_13_gram16_rightRows.map Grid.ofRows
private theorem box9409_13_gram16_right_eq : splitChild? row9409Orientation.signs box9409_13_gram16_run0 0 0 6 9 (-98162346027133) true = box9409_13_gram16_right := by decide +kernel

private def box9409_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram16_left.bind (run row9409Orientation.signs 3 0xb194b496a496))).map Grid.toRows)
private def box9409_13_gram17_run0 : Option (Grid 12) := box9409_13_gram17_run0Rows.map Grid.ofRows
private theorem box9409_13_gram17_run0_eq : (box9409_13_gram16_left.bind (run row9409Orientation.signs 3 0xb194b496a496)) = box9409_13_gram17_run0 := by decide +kernel

private theorem box9409_13_gram17_run : box9409_13_gram16_left.bind (run row9409Orientation.signs 3 0xb194b496a496) = box9409_13_gram17_run0 :=
  box9409_13_gram17_run0_eq

private def box9409_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram17_run0 0 0 5 6 (90318486260274) false).map Grid.toRows)
private def box9409_13_gram17_left : Option (Grid 12) := box9409_13_gram17_leftRows.map Grid.ofRows
private theorem box9409_13_gram17_left_eq : splitChild? row9409Orientation.signs box9409_13_gram17_run0 0 0 5 6 (90318486260274) false = box9409_13_gram17_left := by decide +kernel

private def box9409_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram17_run0 0 0 5 6 (90318486260274) true).map Grid.toRows)
private def box9409_13_gram17_right : Option (Grid 12) := box9409_13_gram17_rightRows.map Grid.ofRows
private theorem box9409_13_gram17_right_eq : splitChild? row9409Orientation.signs box9409_13_gram17_run0 0 0 5 6 (90318486260274) true = box9409_13_gram17_right := by decide +kernel

private def box9409_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram17_left.bind (run row9409Orientation.signs 3 0x82a69765a265))).map Grid.toRows)
private def box9409_13_gram18_run0 : Option (Grid 12) := box9409_13_gram18_run0Rows.map Grid.ofRows
private theorem box9409_13_gram18_run0_eq : (box9409_13_gram17_left.bind (run row9409Orientation.signs 3 0x82a69765a265)) = box9409_13_gram18_run0 := by decide +kernel

private theorem box9409_13_gram18_run : box9409_13_gram17_left.bind (run row9409Orientation.signs 3 0x82a69765a265) = box9409_13_gram18_run0 :=
  box9409_13_gram18_run0_eq

private def box9409_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram18_run0 0 0 6 9 (-109242110007977) false).map Grid.toRows)
private def box9409_13_gram18_left : Option (Grid 12) := box9409_13_gram18_leftRows.map Grid.ofRows
private theorem box9409_13_gram18_left_eq : splitChild? row9409Orientation.signs box9409_13_gram18_run0 0 0 6 9 (-109242110007977) false = box9409_13_gram18_left := by decide +kernel

private def box9409_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram18_run0 0 0 6 9 (-109242110007977) true).map Grid.toRows)
private def box9409_13_gram18_right : Option (Grid 12) := box9409_13_gram18_rightRows.map Grid.ofRows
private theorem box9409_13_gram18_right_eq : splitChild? row9409Orientation.signs box9409_13_gram18_run0 0 0 6 9 (-109242110007977) true = box9409_13_gram18_right := by decide +kernel

private def box9409_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram18_left.bind (run row9409Orientation.signs 32 0xa480a42040a8a084a0628042607140716084617471837083704374824382874287328132703282312130321021848143438282312130321021a6a184a1b28172874282312130321021a6a184817282412130321042a621a6a496a184a4b2a1b2a1528742b2765176b19476b974b986a982a9b496a49697659265))).map Grid.toRows)
private def box9409_13_gram19_run0 : Option (Grid 12) := box9409_13_gram19_run0Rows.map Grid.ofRows
private theorem box9409_13_gram19_run0_eq : (box9409_13_gram18_left.bind (run row9409Orientation.signs 32 0xa480a42040a8a084a0628042607140716084617471837083704374824382874287328132703282312130321021848143438282312130321021a6a184a1b28172874282312130321021a6a184817282412130321042a621a6a496a184a4b2a1b2a1528742b2765176b19476b974b986a982a9b496a49697659265)) = box9409_13_gram19_run0 := by decide +kernel

private def box9409_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram19_run0.bind (run row9409Orientation.signs 29 0xa480a42040a8a084a0628042607140716084617471837083704374824382874287328132703282312130321021848143438282312130321021a6))).map Grid.toRows)
private def box9409_13_gram19_run32 : Option (Grid 12) := box9409_13_gram19_run32Rows.map Grid.ofRows
private theorem box9409_13_gram19_run32_eq : (box9409_13_gram19_run0.bind (run row9409Orientation.signs 29 0xa480a42040a8a084a0628042607140716084617471837083704374824382874287328132703282312130321021848143438282312130321021a6)) = box9409_13_gram19_run32 := by decide +kernel

private theorem box9409_13_gram19_run : box9409_13_gram18_left.bind (run row9409Orientation.signs 61 0xa480a42040a8a084a0628042607140716084617471837083704374824382874287328132703282312130321021848143438282312130321021a6a184a1b28172874282312130321021a6a184817282412130321042a621a6a496a184a4b2a1b2a1528742b2765176b19476b974b986a982a9b496a49697659265) = box9409_13_gram19_run32 :=
  run_from_eq row9409Orientation.signs 32 29 0xa480a42040a8a084a0628042607140716084617471837083704374824382874287328132703282312130321021848143438282312130321021a6a184a1b28172874282312130321021a6a184817282412130321042a621a6a496a184a4b2a1b2a1528742b2765176b19476b974b986a982a9b496a49697659265 box9409_13_gram19_run0_eq (box9409_13_gram19_run32_eq)

def box9409_13_gram19 : Tree 12 := .close 61 0xa480a42040a8a084a0628042607140716084617471837083704374824382874287328132703282312130321021848143438282312130321021a6a184a1b28172874282312130321021a6a184817282412130321042a621a6a496a184a4b2a1b2a1528742b2765176b19476b974b986a982a9b496a49697659265
private theorem box9409_13_gram19_checked : box9409_13_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram19_run (by decide +kernel)

private def box9409_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram18_right.bind (run row9409Orientation.signs 32 0xa42042a8a08440828042823140312130321021848143438282312130321021848241213032102184a062824182ba42a6a4968196b2766084b86476b9a4b986a9ba96b4968694))).map Grid.toRows)
private def box9409_13_gram20_run0 : Option (Grid 12) := box9409_13_gram20_run0Rows.map Grid.ofRows
private theorem box9409_13_gram20_run0_eq : (box9409_13_gram18_right.bind (run row9409Orientation.signs 32 0xa42042a8a08440828042823140312130321021848143438282312130321021848241213032102184a062824182ba42a6a4968196b2766084b86476b9a4b986a9ba96b4968694)) = box9409_13_gram20_run0 := by decide +kernel

private def box9409_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram20_run0.bind (run row9409Orientation.signs 3 0xa42042a8a084))).map Grid.toRows)
private def box9409_13_gram20_run32 : Option (Grid 12) := box9409_13_gram20_run32Rows.map Grid.ofRows
private theorem box9409_13_gram20_run32_eq : (box9409_13_gram20_run0.bind (run row9409Orientation.signs 3 0xa42042a8a084)) = box9409_13_gram20_run32 := by decide +kernel

private theorem box9409_13_gram20_run : box9409_13_gram18_right.bind (run row9409Orientation.signs 35 0xa42042a8a08440828042823140312130321021848143438282312130321021848241213032102184a062824182ba42a6a4968196b2766084b86476b9a4b986a9ba96b4968694) = box9409_13_gram20_run32 :=
  run_from_eq row9409Orientation.signs 32 3 0xa42042a8a08440828042823140312130321021848143438282312130321021848241213032102184a062824182ba42a6a4968196b2766084b86476b9a4b986a9ba96b4968694 box9409_13_gram20_run0_eq (box9409_13_gram20_run32_eq)

def box9409_13_gram20 : Tree 12 := .close 35 0xa42042a8a08440828042823140312130321021848143438282312130321021848241213032102184a062824182ba42a6a4968196b2766084b86476b9a4b986a9ba96b4968694
private theorem box9409_13_gram20_checked : box9409_13_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box9409_13_gram20_run (by decide +kernel)

def box9409_13_gram18 : Tree 12 := .split 3 0x82a69765a265 6 9 (-109242110007977) box9409_13_gram19 box9409_13_gram20
private theorem box9409_13_gram18_checked : box9409_13_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box9409_13_gram18_run box9409_13_gram18_left_eq box9409_13_gram18_right_eq box9409_13_gram19_checked box9409_13_gram20_checked

private def box9409_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram17_right.bind (run row9409Orientation.signs 32 0x408280428231403121303210218481434382823182302130321042a621a6a184a4b2817282302130321082a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164))).map Grid.toRows)
private def box9409_13_gram21_run0 : Option (Grid 12) := box9409_13_gram21_run0Rows.map Grid.ofRows
private theorem box9409_13_gram21_run0_eq : (box9409_13_gram17_right.bind (run row9409Orientation.signs 32 0x408280428231403121303210218481434382823182302130321042a621a6a184a4b2817282302130321082a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164)) = box9409_13_gram21_run0 := by decide +kernel

private def box9409_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram21_run0.bind (run row9409Orientation.signs 12 0x408280428231403121303210218481434382823182302130))).map Grid.toRows)
private def box9409_13_gram21_run32 : Option (Grid 12) := box9409_13_gram21_run32Rows.map Grid.ofRows
private theorem box9409_13_gram21_run32_eq : (box9409_13_gram21_run0.bind (run row9409Orientation.signs 12 0x408280428231403121303210218481434382823182302130)) = box9409_13_gram21_run32 := by decide +kernel

private theorem box9409_13_gram21_run : box9409_13_gram17_right.bind (run row9409Orientation.signs 44 0x408280428231403121303210218481434382823182302130321042a621a6a184a4b2817282302130321082a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164) = box9409_13_gram21_run32 :=
  run_from_eq row9409Orientation.signs 32 12 0x408280428231403121303210218481434382823182302130321042a621a6a184a4b2817282302130321082a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164 box9409_13_gram21_run0_eq (box9409_13_gram21_run32_eq)

def box9409_13_gram21 : Tree 12 := .close 44 0x408280428231403121303210218481434382823182302130321042a621a6a184a4b2817282302130321082a921a6b27672a5a975a765a1848764a4b2a1b2a792a15276b974b982a6b2765176769597657465a26592655164
private theorem box9409_13_gram21_checked : box9409_13_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box9409_13_gram21_run (by decide +kernel)

def box9409_13_gram17 : Tree 12 := .split 3 0xb194b496a496 5 6 (90318486260274) box9409_13_gram18 box9409_13_gram21
private theorem box9409_13_gram17_checked : box9409_13_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box9409_13_gram17_run box9409_13_gram17_left_eq box9409_13_gram17_right_eq box9409_13_gram18_checked box9409_13_gram21_checked

private def box9409_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram16_right.bind (run row9409Orientation.signs 9 0xb194a18461848196a4b986a9b496a4968694))).map Grid.toRows)
private def box9409_13_gram22_run0 : Option (Grid 12) := box9409_13_gram22_run0Rows.map Grid.ofRows
private theorem box9409_13_gram22_run0_eq : (box9409_13_gram16_right.bind (run row9409Orientation.signs 9 0xb194a18461848196a4b986a9b496a4968694)) = box9409_13_gram22_run0 := by decide +kernel

private theorem box9409_13_gram22_run : box9409_13_gram16_right.bind (run row9409Orientation.signs 9 0xb194a18461848196a4b986a9b496a4968694) = box9409_13_gram22_run0 :=
  box9409_13_gram22_run0_eq

private def box9409_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram22_run0 0 0 5 6 (90318486260274) false).map Grid.toRows)
private def box9409_13_gram22_left : Option (Grid 12) := box9409_13_gram22_leftRows.map Grid.ofRows
private theorem box9409_13_gram22_left_eq : splitChild? row9409Orientation.signs box9409_13_gram22_run0 0 0 5 6 (90318486260274) false = box9409_13_gram22_left := by decide +kernel

private def box9409_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram22_run0 0 0 5 6 (90318486260274) true).map Grid.toRows)
private def box9409_13_gram22_right : Option (Grid 12) := box9409_13_gram22_rightRows.map Grid.ofRows
private theorem box9409_13_gram22_right_eq : splitChild? row9409Orientation.signs box9409_13_gram22_run0 0 0 5 6 (90318486260274) true = box9409_13_gram22_right := by decide +kernel

private def box9409_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram22_left.bind (run row9409Orientation.signs 13 0x4210218340828231213032102184823121303210218482a6a265))).map Grid.toRows)
private def box9409_13_gram23_run0 : Option (Grid 12) := box9409_13_gram23_run0Rows.map Grid.ofRows
private theorem box9409_13_gram23_run0_eq : (box9409_13_gram22_left.bind (run row9409Orientation.signs 13 0x4210218340828231213032102184823121303210218482a6a265)) = box9409_13_gram23_run0 := by decide +kernel

private theorem box9409_13_gram23_run : box9409_13_gram22_left.bind (run row9409Orientation.signs 13 0x4210218340828231213032102184823121303210218482a6a265) = box9409_13_gram23_run0 :=
  box9409_13_gram23_run0_eq

def box9409_13_gram23 : Tree 12 := .close 13 0x4210218340828231213032102184823121303210218482a6a265
private theorem box9409_13_gram23_checked : box9409_13_gram23.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram23_run (by decide +kernel)

private def box9409_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram22_right.bind (run row9409Orientation.signs 23 0x40828042823140312130321021848143438282312130321021a6a1b2a152b2765176218476b982a69765a2655164))).map Grid.toRows)
private def box9409_13_gram24_run0 : Option (Grid 12) := box9409_13_gram24_run0Rows.map Grid.ofRows
private theorem box9409_13_gram24_run0_eq : (box9409_13_gram22_right.bind (run row9409Orientation.signs 23 0x40828042823140312130321021848143438282312130321021a6a1b2a152b2765176218476b982a69765a2655164)) = box9409_13_gram24_run0 := by decide +kernel

private theorem box9409_13_gram24_run : box9409_13_gram22_right.bind (run row9409Orientation.signs 23 0x40828042823140312130321021848143438282312130321021a6a1b2a152b2765176218476b982a69765a2655164) = box9409_13_gram24_run0 :=
  box9409_13_gram24_run0_eq

def box9409_13_gram24 : Tree 12 := .close 23 0x40828042823140312130321021848143438282312130321021a6a1b2a152b2765176218476b982a69765a2655164
private theorem box9409_13_gram24_checked : box9409_13_gram24.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box9409_13_gram24_run (by decide +kernel)

def box9409_13_gram22 : Tree 12 := .split 9 0xb194a18461848196a4b986a9b496a4968694 5 6 (90318486260274) box9409_13_gram23 box9409_13_gram24
private theorem box9409_13_gram22_checked : box9409_13_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box9409_13_gram22_run box9409_13_gram22_left_eq box9409_13_gram22_right_eq box9409_13_gram23_checked box9409_13_gram24_checked

def box9409_13_gram16 : Tree 12 := .split 1 0x5164 6 9 (-98162346027133) box9409_13_gram17 box9409_13_gram22
private theorem box9409_13_gram16_checked : box9409_13_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box9409_13_gram16_run box9409_13_gram16_left_eq box9409_13_gram16_right_eq box9409_13_gram17_checked box9409_13_gram22_checked

def box9409_13_gram14 : Tree 12 := .split 0 0x0 5 6 (69439754874292) box9409_13_gram15 box9409_13_gram16
private theorem box9409_13_gram14_checked : box9409_13_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box9409_13_gram14_run box9409_13_gram14_left_eq box9409_13_gram14_right_eq box9409_13_gram15_checked box9409_13_gram16_checked

private def box9409_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram13_right.bind (run row9409Orientation.signs 18 0x408280428231321021b882a642a6a4968196a486b27696b4b194b86486a9b49686949164))).map Grid.toRows)
private def box9409_13_gram25_run0 : Option (Grid 12) := box9409_13_gram25_run0Rows.map Grid.ofRows
private theorem box9409_13_gram25_run0_eq : (box9409_13_gram13_right.bind (run row9409Orientation.signs 18 0x408280428231321021b882a642a6a4968196a486b27696b4b194b86486a9b49686949164)) = box9409_13_gram25_run0 := by decide +kernel

private theorem box9409_13_gram25_run : box9409_13_gram13_right.bind (run row9409Orientation.signs 18 0x408280428231321021b882a642a6a4968196a486b27696b4b194b86486a9b49686949164) = box9409_13_gram25_run0 :=
  box9409_13_gram25_run0_eq

def box9409_13_gram25 : Tree 12 := .close 18 0x408280428231321021b882a642a6a4968196a486b27696b4b194b86486a9b49686949164
private theorem box9409_13_gram25_checked : box9409_13_gram25.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box9409_13_gram25_run (by decide +kernel)

def box9409_13_gram13 : Tree 12 := .split 7 0x814321404310a265403143804310 6 9 (-76002818065445) box9409_13_gram14 box9409_13_gram25
private theorem box9409_13_gram13_checked : box9409_13_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box9409_13_gram13_run box9409_13_gram13_left_eq box9409_13_gram13_right_eq box9409_13_gram14_checked box9409_13_gram25_checked

private def box9409_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram12_right.bind (run row9409Orientation.signs 32 0x5476b276517676548254a062506240314380214074b954769765a2656084657476544031438074b99765b19443726571b46574655164b5625462605240314380))).map Grid.toRows)
private def box9409_13_gram26_run0 : Option (Grid 12) := box9409_13_gram26_run0Rows.map Grid.ofRows
private theorem box9409_13_gram26_run0_eq : (box9409_13_gram12_right.bind (run row9409Orientation.signs 32 0x5476b276517676548254a062506240314380214074b954769765a2656084657476544031438074b99765b19443726571b46574655164b5625462605240314380)) = box9409_13_gram26_run0 := by decide +kernel

private theorem box9409_13_gram26_run : box9409_13_gram12_right.bind (run row9409Orientation.signs 32 0x5476b276517676548254a062506240314380214074b954769765a2656084657476544031438074b99765b19443726571b46574655164b5625462605240314380) = box9409_13_gram26_run0 :=
  box9409_13_gram26_run0_eq

private def box9409_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram26_run0 0 0 6 9 (-76002818065445) false).map Grid.toRows)
private def box9409_13_gram26_left : Option (Grid 12) := box9409_13_gram26_leftRows.map Grid.ofRows
private theorem box9409_13_gram26_left_eq : splitChild? row9409Orientation.signs box9409_13_gram26_run0 0 0 6 9 (-76002818065445) false = box9409_13_gram26_left := by decide +kernel

private def box9409_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_13_gram26_run0 0 0 6 9 (-76002818065445) true).map Grid.toRows)
private def box9409_13_gram26_right : Option (Grid 12) := box9409_13_gram26_rightRows.map Grid.ofRows
private theorem box9409_13_gram26_right_eq : splitChild? row9409Orientation.signs box9409_13_gram26_run0 0 0 6 9 (-76002818065445) true = box9409_13_gram26_right := by decide +kernel

private def box9409_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram26_left.bind (run row9409Orientation.signs 32 0x4082804282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2764276a2659265657487647654b15474b9b597b4969765))).map Grid.toRows)
private def box9409_13_gram27_run0 : Option (Grid 12) := box9409_13_gram27_run0Rows.map Grid.ofRows
private theorem box9409_13_gram27_run0_eq : (box9409_13_gram26_left.bind (run row9409Orientation.signs 32 0x4082804282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2764276a2659265657487647654b15474b9b597b4969765)) = box9409_13_gram27_run0 := by decide +kernel

private def box9409_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram27_run0.bind (run row9409Orientation.signs 2 0x40828042))).map Grid.toRows)
private def box9409_13_gram27_run32 : Option (Grid 12) := box9409_13_gram27_run32Rows.map Grid.ofRows
private theorem box9409_13_gram27_run32_eq : (box9409_13_gram27_run0.bind (run row9409Orientation.signs 2 0x40828042)) = box9409_13_gram27_run32 := by decide +kernel

private theorem box9409_13_gram27_run : box9409_13_gram26_left.bind (run row9409Orientation.signs 34 0x4082804282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2764276a2659265657487647654b15474b9b597b4969765) = box9409_13_gram27_run32 :=
  run_from_eq row9409Orientation.signs 32 2 0x4082804282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2764276a2659265657487647654b15474b9b597b4969765 box9409_13_gram27_run0_eq (box9409_13_gram27_run32_eq)

def box9409_13_gram27 : Tree 12 := .close 34 0x4082804282312130321082a621a6427686a5a18486547654a4b2a1b28172a452a1528542854082a982a65476b2764276a2659265657487647654b15474b9b597b4969765
private theorem box9409_13_gram27_checked : box9409_13_gram27.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box9409_13_gram27_run (by decide +kernel)

private def box9409_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_13_gram26_right.bind (run row9409Orientation.signs 31 0xba21ba80b280a15021303210a1b851b821b8a0b850b8b0a8b598b09885a682a68196a0969086b085b19496846084b86498648564904186a9b49686949164))).map Grid.toRows)
private def box9409_13_gram28_run0 : Option (Grid 12) := box9409_13_gram28_run0Rows.map Grid.ofRows
private theorem box9409_13_gram28_run0_eq : (box9409_13_gram26_right.bind (run row9409Orientation.signs 31 0xba21ba80b280a15021303210a1b851b821b8a0b850b8b0a8b598b09885a682a68196a0969086b085b19496846084b86498648564904186a9b49686949164)) = box9409_13_gram28_run0 := by decide +kernel

private theorem box9409_13_gram28_run : box9409_13_gram26_right.bind (run row9409Orientation.signs 31 0xba21ba80b280a15021303210a1b851b821b8a0b850b8b0a8b598b09885a682a68196a0969086b085b19496846084b86498648564904186a9b49686949164) = box9409_13_gram28_run0 :=
  box9409_13_gram28_run0_eq

def box9409_13_gram28 : Tree 12 := .close 31 0xba21ba80b280a15021303210a1b851b821b8a0b850b8b0a8b598b09885a682a68196a0969086b085b19496846084b86498648564904186a9b49686949164
private theorem box9409_13_gram28_checked : box9409_13_gram28.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box9409_13_gram28_run (by decide +kernel)

def box9409_13_gram26 : Tree 12 := .split 32 0x5476b276517676548254a062506240314380214074b954769765a2656084657476544031438074b99765b19443726571b46574655164b5625462605240314380 6 9 (-76002818065445) box9409_13_gram27 box9409_13_gram28
private theorem box9409_13_gram26_checked : box9409_13_gram26.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box9409_13_gram26_run box9409_13_gram26_left_eq box9409_13_gram26_right_eq box9409_13_gram27_checked box9409_13_gram28_checked

def box9409_13_gram12 : Tree 12 := .split 20 0x40314380431040314380431040314380431040314380431040314380431040314380403186949164 5 6 (111197217646257) box9409_13_gram13 box9409_13_gram26
private theorem box9409_13_gram12_checked : box9409_13_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_13_gram12_run box9409_13_gram12_left_eq box9409_13_gram12_right_eq box9409_13_gram13_checked box9409_13_gram26_checked

def box9409_13_gram0 : Tree 12 := .split 2 0xb0725042 6 9 (-120321873988821) box9409_13_gram1 box9409_13_gram12
private theorem box9409_13_gram0_checked : box9409_13_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_13_start = true :=
  Tree.checkToFrom_split_eq box9409_13_gram0_run box9409_13_gram0_left_eq box9409_13_gram0_right_eq box9409_13_gram1_checked box9409_13_gram12_checked

def box9409_13 : CoherenceTree 12 := .box box9409_13_gram0

theorem box9409_13_checked : box9409_13.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box9409_13_gram0)
    box9409_13_start_eq box9409_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

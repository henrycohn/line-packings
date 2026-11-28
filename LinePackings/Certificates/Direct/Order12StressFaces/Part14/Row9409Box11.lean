module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box9409_11_start : Option (Grid 12) := box9409_11_startRows.map Grid.ofRows
private theorem box9409_11_start_eq : (some (angleStart row9409Pattern row9409Cuts (207851678114774, 208221114021707))) = box9409_11_start := by decide +kernel

private def box9409_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_start.bind (run row9409Orientation.signs 1 0x5042))).map Grid.toRows)
private def box9409_11_gram0_run0 : Option (Grid 12) := box9409_11_gram0_run0Rows.map Grid.ofRows
private theorem box9409_11_gram0_run0_eq : (box9409_11_start.bind (run row9409Orientation.signs 1 0x5042)) = box9409_11_gram0_run0 := by decide +kernel

private theorem box9409_11_gram0_run : box9409_11_start.bind (run row9409Orientation.signs 1 0x5042) = box9409_11_gram0_run0 :=
  box9409_11_gram0_run0_eq

private def box9409_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram0_run0 0 0 6 9 (-118922601472235) false).map Grid.toRows)
private def box9409_11_gram0_left : Option (Grid 12) := box9409_11_gram0_leftRows.map Grid.ofRows
private theorem box9409_11_gram0_left_eq : splitChild? row9409Orientation.signs box9409_11_gram0_run0 0 0 6 9 (-118922601472235) false = box9409_11_gram0_left := by decide +kernel

private def box9409_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram0_run0 0 0 6 9 (-118922601472235) true).map Grid.toRows)
private def box9409_11_gram0_right : Option (Grid 12) := box9409_11_gram0_rightRows.map Grid.ofRows
private theorem box9409_11_gram0_right_eq : splitChild? row9409Orientation.signs box9409_11_gram0_run0 0 0 6 9 (-118922601472235) true = box9409_11_gram0_right := by decide +kernel

private def box9409_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram0_left.bind (run row9409Orientation.signs 27 0x40314380214043104031438043104031438043104031438043104031438043104031438043104031438043104031438086a940314380))).map Grid.toRows)
private def box9409_11_gram1_run0 : Option (Grid 12) := box9409_11_gram1_run0Rows.map Grid.ofRows
private theorem box9409_11_gram1_run0_eq : (box9409_11_gram0_left.bind (run row9409Orientation.signs 27 0x40314380214043104031438043104031438043104031438043104031438043104031438043104031438043104031438086a940314380)) = box9409_11_gram1_run0 := by decide +kernel

private theorem box9409_11_gram1_run : box9409_11_gram0_left.bind (run row9409Orientation.signs 27 0x40314380214043104031438043104031438043104031438043104031438043104031438043104031438043104031438086a940314380) = box9409_11_gram1_run0 :=
  box9409_11_gram1_run0_eq

private def box9409_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram1_run0 0 0 5 6 (90243237526692) false).map Grid.toRows)
private def box9409_11_gram1_left : Option (Grid 12) := box9409_11_gram1_leftRows.map Grid.ofRows
private theorem box9409_11_gram1_left_eq : splitChild? row9409Orientation.signs box9409_11_gram1_run0 0 0 5 6 (90243237526692) false = box9409_11_gram1_left := by decide +kernel

private def box9409_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram1_run0 0 0 5 6 (90243237526692) true).map Grid.toRows)
private def box9409_11_gram1_right : Option (Grid 12) := box9409_11_gram1_rightRows.map Grid.ofRows
private theorem box9409_11_gram1_right_eq : splitChild? row9409Orientation.signs box9409_11_gram1_run0 0 0 5 6 (90243237526692) true = box9409_11_gram1_right := by decide +kernel

private def box9409_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram1_left.bind (run row9409Orientation.signs 4 0x8143431040314310))).map Grid.toRows)
private def box9409_11_gram2_run0 : Option (Grid 12) := box9409_11_gram2_run0Rows.map Grid.ofRows
private theorem box9409_11_gram2_run0_eq : (box9409_11_gram1_left.bind (run row9409Orientation.signs 4 0x8143431040314310)) = box9409_11_gram2_run0 := by decide +kernel

private theorem box9409_11_gram2_run : box9409_11_gram1_left.bind (run row9409Orientation.signs 4 0x8143431040314310) = box9409_11_gram2_run0 :=
  box9409_11_gram2_run0_eq

private def box9409_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram2_run0 0 0 6 9 (-163571857746971) false).map Grid.toRows)
private def box9409_11_gram2_left : Option (Grid 12) := box9409_11_gram2_leftRows.map Grid.ofRows
private theorem box9409_11_gram2_left_eq : splitChild? row9409Orientation.signs box9409_11_gram2_run0 0 0 6 9 (-163571857746971) false = box9409_11_gram2_left := by decide +kernel

private def box9409_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram2_run0 0 0 6 9 (-163571857746971) true).map Grid.toRows)
private def box9409_11_gram2_right : Option (Grid 12) := box9409_11_gram2_rightRows.map Grid.ofRows
private theorem box9409_11_gram2_right_eq : splitChild? row9409Orientation.signs box9409_11_gram2_run0 0 0 6 9 (-163571857746971) true = box9409_11_gram2_right := by decide +kernel

private def box9409_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram2_left.bind (run row9409Orientation.signs 1 0xa296))).map Grid.toRows)
private def box9409_11_gram3_run0 : Option (Grid 12) := box9409_11_gram3_run0Rows.map Grid.ofRows
private theorem box9409_11_gram3_run0_eq : (box9409_11_gram2_left.bind (run row9409Orientation.signs 1 0xa296)) = box9409_11_gram3_run0 := by decide +kernel

private theorem box9409_11_gram3_run : box9409_11_gram2_left.bind (run row9409Orientation.signs 1 0xa296) = box9409_11_gram3_run0 :=
  box9409_11_gram3_run0_eq

def box9409_11_gram3 : Tree 12 := .close 1 0xa296
private theorem box9409_11_gram3_checked : box9409_11_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_11_gram3_run (by decide +kernel)

private def box9409_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram2_right.bind (run row9409Orientation.signs 1 0x9864))).map Grid.toRows)
private def box9409_11_gram4_run0 : Option (Grid 12) := box9409_11_gram4_run0Rows.map Grid.ofRows
private theorem box9409_11_gram4_run0_eq : (box9409_11_gram2_right.bind (run row9409Orientation.signs 1 0x9864)) = box9409_11_gram4_run0 := by decide +kernel

private theorem box9409_11_gram4_run : box9409_11_gram2_right.bind (run row9409Orientation.signs 1 0x9864) = box9409_11_gram4_run0 :=
  box9409_11_gram4_run0_eq

private def box9409_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram4_run0 0 0 5 6 (57869603965895) false).map Grid.toRows)
private def box9409_11_gram4_left : Option (Grid 12) := box9409_11_gram4_leftRows.map Grid.ofRows
private theorem box9409_11_gram4_left_eq : splitChild? row9409Orientation.signs box9409_11_gram4_run0 0 0 5 6 (57869603965895) false = box9409_11_gram4_left := by decide +kernel

private def box9409_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram4_run0 0 0 5 6 (57869603965895) true).map Grid.toRows)
private def box9409_11_gram4_right : Option (Grid 12) := box9409_11_gram4_rightRows.map Grid.ofRows
private theorem box9409_11_gram4_right_eq : splitChild? row9409Orientation.signs box9409_11_gram4_run0 0 0 5 6 (57869603965895) true = box9409_11_gram4_right := by decide +kernel

private def box9409_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram4_left.bind (run row9409Orientation.signs 1 0xa652))).map Grid.toRows)
private def box9409_11_gram5_run0 : Option (Grid 12) := box9409_11_gram5_run0Rows.map Grid.ofRows
private theorem box9409_11_gram5_run0_eq : (box9409_11_gram4_left.bind (run row9409Orientation.signs 1 0xa652)) = box9409_11_gram5_run0 := by decide +kernel

private theorem box9409_11_gram5_run : box9409_11_gram4_left.bind (run row9409Orientation.signs 1 0xa652) = box9409_11_gram5_run0 :=
  box9409_11_gram5_run0_eq

def box9409_11_gram5 : Tree 12 := .close 1 0xa652
private theorem box9409_11_gram5_checked : box9409_11_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_11_gram5_run (by decide +kernel)

private def box9409_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram4_right.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265))).map Grid.toRows)
private def box9409_11_gram6_run0 : Option (Grid 12) := box9409_11_gram6_run0Rows.map Grid.ofRows
private theorem box9409_11_gram6_run0_eq : (box9409_11_gram4_right.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265)) = box9409_11_gram6_run0 := by decide +kernel

private theorem box9409_11_gram6_run : box9409_11_gram4_right.bind (run row9409Orientation.signs 6 0x82a982a697657465a2659265) = box9409_11_gram6_run0 :=
  box9409_11_gram6_run0_eq

private def box9409_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram6_run0 0 0 6 9 (-141247229609603) false).map Grid.toRows)
private def box9409_11_gram6_left : Option (Grid 12) := box9409_11_gram6_leftRows.map Grid.ofRows
private theorem box9409_11_gram6_left_eq : splitChild? row9409Orientation.signs box9409_11_gram6_run0 0 0 6 9 (-141247229609603) false = box9409_11_gram6_left := by decide +kernel

private def box9409_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram6_run0 0 0 6 9 (-141247229609603) true).map Grid.toRows)
private def box9409_11_gram6_right : Option (Grid 12) := box9409_11_gram6_rightRows.map Grid.ofRows
private theorem box9409_11_gram6_right_eq : splitChild? row9409Orientation.signs box9409_11_gram6_run0 0 0 6 9 (-141247229609603) true = box9409_11_gram6_right := by decide +kernel

private def box9409_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram6_left.bind (run row9409Orientation.signs 14 0x20848092409290824082904282a942b6b496a296b276a96592659864))).map Grid.toRows)
private def box9409_11_gram7_run0 : Option (Grid 12) := box9409_11_gram7_run0Rows.map Grid.ofRows
private theorem box9409_11_gram7_run0_eq : (box9409_11_gram6_left.bind (run row9409Orientation.signs 14 0x20848092409290824082904282a942b6b496a296b276a96592659864)) = box9409_11_gram7_run0 := by decide +kernel

private theorem box9409_11_gram7_run : box9409_11_gram6_left.bind (run row9409Orientation.signs 14 0x20848092409290824082904282a942b6b496a296b276a96592659864) = box9409_11_gram7_run0 :=
  box9409_11_gram7_run0_eq

def box9409_11_gram7 : Tree 12 := .close 14 0x20848092409290824082904282a942b6b496a296b276a96592659864
private theorem box9409_11_gram7_checked : box9409_11_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box9409_11_gram7_run (by decide +kernel)

private def box9409_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram6_right.bind (run row9409Orientation.signs 32 0x10844083807370434382408243728042873281328231403121308120321021848143438282312130321042a6a4b281728742823121303210b276217476b9a4b974b9b496))).map Grid.toRows)
private def box9409_11_gram8_run0 : Option (Grid 12) := box9409_11_gram8_run0Rows.map Grid.ofRows
private theorem box9409_11_gram8_run0_eq : (box9409_11_gram6_right.bind (run row9409Orientation.signs 32 0x10844083807370434382408243728042873281328231403121308120321021848143438282312130321042a6a4b281728742823121303210b276217476b9a4b974b9b496)) = box9409_11_gram8_run0 := by decide +kernel

private def box9409_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram8_run0.bind (run row9409Orientation.signs 2 0x10844083))).map Grid.toRows)
private def box9409_11_gram8_run32 : Option (Grid 12) := box9409_11_gram8_run32Rows.map Grid.ofRows
private theorem box9409_11_gram8_run32_eq : (box9409_11_gram8_run0.bind (run row9409Orientation.signs 2 0x10844083)) = box9409_11_gram8_run32 := by decide +kernel

private theorem box9409_11_gram8_run : box9409_11_gram6_right.bind (run row9409Orientation.signs 34 0x10844083807370434382408243728042873281328231403121308120321021848143438282312130321042a6a4b281728742823121303210b276217476b9a4b974b9b496) = box9409_11_gram8_run32 :=
  run_from_eq row9409Orientation.signs 32 2 0x10844083807370434382408243728042873281328231403121308120321021848143438282312130321042a6a4b281728742823121303210b276217476b9a4b974b9b496 box9409_11_gram8_run0_eq (box9409_11_gram8_run32_eq)

def box9409_11_gram8 : Tree 12 := .close 34 0x10844083807370434382408243728042873281328231403121308120321021848143438282312130321042a6a4b281728742823121303210b276217476b9a4b974b9b496
private theorem box9409_11_gram8_checked : box9409_11_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box9409_11_gram8_run (by decide +kernel)

def box9409_11_gram6 : Tree 12 := .split 6 0x82a982a697657465a2659265 6 9 (-141247229609603) box9409_11_gram7 box9409_11_gram8
private theorem box9409_11_gram6_checked : box9409_11_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box9409_11_gram6_run box9409_11_gram6_left_eq box9409_11_gram6_right_eq box9409_11_gram7_checked box9409_11_gram8_checked

def box9409_11_gram4 : Tree 12 := .split 1 0x9864 5 6 (57869603965895) box9409_11_gram5 box9409_11_gram6
private theorem box9409_11_gram4_checked : box9409_11_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_11_gram4_run box9409_11_gram4_left_eq box9409_11_gram4_right_eq box9409_11_gram5_checked box9409_11_gram6_checked

def box9409_11_gram2 : Tree 12 := .split 4 0x8143431040314310 6 9 (-163571857746971) box9409_11_gram3 box9409_11_gram4
private theorem box9409_11_gram2_checked : box9409_11_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_11_gram2_run box9409_11_gram2_left_eq box9409_11_gram2_right_eq box9409_11_gram3_checked box9409_11_gram4_checked

private def box9409_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram1_right.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_11_gram9_run0 : Option (Grid 12) := box9409_11_gram9_run0Rows.map Grid.ofRows
private theorem box9409_11_gram9_run0_eq : (box9409_11_gram1_right.bind (run row9409Orientation.signs 1 0x9065)) = box9409_11_gram9_run0 := by decide +kernel

private theorem box9409_11_gram9_run : box9409_11_gram1_right.bind (run row9409Orientation.signs 1 0x9065) = box9409_11_gram9_run0 :=
  box9409_11_gram9_run0_eq

def box9409_11_gram9 : Tree 12 := .close 1 0x9065
private theorem box9409_11_gram9_checked : box9409_11_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box9409_11_gram9_run (by decide +kernel)

def box9409_11_gram1 : Tree 12 := .split 27 0x40314380214043104031438043104031438043104031438043104031438043104031438043104031438043104031438086a940314380 5 6 (90243237526692) box9409_11_gram2 box9409_11_gram9
private theorem box9409_11_gram1_checked : box9409_11_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_11_gram1_run box9409_11_gram1_left_eq box9409_11_gram1_right_eq box9409_11_gram2_checked box9409_11_gram9_checked

private def box9409_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram0_right.bind (run row9409Orientation.signs 32 0x403143802140403143804310403143804310824140314380214043104031438043104031438043104031438043104031438043104031438043104031438086949164))).map Grid.toRows)
private def box9409_11_gram10_run0 : Option (Grid 12) := box9409_11_gram10_run0Rows.map Grid.ofRows
private theorem box9409_11_gram10_run0_eq : (box9409_11_gram0_right.bind (run row9409Orientation.signs 32 0x403143802140403143804310403143804310824140314380214043104031438043104031438043104031438043104031438043104031438043104031438086949164)) = box9409_11_gram10_run0 := by decide +kernel

private def box9409_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram10_run0.bind (run row9409Orientation.signs 1 0x4031))).map Grid.toRows)
private def box9409_11_gram10_run32 : Option (Grid 12) := box9409_11_gram10_run32Rows.map Grid.ofRows
private theorem box9409_11_gram10_run32_eq : (box9409_11_gram10_run0.bind (run row9409Orientation.signs 1 0x4031)) = box9409_11_gram10_run32 := by decide +kernel

private theorem box9409_11_gram10_run : box9409_11_gram0_right.bind (run row9409Orientation.signs 33 0x403143802140403143804310403143804310824140314380214043104031438043104031438043104031438043104031438043104031438043104031438086949164) = box9409_11_gram10_run32 :=
  run_from_eq row9409Orientation.signs 32 1 0x403143802140403143804310403143804310824140314380214043104031438043104031438043104031438043104031438043104031438043104031438086949164 box9409_11_gram10_run0_eq (box9409_11_gram10_run32_eq)

private def box9409_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram10_run32 0 0 5 6 (112278840913724) false).map Grid.toRows)
private def box9409_11_gram10_left : Option (Grid 12) := box9409_11_gram10_leftRows.map Grid.ofRows
private theorem box9409_11_gram10_left_eq : splitChild? row9409Orientation.signs box9409_11_gram10_run32 0 0 5 6 (112278840913724) false = box9409_11_gram10_left := by decide +kernel

private def box9409_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram10_run32 0 0 5 6 (112278840913724) true).map Grid.toRows)
private def box9409_11_gram10_right : Option (Grid 12) := box9409_11_gram10_rightRows.map Grid.ofRows
private theorem box9409_11_gram10_right_eq : splitChild? row9409Orientation.signs box9409_11_gram10_run32 0 0 5 6 (112278840913724) true = box9409_11_gram10_right := by decide +kernel

private def box9409_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram10_left.bind (run row9409Orientation.signs 5 0x81434310a26540314310))).map Grid.toRows)
private def box9409_11_gram11_run0 : Option (Grid 12) := box9409_11_gram11_run0Rows.map Grid.ofRows
private theorem box9409_11_gram11_run0_eq : (box9409_11_gram10_left.bind (run row9409Orientation.signs 5 0x81434310a26540314310)) = box9409_11_gram11_run0 := by decide +kernel

private theorem box9409_11_gram11_run : box9409_11_gram10_left.bind (run row9409Orientation.signs 5 0x81434310a26540314310) = box9409_11_gram11_run0 :=
  box9409_11_gram11_run0_eq

private def box9409_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram11_run0 0 0 6 9 (-74273345197499) false).map Grid.toRows)
private def box9409_11_gram11_left : Option (Grid 12) := box9409_11_gram11_leftRows.map Grid.ofRows
private theorem box9409_11_gram11_left_eq : splitChild? row9409Orientation.signs box9409_11_gram11_run0 0 0 6 9 (-74273345197499) false = box9409_11_gram11_left := by decide +kernel

private def box9409_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram11_run0 0 0 6 9 (-74273345197499) true).map Grid.toRows)
private def box9409_11_gram11_right : Option (Grid 12) := box9409_11_gram11_rightRows.map Grid.ofRows
private theorem box9409_11_gram11_right_eq : splitChild? row9409Orientation.signs box9409_11_gram11_run0 0 0 6 9 (-74273345197499) true = box9409_11_gram11_right := by decide +kernel

private theorem box9409_11_gram12_run : box9409_11_gram11_left.bind (run row9409Orientation.signs 0 0x0) = box9409_11_gram11_left :=
  run_from_zero row9409Orientation.signs 0 box9409_11_gram11_left

private def box9409_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram11_left 0 0 5 6 (68887405659411) false).map Grid.toRows)
private def box9409_11_gram12_left : Option (Grid 12) := box9409_11_gram12_leftRows.map Grid.ofRows
private theorem box9409_11_gram12_left_eq : splitChild? row9409Orientation.signs box9409_11_gram11_left 0 0 5 6 (68887405659411) false = box9409_11_gram12_left := by decide +kernel

private def box9409_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram11_left 0 0 5 6 (68887405659411) true).map Grid.toRows)
private def box9409_11_gram12_right : Option (Grid 12) := box9409_11_gram12_rightRows.map Grid.ofRows
private theorem box9409_11_gram12_right_eq : splitChild? row9409Orientation.signs box9409_11_gram11_left 0 0 5 6 (68887405659411) true = box9409_11_gram12_right := by decide +kernel

private def box9409_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram12_left.bind (run row9409Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9409_11_gram13_run0 : Option (Grid 12) := box9409_11_gram13_run0Rows.map Grid.ofRows
private theorem box9409_11_gram13_run0_eq : (box9409_11_gram12_left.bind (run row9409Orientation.signs 2 0xa652a265)) = box9409_11_gram13_run0 := by decide +kernel

private theorem box9409_11_gram13_run : box9409_11_gram12_left.bind (run row9409Orientation.signs 2 0xa652a265) = box9409_11_gram13_run0 :=
  box9409_11_gram13_run0_eq

def box9409_11_gram13 : Tree 12 := .close 2 0xa652a265
private theorem box9409_11_gram13_checked : box9409_11_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box9409_11_gram13_run (by decide +kernel)

private def box9409_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram12_right.bind (run row9409Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9409_11_gram14_run0 : Option (Grid 12) := box9409_11_gram14_run0Rows.map Grid.ofRows
private theorem box9409_11_gram14_run0_eq : (box9409_11_gram12_right.bind (run row9409Orientation.signs 1 0xa265)) = box9409_11_gram14_run0 := by decide +kernel

private theorem box9409_11_gram14_run : box9409_11_gram12_right.bind (run row9409Orientation.signs 1 0xa265) = box9409_11_gram14_run0 :=
  box9409_11_gram14_run0_eq

private def box9409_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram14_run0 0 0 6 9 (-96597973334867) false).map Grid.toRows)
private def box9409_11_gram14_left : Option (Grid 12) := box9409_11_gram14_leftRows.map Grid.ofRows
private theorem box9409_11_gram14_left_eq : splitChild? row9409Orientation.signs box9409_11_gram14_run0 0 0 6 9 (-96597973334867) false = box9409_11_gram14_left := by decide +kernel

private def box9409_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram14_run0 0 0 6 9 (-96597973334867) true).map Grid.toRows)
private def box9409_11_gram14_right : Option (Grid 12) := box9409_11_gram14_rightRows.map Grid.ofRows
private theorem box9409_11_gram14_right_eq : splitChild? row9409Orientation.signs box9409_11_gram14_run0 0 0 6 9 (-96597973334867) true = box9409_11_gram14_right := by decide +kernel

private def box9409_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram14_left.bind (run row9409Orientation.signs 3 0xb194b496a496))).map Grid.toRows)
private def box9409_11_gram15_run0 : Option (Grid 12) := box9409_11_gram15_run0Rows.map Grid.ofRows
private theorem box9409_11_gram15_run0_eq : (box9409_11_gram14_left.bind (run row9409Orientation.signs 3 0xb194b496a496)) = box9409_11_gram15_run0 := by decide +kernel

private theorem box9409_11_gram15_run : box9409_11_gram14_left.bind (run row9409Orientation.signs 3 0xb194b496a496) = box9409_11_gram15_run0 :=
  box9409_11_gram15_run0_eq

private def box9409_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram15_run0 0 0 5 6 (90583123286567) false).map Grid.toRows)
private def box9409_11_gram15_left : Option (Grid 12) := box9409_11_gram15_leftRows.map Grid.ofRows
private theorem box9409_11_gram15_left_eq : splitChild? row9409Orientation.signs box9409_11_gram15_run0 0 0 5 6 (90583123286567) false = box9409_11_gram15_left := by decide +kernel

private def box9409_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram15_run0 0 0 5 6 (90583123286567) true).map Grid.toRows)
private def box9409_11_gram15_right : Option (Grid 12) := box9409_11_gram15_rightRows.map Grid.ofRows
private theorem box9409_11_gram15_right_eq : splitChild? row9409Orientation.signs box9409_11_gram15_run0 0 0 5 6 (90583123286567) true = box9409_11_gram15_right := by decide +kernel

private def box9409_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram15_left.bind (run row9409Orientation.signs 5 0xb27676b982a69765a265))).map Grid.toRows)
private def box9409_11_gram16_run0 : Option (Grid 12) := box9409_11_gram16_run0Rows.map Grid.ofRows
private theorem box9409_11_gram16_run0_eq : (box9409_11_gram15_left.bind (run row9409Orientation.signs 5 0xb27676b982a69765a265)) = box9409_11_gram16_run0 := by decide +kernel

private theorem box9409_11_gram16_run : box9409_11_gram15_left.bind (run row9409Orientation.signs 5 0xb27676b982a69765a265) = box9409_11_gram16_run0 :=
  box9409_11_gram16_run0_eq

private def box9409_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram16_run0 0 0 6 9 (-107760287403551) false).map Grid.toRows)
private def box9409_11_gram16_left : Option (Grid 12) := box9409_11_gram16_leftRows.map Grid.ofRows
private theorem box9409_11_gram16_left_eq : splitChild? row9409Orientation.signs box9409_11_gram16_run0 0 0 6 9 (-107760287403551) false = box9409_11_gram16_left := by decide +kernel

private def box9409_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram16_run0 0 0 6 9 (-107760287403551) true).map Grid.toRows)
private def box9409_11_gram16_right : Option (Grid 12) := box9409_11_gram16_rightRows.map Grid.ofRows
private theorem box9409_11_gram16_right_eq : splitChild? row9409Orientation.signs box9409_11_gram16_run0 0 0 6 9 (-107760287403551) true = box9409_11_gram16_right := by decide +kernel

private def box9409_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram16_left.bind (run row9409Orientation.signs 31 0x408280424271823140312130321071834372874287328132823121308120321021848172874282412130321042a6a4962174a4b274b982a9b49697659265))).map Grid.toRows)
private def box9409_11_gram17_run0 : Option (Grid 12) := box9409_11_gram17_run0Rows.map Grid.ofRows
private theorem box9409_11_gram17_run0_eq : (box9409_11_gram16_left.bind (run row9409Orientation.signs 31 0x408280424271823140312130321071834372874287328132823121308120321021848172874282412130321042a6a4962174a4b274b982a9b49697659265)) = box9409_11_gram17_run0 := by decide +kernel

private theorem box9409_11_gram17_run : box9409_11_gram16_left.bind (run row9409Orientation.signs 31 0x408280424271823140312130321071834372874287328132823121308120321021848172874282412130321042a6a4962174a4b274b982a9b49697659265) = box9409_11_gram17_run0 :=
  box9409_11_gram17_run0_eq

def box9409_11_gram17 : Tree 12 := .close 31 0x408280424271823140312130321071834372874287328132823121308120321021848172874282412130321042a6a4962174a4b274b982a9b49697659265
private theorem box9409_11_gram17_checked : box9409_11_gram17.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box9409_11_gram17_run (by decide +kernel)

private def box9409_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram16_right.bind (run row9409Orientation.signs 13 0x421040a82184a062604242a6a49681966084a4b986a9b4968694))).map Grid.toRows)
private def box9409_11_gram18_run0 : Option (Grid 12) := box9409_11_gram18_run0Rows.map Grid.ofRows
private theorem box9409_11_gram18_run0_eq : (box9409_11_gram16_right.bind (run row9409Orientation.signs 13 0x421040a82184a062604242a6a49681966084a4b986a9b4968694)) = box9409_11_gram18_run0 := by decide +kernel

private theorem box9409_11_gram18_run : box9409_11_gram16_right.bind (run row9409Orientation.signs 13 0x421040a82184a062604242a6a49681966084a4b986a9b4968694) = box9409_11_gram18_run0 :=
  box9409_11_gram18_run0_eq

def box9409_11_gram18 : Tree 12 := .close 13 0x421040a82184a062604242a6a49681966084a4b986a9b4968694
private theorem box9409_11_gram18_checked : box9409_11_gram18.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box9409_11_gram18_run (by decide +kernel)

def box9409_11_gram16 : Tree 12 := .split 5 0xb27676b982a69765a265 6 9 (-107760287403551) box9409_11_gram17 box9409_11_gram18
private theorem box9409_11_gram16_checked : box9409_11_gram16.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box9409_11_gram16_run box9409_11_gram16_left_eq box9409_11_gram16_right_eq box9409_11_gram17_checked box9409_11_gram18_checked

private def box9409_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram15_right.bind (run row9409Orientation.signs 30 0x80424031428082408230421032102184814343824082823182302130321042a621a6a184a4b2a1b2a152b276517676b982a982a69765a26592655164))).map Grid.toRows)
private def box9409_11_gram19_run0 : Option (Grid 12) := box9409_11_gram19_run0Rows.map Grid.ofRows
private theorem box9409_11_gram19_run0_eq : (box9409_11_gram15_right.bind (run row9409Orientation.signs 30 0x80424031428082408230421032102184814343824082823182302130321042a621a6a184a4b2a1b2a152b276517676b982a982a69765a26592655164)) = box9409_11_gram19_run0 := by decide +kernel

private theorem box9409_11_gram19_run : box9409_11_gram15_right.bind (run row9409Orientation.signs 30 0x80424031428082408230421032102184814343824082823182302130321042a621a6a184a4b2a1b2a152b276517676b982a982a69765a26592655164) = box9409_11_gram19_run0 :=
  box9409_11_gram19_run0_eq

def box9409_11_gram19 : Tree 12 := .close 30 0x80424031428082408230421032102184814343824082823182302130321042a621a6a184a4b2a1b2a152b276517676b982a982a69765a26592655164
private theorem box9409_11_gram19_checked : box9409_11_gram19.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box9409_11_gram19_run (by decide +kernel)

def box9409_11_gram15 : Tree 12 := .split 3 0xb194b496a496 5 6 (90583123286567) box9409_11_gram16 box9409_11_gram19
private theorem box9409_11_gram15_checked : box9409_11_gram15.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box9409_11_gram15_run box9409_11_gram15_left_eq box9409_11_gram15_right_eq box9409_11_gram16_checked box9409_11_gram19_checked

private def box9409_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram14_right.bind (run row9409Orientation.signs 15 0x421021844082823121303210218482313210218482a6819686a986949164))).map Grid.toRows)
private def box9409_11_gram20_run0 : Option (Grid 12) := box9409_11_gram20_run0Rows.map Grid.ofRows
private theorem box9409_11_gram20_run0_eq : (box9409_11_gram14_right.bind (run row9409Orientation.signs 15 0x421021844082823121303210218482313210218482a6819686a986949164)) = box9409_11_gram20_run0 := by decide +kernel

private theorem box9409_11_gram20_run : box9409_11_gram14_right.bind (run row9409Orientation.signs 15 0x421021844082823121303210218482313210218482a6819686a986949164) = box9409_11_gram20_run0 :=
  box9409_11_gram20_run0_eq

def box9409_11_gram20 : Tree 12 := .close 15 0x421021844082823121303210218482313210218482a6819686a986949164
private theorem box9409_11_gram20_checked : box9409_11_gram20.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box9409_11_gram20_run (by decide +kernel)

def box9409_11_gram14 : Tree 12 := .split 1 0xa265 6 9 (-96597973334867) box9409_11_gram15 box9409_11_gram20
private theorem box9409_11_gram14_checked : box9409_11_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box9409_11_gram14_run box9409_11_gram14_left_eq box9409_11_gram14_right_eq box9409_11_gram15_checked box9409_11_gram20_checked

def box9409_11_gram12 : Tree 12 := .split 0 0x0 5 6 (68887405659411) box9409_11_gram13 box9409_11_gram14
private theorem box9409_11_gram12_checked : box9409_11_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box9409_11_gram12_run box9409_11_gram12_left_eq box9409_11_gram12_right_eq box9409_11_gram13_checked box9409_11_gram14_checked

private def box9409_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram11_right.bind (run row9409Orientation.signs 19 0x8321328082402130321021b882a642a68196a486b276b1949684b864986486a9b49686949164))).map Grid.toRows)
private def box9409_11_gram21_run0 : Option (Grid 12) := box9409_11_gram21_run0Rows.map Grid.ofRows
private theorem box9409_11_gram21_run0_eq : (box9409_11_gram11_right.bind (run row9409Orientation.signs 19 0x8321328082402130321021b882a642a68196a486b276b1949684b864986486a9b49686949164)) = box9409_11_gram21_run0 := by decide +kernel

private theorem box9409_11_gram21_run : box9409_11_gram11_right.bind (run row9409Orientation.signs 19 0x8321328082402130321021b882a642a68196a486b276b1949684b864986486a9b49686949164) = box9409_11_gram21_run0 :=
  box9409_11_gram21_run0_eq

def box9409_11_gram21 : Tree 12 := .close 19 0x8321328082402130321021b882a642a68196a486b276b1949684b864986486a9b49686949164
private theorem box9409_11_gram21_checked : box9409_11_gram21.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box9409_11_gram21_run (by decide +kernel)

def box9409_11_gram11 : Tree 12 := .split 5 0x81434310a26540314310 6 9 (-74273345197499) box9409_11_gram12 box9409_11_gram21
private theorem box9409_11_gram11_checked : box9409_11_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box9409_11_gram11_run box9409_11_gram11_left_eq box9409_11_gram11_right_eq box9409_11_gram12_checked box9409_11_gram21_checked

private def box9409_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram10_right.bind (run row9409Orientation.signs 18 0xa0625476a2656574765474b954769765765474b95062605265719765b465746560845164))).map Grid.toRows)
private def box9409_11_gram22_run0 : Option (Grid 12) := box9409_11_gram22_run0Rows.map Grid.ofRows
private theorem box9409_11_gram22_run0_eq : (box9409_11_gram10_right.bind (run row9409Orientation.signs 18 0xa0625476a2656574765474b954769765765474b95062605265719765b465746560845164)) = box9409_11_gram22_run0 := by decide +kernel

private theorem box9409_11_gram22_run : box9409_11_gram10_right.bind (run row9409Orientation.signs 18 0xa0625476a2656574765474b954769765765474b95062605265719765b465746560845164) = box9409_11_gram22_run0 :=
  box9409_11_gram22_run0_eq

private def box9409_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram22_run0 0 0 6 9 (-74273345197499) false).map Grid.toRows)
private def box9409_11_gram22_left : Option (Grid 12) := box9409_11_gram22_leftRows.map Grid.ofRows
private theorem box9409_11_gram22_left_eq : splitChild? row9409Orientation.signs box9409_11_gram22_run0 0 0 6 9 (-74273345197499) false = box9409_11_gram22_left := by decide +kernel

private def box9409_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_11_gram22_run0 0 0 6 9 (-74273345197499) true).map Grid.toRows)
private def box9409_11_gram22_right : Option (Grid 12) := box9409_11_gram22_rightRows.map Grid.ofRows
private theorem box9409_11_gram22_right_eq : splitChild? row9409Orientation.signs box9409_11_gram22_run0 0 0 6 9 (-74273345197499) true = box9409_11_gram22_right := by decide +kernel

private def box9409_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram22_left.bind (run row9409Orientation.signs 26 0x31828132823182402130321082a6427686a5218486547654825481728542854082a982a65476a265926565748764765474b99765))).map Grid.toRows)
private def box9409_11_gram23_run0 : Option (Grid 12) := box9409_11_gram23_run0Rows.map Grid.ofRows
private theorem box9409_11_gram23_run0_eq : (box9409_11_gram22_left.bind (run row9409Orientation.signs 26 0x31828132823182402130321082a6427686a5218486547654825481728542854082a982a65476a265926565748764765474b99765)) = box9409_11_gram23_run0 := by decide +kernel

private theorem box9409_11_gram23_run : box9409_11_gram22_left.bind (run row9409Orientation.signs 26 0x31828132823182402130321082a6427686a5218486547654825481728542854082a982a65476a265926565748764765474b99765) = box9409_11_gram23_run0 :=
  box9409_11_gram23_run0_eq

def box9409_11_gram23 : Tree 12 := .close 26 0x31828132823182402130321082a6427686a5218486547654825481728542854082a982a65476a265926565748764765474b99765
private theorem box9409_11_gram23_checked : box9409_11_gram23.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box9409_11_gram23_run (by decide +kernel)

private def box9409_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_11_gram22_right.bind (run row9409Orientation.signs 12 0x40a8a498a096a986a4869086968460849864904186a98694))).map Grid.toRows)
private def box9409_11_gram24_run0 : Option (Grid 12) := box9409_11_gram24_run0Rows.map Grid.ofRows
private theorem box9409_11_gram24_run0_eq : (box9409_11_gram22_right.bind (run row9409Orientation.signs 12 0x40a8a498a096a986a4869086968460849864904186a98694)) = box9409_11_gram24_run0 := by decide +kernel

private theorem box9409_11_gram24_run : box9409_11_gram22_right.bind (run row9409Orientation.signs 12 0x40a8a498a096a986a4869086968460849864904186a98694) = box9409_11_gram24_run0 :=
  box9409_11_gram24_run0_eq

def box9409_11_gram24 : Tree 12 := .close 12 0x40a8a498a096a986a4869086968460849864904186a98694
private theorem box9409_11_gram24_checked : box9409_11_gram24.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box9409_11_gram24_run (by decide +kernel)

def box9409_11_gram22 : Tree 12 := .split 18 0xa0625476a2656574765474b954769765765474b95062605265719765b465746560845164 6 9 (-74273345197499) box9409_11_gram23 box9409_11_gram24
private theorem box9409_11_gram22_checked : box9409_11_gram22.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box9409_11_gram22_run box9409_11_gram22_left_eq box9409_11_gram22_right_eq box9409_11_gram23_checked box9409_11_gram24_checked

def box9409_11_gram10 : Tree 12 := .split 33 0x403143802140403143804310403143804310824140314380214043104031438043104031438043104031438043104031438043104031438043104031438086949164 5 6 (112278840913724) box9409_11_gram11 box9409_11_gram22
private theorem box9409_11_gram10_checked : box9409_11_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_11_gram10_run box9409_11_gram10_left_eq box9409_11_gram10_right_eq box9409_11_gram11_checked box9409_11_gram22_checked

def box9409_11_gram0 : Tree 12 := .split 1 0x5042 6 9 (-118922601472235) box9409_11_gram1 box9409_11_gram10
private theorem box9409_11_gram0_checked : box9409_11_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_11_start = true :=
  Tree.checkToFrom_split_eq box9409_11_gram0_run box9409_11_gram0_left_eq box9409_11_gram0_right_eq box9409_11_gram1_checked box9409_11_gram10_checked

def box9409_11 : CoherenceTree 12 := .box box9409_11_gram0

theorem box9409_11_checked : box9409_11.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box9409_11_gram0)
    box9409_11_start_eq box9409_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

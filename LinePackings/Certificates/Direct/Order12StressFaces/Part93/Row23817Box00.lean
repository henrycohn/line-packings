module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23817_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box23817_0_start : Option (Grid 12) := box23817_0_startRows.map Grid.ofRows
private theorem box23817_0_start_eq : (some (angleStart row23817Pattern row23817Cuts (203787883138514, 204157319045446))) = box23817_0_start := by decide +kernel

private def box23817_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_start.bind (run row23817Orientation.signs 2 0xb0622160))).map Grid.toRows)
private def box23817_0_gram0_run0 : Option (Grid 12) := box23817_0_gram0_run0Rows.map Grid.ofRows
private theorem box23817_0_gram0_run0_eq : (box23817_0_start.bind (run row23817Orientation.signs 2 0xb0622160)) = box23817_0_gram0_run0 := by decide +kernel

private theorem box23817_0_gram0_run : box23817_0_start.bind (run row23817Orientation.signs 2 0xb0622160) = box23817_0_gram0_run0 :=
  box23817_0_gram0_run0_eq

private def box23817_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram0_run0 0 0 0 7 (127984477941195) false).map Grid.toRows)
private def box23817_0_gram0_left : Option (Grid 12) := box23817_0_gram0_leftRows.map Grid.ofRows
private theorem box23817_0_gram0_left_eq : splitChild? row23817Orientation.signs box23817_0_gram0_run0 0 0 0 7 (127984477941195) false = box23817_0_gram0_left := by decide +kernel

private def box23817_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram0_run0 0 0 0 7 (127984477941195) true).map Grid.toRows)
private def box23817_0_gram0_right : Option (Grid 12) := box23817_0_gram0_rightRows.map Grid.ofRows
private theorem box23817_0_gram0_right_eq : splitChild? row23817Orientation.signs box23817_0_gram0_run0 0 0 0 7 (127984477941195) true = box23817_0_gram0_right := by decide +kernel

private def box23817_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram0_left.bind (run row23817Orientation.signs 4 0x7032321021303210))).map Grid.toRows)
private def box23817_0_gram1_run0 : Option (Grid 12) := box23817_0_gram1_run0Rows.map Grid.ofRows
private theorem box23817_0_gram1_run0_eq : (box23817_0_gram0_left.bind (run row23817Orientation.signs 4 0x7032321021303210)) = box23817_0_gram1_run0 := by decide +kernel

private theorem box23817_0_gram1_run : box23817_0_gram0_left.bind (run row23817Orientation.signs 4 0x7032321021303210) = box23817_0_gram1_run0 :=
  box23817_0_gram1_run0_eq

private def box23817_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram1_run0 0 0 0 7 (89898087270320) false).map Grid.toRows)
private def box23817_0_gram1_left : Option (Grid 12) := box23817_0_gram1_leftRows.map Grid.ofRows
private theorem box23817_0_gram1_left_eq : splitChild? row23817Orientation.signs box23817_0_gram1_run0 0 0 0 7 (89898087270320) false = box23817_0_gram1_left := by decide +kernel

private def box23817_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram1_run0 0 0 0 7 (89898087270320) true).map Grid.toRows)
private def box23817_0_gram1_right : Option (Grid 12) := box23817_0_gram1_rightRows.map Grid.ofRows
private theorem box23817_0_gram1_right_eq : splitChild? row23817Orientation.signs box23817_0_gram1_run0 0 0 0 7 (89898087270320) true = box23817_0_gram1_right := by decide +kernel

private def box23817_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_0_gram2_run0 : Option (Grid 12) := box23817_0_gram2_run0Rows.map Grid.ofRows
private theorem box23817_0_gram2_run0_eq : (box23817_0_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_0_gram2_run0 := by decide +kernel

private theorem box23817_0_gram2_run : box23817_0_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_0_gram2_run0 :=
  box23817_0_gram2_run0_eq

def box23817_0_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_0_gram2_checked : box23817_0_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram2_run (by decide +kernel)

private def box23817_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram1_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
private def box23817_0_gram3_run0 : Option (Grid 12) := box23817_0_gram3_run0Rows.map Grid.ofRows
private theorem box23817_0_gram3_run0_eq : (box23817_0_gram1_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_0_gram3_run0 := by decide +kernel

private theorem box23817_0_gram3_run : box23817_0_gram1_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_0_gram3_run0 :=
  box23817_0_gram3_run0_eq

private def box23817_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram3_run0 0 0 1 2 (77491829072889) false).map Grid.toRows)
private def box23817_0_gram3_left : Option (Grid 12) := box23817_0_gram3_leftRows.map Grid.ofRows
private theorem box23817_0_gram3_left_eq : splitChild? row23817Orientation.signs box23817_0_gram3_run0 0 0 1 2 (77491829072889) false = box23817_0_gram3_left := by decide +kernel

private def box23817_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram3_run0 0 0 1 2 (77491829072889) true).map Grid.toRows)
private def box23817_0_gram3_right : Option (Grid 12) := box23817_0_gram3_rightRows.map Grid.ofRows
private theorem box23817_0_gram3_right_eq : splitChild? row23817Orientation.signs box23817_0_gram3_run0 0 0 1 2 (77491829072889) true = box23817_0_gram3_right := by decide +kernel

private def box23817_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram3_left.bind (run row23817Orientation.signs 32 0x743074a994a797a4945354714321549097604260716074a994a797a494537532735176216490549097607160743094a7945371536152543273517621532143219760426071602160743076207320321071536152605276215321432150214260216076207153605275327351532150217120612042103210))).map Grid.toRows)
private def box23817_0_gram4_run0 : Option (Grid 12) := box23817_0_gram4_run0Rows.map Grid.ofRows
private theorem box23817_0_gram4_run0_eq : (box23817_0_gram3_left.bind (run row23817Orientation.signs 32 0x743074a994a797a4945354714321549097604260716074a994a797a494537532735176216490549097607160743094a7945371536152543273517621532143219760426071602160743076207320321071536152605276215321432150214260216076207153605275327351532150217120612042103210)) = box23817_0_gram4_run0 := by decide +kernel

private def box23817_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram4_run0.bind (run row23817Orientation.signs 28 0x743074a994a797a4945354714321549097604260716074a994a797a494537532735176216490549097607160743094a79453715361525432))).map Grid.toRows)
private def box23817_0_gram4_run32 : Option (Grid 12) := box23817_0_gram4_run32Rows.map Grid.ofRows
private theorem box23817_0_gram4_run32_eq : (box23817_0_gram4_run0.bind (run row23817Orientation.signs 28 0x743074a994a797a4945354714321549097604260716074a994a797a494537532735176216490549097607160743094a79453715361525432)) = box23817_0_gram4_run32 := by decide +kernel

private theorem box23817_0_gram4_run : box23817_0_gram3_left.bind (run row23817Orientation.signs 60 0x743074a994a797a4945354714321549097604260716074a994a797a494537532735176216490549097607160743094a7945371536152543273517621532143219760426071602160743076207320321071536152605276215321432150214260216076207153605275327351532150217120612042103210) = box23817_0_gram4_run32 :=
  run_from_eq row23817Orientation.signs 32 28 0x743074a994a797a4945354714321549097604260716074a994a797a494537532735176216490549097607160743094a7945371536152543273517621532143219760426071602160743076207320321071536152605276215321432150214260216076207153605275327351532150217120612042103210 box23817_0_gram4_run0_eq (box23817_0_gram4_run32_eq)

def box23817_0_gram4 : Tree 12 := .close 60 0x743074a994a797a4945354714321549097604260716074a994a797a494537532735176216490549097607160743094a7945371536152543273517621532143219760426071602160743076207320321071536152605276215321432150214260216076207153605275327351532150217120612042103210
private theorem box23817_0_gram4_checked : box23817_0_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram4_run (by decide +kernel)

private def box23817_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram3_right.bind (run row23817Orientation.signs 11 0x73217130732073107132703232107130213073203210))).map Grid.toRows)
private def box23817_0_gram5_run0 : Option (Grid 12) := box23817_0_gram5_run0Rows.map Grid.ofRows
private theorem box23817_0_gram5_run0_eq : (box23817_0_gram3_right.bind (run row23817Orientation.signs 11 0x73217130732073107132703232107130213073203210)) = box23817_0_gram5_run0 := by decide +kernel

private theorem box23817_0_gram5_run : box23817_0_gram3_right.bind (run row23817Orientation.signs 11 0x73217130732073107132703232107130213073203210) = box23817_0_gram5_run0 :=
  box23817_0_gram5_run0_eq

def box23817_0_gram5 : Tree 12 := .close 11 0x73217130732073107132703232107130213073203210
private theorem box23817_0_gram5_checked : box23817_0_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_0_gram5_run (by decide +kernel)

def box23817_0_gram3 : Tree 12 := .split 1 0x2130 1 2 (77491829072889) box23817_0_gram4 box23817_0_gram5
private theorem box23817_0_gram3_checked : box23817_0_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram3_run box23817_0_gram3_left_eq box23817_0_gram3_right_eq box23817_0_gram4_checked box23817_0_gram5_checked

def box23817_0_gram1 : Tree 12 := .split 4 0x7032321021303210 0 7 (89898087270320) box23817_0_gram2 box23817_0_gram3
private theorem box23817_0_gram1_checked : box23817_0_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_0_gram1_run box23817_0_gram1_left_eq box23817_0_gram1_right_eq box23817_0_gram2_checked box23817_0_gram3_checked

private def box23817_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram0_right.bind (run row23817Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
private def box23817_0_gram6_run0 : Option (Grid 12) := box23817_0_gram6_run0Rows.map Grid.ofRows
private theorem box23817_0_gram6_run0_eq : (box23817_0_gram0_right.bind (run row23817Orientation.signs 4 0x2130321021303210)) = box23817_0_gram6_run0 := by decide +kernel

private theorem box23817_0_gram6_run : box23817_0_gram0_right.bind (run row23817Orientation.signs 4 0x2130321021303210) = box23817_0_gram6_run0 :=
  box23817_0_gram6_run0_eq

private def box23817_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram6_run0 0 0 0 7 (166070898493320) false).map Grid.toRows)
private def box23817_0_gram6_left : Option (Grid 12) := box23817_0_gram6_leftRows.map Grid.ofRows
private theorem box23817_0_gram6_left_eq : splitChild? row23817Orientation.signs box23817_0_gram6_run0 0 0 0 7 (166070898493320) false = box23817_0_gram6_left := by decide +kernel

private def box23817_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram6_run0 0 0 0 7 (166070898493320) true).map Grid.toRows)
private def box23817_0_gram6_right : Option (Grid 12) := box23817_0_gram6_rightRows.map Grid.ofRows
private theorem box23817_0_gram6_right_eq : splitChild? row23817Orientation.signs box23817_0_gram6_run0 0 0 0 7 (166070898493320) true = box23817_0_gram6_right := by decide +kernel

private theorem box23817_0_gram7_run : box23817_0_gram6_left.bind (run row23817Orientation.signs 0 0x0) = box23817_0_gram6_left :=
  run_from_zero row23817Orientation.signs 0 box23817_0_gram6_left

private def box23817_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram6_left 0 0 1 2 (77416948806765) false).map Grid.toRows)
private def box23817_0_gram7_left : Option (Grid 12) := box23817_0_gram7_leftRows.map Grid.ofRows
private theorem box23817_0_gram7_left_eq : splitChild? row23817Orientation.signs box23817_0_gram6_left 0 0 1 2 (77416948806765) false = box23817_0_gram7_left := by decide +kernel

private def box23817_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram6_left 0 0 1 2 (77416948806765) true).map Grid.toRows)
private def box23817_0_gram7_right : Option (Grid 12) := box23817_0_gram7_rightRows.map Grid.ofRows
private theorem box23817_0_gram7_right_eq : splitChild? row23817Orientation.signs box23817_0_gram6_left 0 0 1 2 (77416948806765) true = box23817_0_gram7_right := by decide +kernel

private def box23817_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram7_left.bind (run row23817Orientation.signs 4 0x2160615260525021))).map Grid.toRows)
private def box23817_0_gram8_run0 : Option (Grid 12) := box23817_0_gram8_run0Rows.map Grid.ofRows
private theorem box23817_0_gram8_run0_eq : (box23817_0_gram7_left.bind (run row23817Orientation.signs 4 0x2160615260525021)) = box23817_0_gram8_run0 := by decide +kernel

private theorem box23817_0_gram8_run : box23817_0_gram7_left.bind (run row23817Orientation.signs 4 0x2160615260525021) = box23817_0_gram8_run0 :=
  box23817_0_gram8_run0_eq

private def box23817_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram8_run0 0 0 0 7 (147027688217257) false).map Grid.toRows)
private def box23817_0_gram8_left : Option (Grid 12) := box23817_0_gram8_leftRows.map Grid.ofRows
private theorem box23817_0_gram8_left_eq : splitChild? row23817Orientation.signs box23817_0_gram8_run0 0 0 0 7 (147027688217257) false = box23817_0_gram8_left := by decide +kernel

private def box23817_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram8_run0 0 0 0 7 (147027688217257) true).map Grid.toRows)
private def box23817_0_gram8_right : Option (Grid 12) := box23817_0_gram8_rightRows.map Grid.ofRows
private theorem box23817_0_gram8_right_eq : splitChild? row23817Orientation.signs box23817_0_gram8_run0 0 0 0 7 (147027688217257) true = box23817_0_gram8_right := by decide +kernel

private theorem box23817_0_gram9_run : box23817_0_gram8_left.bind (run row23817Orientation.signs 0 0x0) = box23817_0_gram8_left :=
  run_from_zero row23817Orientation.signs 0 box23817_0_gram8_left

private def box23817_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram8_left 0 0 1 2 (63260141484909) false).map Grid.toRows)
private def box23817_0_gram9_left : Option (Grid 12) := box23817_0_gram9_leftRows.map Grid.ofRows
private theorem box23817_0_gram9_left_eq : splitChild? row23817Orientation.signs box23817_0_gram8_left 0 0 1 2 (63260141484909) false = box23817_0_gram9_left := by decide +kernel

private def box23817_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram8_left 0 0 1 2 (63260141484909) true).map Grid.toRows)
private def box23817_0_gram9_right : Option (Grid 12) := box23817_0_gram9_rightRows.map Grid.ofRows
private theorem box23817_0_gram9_right_eq : splitChild? row23817Orientation.signs box23817_0_gram8_left 0 0 1 2 (63260141484909) true = box23817_0_gram9_right := by decide +kernel

private def box23817_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram9_left.bind (run row23817Orientation.signs 8 0x76a9a671762197607160762060216120))).map Grid.toRows)
private def box23817_0_gram10_run0 : Option (Grid 12) := box23817_0_gram10_run0Rows.map Grid.ofRows
private theorem box23817_0_gram10_run0_eq : (box23817_0_gram9_left.bind (run row23817Orientation.signs 8 0x76a9a671762197607160762060216120)) = box23817_0_gram10_run0 := by decide +kernel

private theorem box23817_0_gram10_run : box23817_0_gram9_left.bind (run row23817Orientation.signs 8 0x76a9a671762197607160762060216120) = box23817_0_gram10_run0 :=
  box23817_0_gram10_run0_eq

def box23817_0_gram10 : Tree 12 := .close 8 0x76a9a671762197607160762060216120
private theorem box23817_0_gram10_checked : box23817_0_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram10_run (by decide +kernel)

private def box23817_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram9_right.bind (run row23817Orientation.signs 5 0x61526052532150213210))).map Grid.toRows)
private def box23817_0_gram11_run0 : Option (Grid 12) := box23817_0_gram11_run0Rows.map Grid.ofRows
private theorem box23817_0_gram11_run0_eq : (box23817_0_gram9_right.bind (run row23817Orientation.signs 5 0x61526052532150213210)) = box23817_0_gram11_run0 := by decide +kernel

private theorem box23817_0_gram11_run : box23817_0_gram9_right.bind (run row23817Orientation.signs 5 0x61526052532150213210) = box23817_0_gram11_run0 :=
  box23817_0_gram11_run0_eq

private def box23817_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram11_run0 0 0 0 7 (137506083079226) false).map Grid.toRows)
private def box23817_0_gram11_left : Option (Grid 12) := box23817_0_gram11_leftRows.map Grid.ofRows
private theorem box23817_0_gram11_left_eq : splitChild? row23817Orientation.signs box23817_0_gram11_run0 0 0 0 7 (137506083079226) false = box23817_0_gram11_left := by decide +kernel

private def box23817_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram11_run0 0 0 0 7 (137506083079226) true).map Grid.toRows)
private def box23817_0_gram11_right : Option (Grid 12) := box23817_0_gram11_rightRows.map Grid.ofRows
private theorem box23817_0_gram11_right_eq : splitChild? row23817Orientation.signs box23817_0_gram11_run0 0 0 0 7 (137506083079226) true = box23817_0_gram11_right := by decide +kernel

private def box23817_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram11_left.bind (run row23817Orientation.signs 6 0x76a99753a671762073207120))).map Grid.toRows)
private def box23817_0_gram12_run0 : Option (Grid 12) := box23817_0_gram12_run0Rows.map Grid.ofRows
private theorem box23817_0_gram12_run0_eq : (box23817_0_gram11_left.bind (run row23817Orientation.signs 6 0x76a99753a671762073207120)) = box23817_0_gram12_run0 := by decide +kernel

private theorem box23817_0_gram12_run : box23817_0_gram11_left.bind (run row23817Orientation.signs 6 0x76a99753a671762073207120) = box23817_0_gram12_run0 :=
  box23817_0_gram12_run0_eq

def box23817_0_gram12 : Tree 12 := .close 6 0x76a99753a671762073207120
private theorem box23817_0_gram12_checked : box23817_0_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram12_run (by decide +kernel)

private def box23817_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram11_right.bind (run row23817Orientation.signs 8 0x706276a997537532a671762173217120))).map Grid.toRows)
private def box23817_0_gram13_run0 : Option (Grid 12) := box23817_0_gram13_run0Rows.map Grid.ofRows
private theorem box23817_0_gram13_run0_eq : (box23817_0_gram11_right.bind (run row23817Orientation.signs 8 0x706276a997537532a671762173217120)) = box23817_0_gram13_run0 := by decide +kernel

private theorem box23817_0_gram13_run : box23817_0_gram11_right.bind (run row23817Orientation.signs 8 0x706276a997537532a671762173217120) = box23817_0_gram13_run0 :=
  box23817_0_gram13_run0_eq

def box23817_0_gram13 : Tree 12 := .close 8 0x706276a997537532a671762173217120
private theorem box23817_0_gram13_checked : box23817_0_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box23817_0_gram13_run (by decide +kernel)

def box23817_0_gram11 : Tree 12 := .split 5 0x61526052532150213210 0 7 (137506083079226) box23817_0_gram12 box23817_0_gram13
private theorem box23817_0_gram11_checked : box23817_0_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram11_run box23817_0_gram11_left_eq box23817_0_gram11_right_eq box23817_0_gram12_checked box23817_0_gram13_checked

def box23817_0_gram9 : Tree 12 := .split 0 0x0 1 2 (63260141484909) box23817_0_gram10 box23817_0_gram11
private theorem box23817_0_gram9_checked : box23817_0_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box23817_0_gram9_run box23817_0_gram9_left_eq box23817_0_gram9_right_eq box23817_0_gram10_checked box23817_0_gram11_checked

private def box23817_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram8_right.bind (run row23817Orientation.signs 3 0x976076217120))).map Grid.toRows)
private def box23817_0_gram14_run0 : Option (Grid 12) := box23817_0_gram14_run0Rows.map Grid.ofRows
private theorem box23817_0_gram14_run0_eq : (box23817_0_gram8_right.bind (run row23817Orientation.signs 3 0x976076217120)) = box23817_0_gram14_run0 := by decide +kernel

private theorem box23817_0_gram14_run : box23817_0_gram8_right.bind (run row23817Orientation.signs 3 0x976076217120) = box23817_0_gram14_run0 :=
  box23817_0_gram14_run0_eq

private def box23817_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram14_run0 0 0 1 2 (63260141484909) false).map Grid.toRows)
private def box23817_0_gram14_left : Option (Grid 12) := box23817_0_gram14_leftRows.map Grid.ofRows
private theorem box23817_0_gram14_left_eq : splitChild? row23817Orientation.signs box23817_0_gram14_run0 0 0 1 2 (63260141484909) false = box23817_0_gram14_left := by decide +kernel

private def box23817_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram14_run0 0 0 1 2 (63260141484909) true).map Grid.toRows)
private def box23817_0_gram14_right : Option (Grid 12) := box23817_0_gram14_rightRows.map Grid.ofRows
private theorem box23817_0_gram14_right_eq : splitChild? row23817Orientation.signs box23817_0_gram14_run0 0 0 1 2 (63260141484909) true = box23817_0_gram14_right := by decide +kernel

private def box23817_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram14_left.bind (run row23817Orientation.signs 32 0x764164b074a994a797a4b063b38260528271746140617621502194b064b09760716021607620631094a7b963b0639753b382b36263526052753282717461325176216421b3217321532150217120612042103210))).map Grid.toRows)
private def box23817_0_gram15_run0 : Option (Grid 12) := box23817_0_gram15_run0Rows.map Grid.ofRows
private theorem box23817_0_gram15_run0_eq : (box23817_0_gram14_left.bind (run row23817Orientation.signs 32 0x764164b074a994a797a4b063b38260528271746140617621502194b064b09760716021607620631094a7b963b0639753b382b36263526052753282717461325176216421b3217321532150217120612042103210)) = box23817_0_gram15_run0 := by decide +kernel

private def box23817_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram15_run0.bind (run row23817Orientation.signs 10 0x764164b074a994a797a4b063b382605282717461))).map Grid.toRows)
private def box23817_0_gram15_run32 : Option (Grid 12) := box23817_0_gram15_run32Rows.map Grid.ofRows
private theorem box23817_0_gram15_run32_eq : (box23817_0_gram15_run0.bind (run row23817Orientation.signs 10 0x764164b074a994a797a4b063b382605282717461)) = box23817_0_gram15_run32 := by decide +kernel

private theorem box23817_0_gram15_run : box23817_0_gram14_left.bind (run row23817Orientation.signs 42 0x764164b074a994a797a4b063b38260528271746140617621502194b064b09760716021607620631094a7b963b0639753b382b36263526052753282717461325176216421b3217321532150217120612042103210) = box23817_0_gram15_run32 :=
  run_from_eq row23817Orientation.signs 32 10 0x764164b074a994a797a4b063b38260528271746140617621502194b064b09760716021607620631094a7b963b0639753b382b36263526052753282717461325176216421b3217321532150217120612042103210 box23817_0_gram15_run0_eq (box23817_0_gram15_run32_eq)

def box23817_0_gram15 : Tree 12 := .close 42 0x764164b074a994a797a4b063b38260528271746140617621502194b064b09760716021607620631094a7b963b0639753b382b36263526052753282717461325176216421b3217321532150217120612042103210
private theorem box23817_0_gram15_checked : box23817_0_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram15_run (by decide +kernel)

private def box23817_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram14_right.bind (run row23817Orientation.signs 19 0x916292319162923191629231546191609153b362635261526052753273215321502171203210))).map Grid.toRows)
private def box23817_0_gram16_run0 : Option (Grid 12) := box23817_0_gram16_run0Rows.map Grid.ofRows
private theorem box23817_0_gram16_run0_eq : (box23817_0_gram14_right.bind (run row23817Orientation.signs 19 0x916292319162923191629231546191609153b362635261526052753273215321502171203210)) = box23817_0_gram16_run0 := by decide +kernel

private theorem box23817_0_gram16_run : box23817_0_gram14_right.bind (run row23817Orientation.signs 19 0x916292319162923191629231546191609153b362635261526052753273215321502171203210) = box23817_0_gram16_run0 :=
  box23817_0_gram16_run0_eq

private def box23817_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram16_run0 0 0 0 7 (156549293355288) false).map Grid.toRows)
private def box23817_0_gram16_left : Option (Grid 12) := box23817_0_gram16_leftRows.map Grid.ofRows
private theorem box23817_0_gram16_left_eq : splitChild? row23817Orientation.signs box23817_0_gram16_run0 0 0 0 7 (156549293355288) false = box23817_0_gram16_left := by decide +kernel

private def box23817_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram16_run0 0 0 0 7 (156549293355288) true).map Grid.toRows)
private def box23817_0_gram16_right : Option (Grid 12) := box23817_0_gram16_rightRows.map Grid.ofRows
private theorem box23817_0_gram16_right_eq : splitChild? row23817Orientation.signs box23817_0_gram16_run0 0 0 0 7 (156549293355288) true = box23817_0_gram16_right := by decide +kernel

private def box23817_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram16_left.bind (run row23817Orientation.signs 24 0xa390a370736076a963a990a797a6a396a096a076a693a372a671976076a9a396a29697537532a6719231762173217120))).map Grid.toRows)
private def box23817_0_gram17_run0 : Option (Grid 12) := box23817_0_gram17_run0Rows.map Grid.ofRows
private theorem box23817_0_gram17_run0_eq : (box23817_0_gram16_left.bind (run row23817Orientation.signs 24 0xa390a370736076a963a990a797a6a396a096a076a693a372a671976076a9a396a29697537532a6719231762173217120)) = box23817_0_gram17_run0 := by decide +kernel

private theorem box23817_0_gram17_run : box23817_0_gram16_left.bind (run row23817Orientation.signs 24 0xa390a370736076a963a990a797a6a396a096a076a693a372a671976076a9a396a29697537532a6719231762173217120) = box23817_0_gram17_run0 :=
  box23817_0_gram17_run0_eq

def box23817_0_gram17 : Tree 12 := .close 24 0xa390a370736076a963a990a797a6a396a096a076a693a372a671976076a9a396a29697537532a6719231762173217120
private theorem box23817_0_gram17_checked : box23817_0_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram17_run (by decide +kernel)

private def box23817_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram16_right.bind (run row23817Orientation.signs 29 0x74a994a797a4746164b0946074a994a797a4b083b38282717461406194b064b09760716094a7b083b9639753b382803282717451762173207120))).map Grid.toRows)
private def box23817_0_gram18_run0 : Option (Grid 12) := box23817_0_gram18_run0Rows.map Grid.ofRows
private theorem box23817_0_gram18_run0_eq : (box23817_0_gram16_right.bind (run row23817Orientation.signs 29 0x74a994a797a4746164b0946074a994a797a4b083b38282717461406194b064b09760716094a7b083b9639753b382803282717451762173207120)) = box23817_0_gram18_run0 := by decide +kernel

private theorem box23817_0_gram18_run : box23817_0_gram16_right.bind (run row23817Orientation.signs 29 0x74a994a797a4746164b0946074a994a797a4b083b38282717461406194b064b09760716094a7b083b9639753b382803282717451762173207120) = box23817_0_gram18_run0 :=
  box23817_0_gram18_run0_eq

def box23817_0_gram18 : Tree 12 := .close 29 0x74a994a797a4746164b0946074a994a797a4b083b38282717461406194b064b09760716094a7b083b9639753b382803282717451762173207120
private theorem box23817_0_gram18_checked : box23817_0_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box23817_0_gram18_run (by decide +kernel)

def box23817_0_gram16 : Tree 12 := .split 19 0x916292319162923191629231546191609153b362635261526052753273215321502171203210 0 7 (156549293355288) box23817_0_gram17 box23817_0_gram18
private theorem box23817_0_gram16_checked : box23817_0_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram16_run box23817_0_gram16_left_eq box23817_0_gram16_right_eq box23817_0_gram17_checked box23817_0_gram18_checked

def box23817_0_gram14 : Tree 12 := .split 3 0x976076217120 1 2 (63260141484909) box23817_0_gram15 box23817_0_gram16
private theorem box23817_0_gram14_checked : box23817_0_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram14_run box23817_0_gram14_left_eq box23817_0_gram14_right_eq box23817_0_gram15_checked box23817_0_gram16_checked

def box23817_0_gram8 : Tree 12 := .split 4 0x2160615260525021 0 7 (147027688217257) box23817_0_gram9 box23817_0_gram14
private theorem box23817_0_gram8_checked : box23817_0_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box23817_0_gram8_run box23817_0_gram8_left_eq box23817_0_gram8_right_eq box23817_0_gram9_checked box23817_0_gram14_checked

private def box23817_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram7_right.bind (run row23817Orientation.signs 32 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210b06121303210b182615260525432813271328271426142518231532143215021213071203210549042602130321043b2b3626352615260524251502121303210))).map Grid.toRows)
private def box23817_0_gram19_run0 : Option (Grid 12) := box23817_0_gram19_run0Rows.map Grid.ofRows
private theorem box23817_0_gram19_run0_eq : (box23817_0_gram7_right.bind (run row23817Orientation.signs 32 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210b06121303210b182615260525432813271328271426142518231532143215021213071203210549042602130321043b2b3626352615260524251502121303210)) = box23817_0_gram19_run0 := by decide +kernel

private def box23817_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram19_run0.bind (run row23817Orientation.signs 32 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210))).map Grid.toRows)
private def box23817_0_gram19_run32 : Option (Grid 12) := box23817_0_gram19_run32Rows.map Grid.ofRows
private theorem box23817_0_gram19_run32_eq : (box23817_0_gram19_run0.bind (run row23817Orientation.signs 32 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210)) = box23817_0_gram19_run32 := by decide +kernel

private def box23817_0_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram19_run32.bind (run row23817Orientation.signs 5 0xb098b960b09898638132))).map Grid.toRows)
private def box23817_0_gram19_run64 : Option (Grid 12) := box23817_0_gram19_run64Rows.map Grid.ofRows
private theorem box23817_0_gram19_run64_eq : (box23817_0_gram19_run32.bind (run row23817Orientation.signs 5 0xb098b960b09898638132)) = box23817_0_gram19_run64 := by decide +kernel

private theorem box23817_0_gram19_run : box23817_0_gram7_right.bind (run row23817Orientation.signs 69 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210b06121303210b182615260525432813271328271426142518231532143215021213071203210549042602130321043b2b3626352615260524251502121303210) = box23817_0_gram19_run64 :=
  run_from_eq row23817Orientation.signs 32 37 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210b06121303210b182615260525432813271328271426142518231532143215021213071203210549042602130321043b2b3626352615260524251502121303210 box23817_0_gram19_run0_eq (run_from_eq row23817Orientation.signs 32 5 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210 box23817_0_gram19_run32_eq (box23817_0_gram19_run64_eq))

private def box23817_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram19_run64 0 0 0 7 (147027688217257) false).map Grid.toRows)
private def box23817_0_gram19_left : Option (Grid 12) := box23817_0_gram19_leftRows.map Grid.ofRows
private theorem box23817_0_gram19_left_eq : splitChild? row23817Orientation.signs box23817_0_gram19_run64 0 0 0 7 (147027688217257) false = box23817_0_gram19_left := by decide +kernel

private def box23817_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram19_run64 0 0 0 7 (147027688217257) true).map Grid.toRows)
private def box23817_0_gram19_right : Option (Grid 12) := box23817_0_gram19_rightRows.map Grid.ofRows
private theorem box23817_0_gram19_right_eq : splitChild? row23817Orientation.signs box23817_0_gram19_run64 0 0 0 7 (147027688217257) true = box23817_0_gram19_right := by decide +kernel

private def box23817_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram19_left.bind (run row23817Orientation.signs 25 0x743243704270734074a994a797a4745194b0b960b09894a798639753635275328032867153718271745176217321b9607120))).map Grid.toRows)
private def box23817_0_gram20_run0 : Option (Grid 12) := box23817_0_gram20_run0Rows.map Grid.ofRows
private theorem box23817_0_gram20_run0_eq : (box23817_0_gram19_left.bind (run row23817Orientation.signs 25 0x743243704270734074a994a797a4745194b0b960b09894a798639753635275328032867153718271745176217321b9607120)) = box23817_0_gram20_run0 := by decide +kernel

private theorem box23817_0_gram20_run : box23817_0_gram19_left.bind (run row23817Orientation.signs 25 0x743243704270734074a994a797a4745194b0b960b09894a798639753635275328032867153718271745176217321b9607120) = box23817_0_gram20_run0 :=
  box23817_0_gram20_run0_eq

def box23817_0_gram20 : Tree 12 := .close 25 0x743243704270734074a994a797a4745194b0b960b09894a798639753635275328032867153718271745176217321b9607120
private theorem box23817_0_gram20_checked : box23817_0_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram20_run (by decide +kernel)

private def box23817_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram19_right.bind (run row23817Orientation.signs 32 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863867164b0b9609460b09894a764b0b960b09897a4b9609460b09894a79863813286718271745164b0b960b09898639753753281328671827176217321b9607120))).map Grid.toRows)
private def box23817_0_gram21_run0 : Option (Grid 12) := box23817_0_gram21_run0Rows.map Grid.ofRows
private theorem box23817_0_gram21_run0_eq : (box23817_0_gram19_right.bind (run row23817Orientation.signs 32 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863867164b0b9609460b09894a764b0b960b09897a4b9609460b09894a79863813286718271745164b0b960b09898639753753281328671827176217321b9607120)) = box23817_0_gram21_run0 := by decide +kernel

private def box23817_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram21_run0.bind (run row23817Orientation.signs 32 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863))).map Grid.toRows)
private def box23817_0_gram21_run32 : Option (Grid 12) := box23817_0_gram21_run32Rows.map Grid.ofRows
private theorem box23817_0_gram21_run32_eq : (box23817_0_gram21_run0.bind (run row23817Orientation.signs 32 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863)) = box23817_0_gram21_run32 := by decide +kernel

private def box23817_0_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram21_run32.bind (run row23817Orientation.signs 4 0x94a797a464b0b098))).map Grid.toRows)
private def box23817_0_gram21_run64 : Option (Grid 12) := box23817_0_gram21_run64Rows.map Grid.ofRows
private theorem box23817_0_gram21_run64_eq : (box23817_0_gram21_run32.bind (run row23817Orientation.signs 4 0x94a797a464b0b098)) = box23817_0_gram21_run64 := by decide +kernel

private theorem box23817_0_gram21_run : box23817_0_gram19_right.bind (run row23817Orientation.signs 68 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863867164b0b9609460b09894a764b0b960b09897a4b9609460b09894a79863813286718271745164b0b960b09898639753753281328671827176217321b9607120) = box23817_0_gram21_run64 :=
  run_from_eq row23817Orientation.signs 32 36 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863867164b0b9609460b09894a764b0b960b09897a4b9609460b09894a79863813286718271745164b0b960b09898639753753281328671827176217321b9607120 box23817_0_gram21_run0_eq (run_from_eq row23817Orientation.signs 32 4 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863 box23817_0_gram21_run32_eq (box23817_0_gram21_run64_eq))

private def box23817_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram21_run64 0 0 1 2 (87275944484301) false).map Grid.toRows)
private def box23817_0_gram21_left : Option (Grid 12) := box23817_0_gram21_leftRows.map Grid.ofRows
private theorem box23817_0_gram21_left_eq : splitChild? row23817Orientation.signs box23817_0_gram21_run64 0 0 1 2 (87275944484301) false = box23817_0_gram21_left := by decide +kernel

private def box23817_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram21_run64 0 0 1 2 (87275944484301) true).map Grid.toRows)
private def box23817_0_gram21_right : Option (Grid 12) := box23817_0_gram21_rightRows.map Grid.ofRows
private theorem box23817_0_gram21_right_eq : splitChild? row23817Orientation.signs box23817_0_gram21_run64 0 0 1 2 (87275944484301) true = box23817_0_gram21_right := by decide +kernel

private def box23817_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram21_left.bind (run row23817Orientation.signs 29 0x704242714261406164b0649074a994a797a4b0839753b382b362635261526052753282717451405182315421b321732153215021946071203210))).map Grid.toRows)
private def box23817_0_gram22_run0 : Option (Grid 12) := box23817_0_gram22_run0Rows.map Grid.ofRows
private theorem box23817_0_gram22_run0_eq : (box23817_0_gram21_left.bind (run row23817Orientation.signs 29 0x704242714261406164b0649074a994a797a4b0839753b382b362635261526052753282717451405182315421b321732153215021946071203210)) = box23817_0_gram22_run0 := by decide +kernel

private theorem box23817_0_gram22_run : box23817_0_gram21_left.bind (run row23817Orientation.signs 29 0x704242714261406164b0649074a994a797a4b0839753b382b362635261526052753282717451405182315421b321732153215021946071203210) = box23817_0_gram22_run0 :=
  box23817_0_gram22_run0_eq

def box23817_0_gram22 : Tree 12 := .close 29 0x704242714261406164b0649074a994a797a4b0839753b382b362635261526052753282717451405182315421b321732153215021946071203210
private theorem box23817_0_gram22_checked : box23817_0_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram22_run (by decide +kernel)

private def box23817_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram21_right.bind (run row23817Orientation.signs 14 0x74a994a797a49753945343b2b3824261745182317321532171203210))).map Grid.toRows)
private def box23817_0_gram23_run0 : Option (Grid 12) := box23817_0_gram23_run0Rows.map Grid.ofRows
private theorem box23817_0_gram23_run0_eq : (box23817_0_gram21_right.bind (run row23817Orientation.signs 14 0x74a994a797a49753945343b2b3824261745182317321532171203210)) = box23817_0_gram23_run0 := by decide +kernel

private theorem box23817_0_gram23_run : box23817_0_gram21_right.bind (run row23817Orientation.signs 14 0x74a994a797a49753945343b2b3824261745182317321532171203210) = box23817_0_gram23_run0 :=
  box23817_0_gram23_run0_eq

def box23817_0_gram23 : Tree 12 := .close 14 0x74a994a797a49753945343b2b3824261745182317321532171203210
private theorem box23817_0_gram23_checked : box23817_0_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box23817_0_gram23_run (by decide +kernel)

def box23817_0_gram21 : Tree 12 := .split 68 0x94a797a464b0b09894a797a4b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a464b0b9609460b09894a797a49863867164b0b9609460b09894a764b0b960b09897a4b9609460b09894a79863813286718271745164b0b960b09898639753753281328671827176217321b9607120 1 2 (87275944484301) box23817_0_gram22 box23817_0_gram23
private theorem box23817_0_gram21_checked : box23817_0_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram21_run box23817_0_gram21_left_eq box23817_0_gram21_right_eq box23817_0_gram22_checked box23817_0_gram23_checked

def box23817_0_gram19 : Tree 12 := .split 69 0xb098b960b0989863813286718271b960b0984321b9607120b0989863b062635261526052753281327132803286718271426142514051823186217621732153215021b960213071203210b06121303210b182615260525432813271328271426142518231532143215021213071203210549042602130321043b2b3626352615260524251502121303210 0 7 (147027688217257) box23817_0_gram20 box23817_0_gram21
private theorem box23817_0_gram19_checked : box23817_0_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram19_run box23817_0_gram19_left_eq box23817_0_gram19_right_eq box23817_0_gram20_checked box23817_0_gram21_checked

def box23817_0_gram7 : Tree 12 := .split 0 0x0 1 2 (77416948806765) box23817_0_gram8 box23817_0_gram19
private theorem box23817_0_gram7_checked : box23817_0_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box23817_0_gram7_run box23817_0_gram7_left_eq box23817_0_gram7_right_eq box23817_0_gram8_checked box23817_0_gram19_checked

private theorem box23817_0_gram24_run : box23817_0_gram6_right.bind (run row23817Orientation.signs 0 0x0) = box23817_0_gram6_right :=
  run_from_zero row23817Orientation.signs 0 box23817_0_gram6_right

private def box23817_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram6_right 0 0 1 2 (77416948806765) false).map Grid.toRows)
private def box23817_0_gram24_left : Option (Grid 12) := box23817_0_gram24_leftRows.map Grid.ofRows
private theorem box23817_0_gram24_left_eq : splitChild? row23817Orientation.signs box23817_0_gram6_right 0 0 1 2 (77416948806765) false = box23817_0_gram24_left := by decide +kernel

private def box23817_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_0_gram6_right 0 0 1 2 (77416948806765) true).map Grid.toRows)
private def box23817_0_gram24_right : Option (Grid 12) := box23817_0_gram24_rightRows.map Grid.ofRows
private theorem box23817_0_gram24_right_eq : splitChild? row23817Orientation.signs box23817_0_gram6_right 0 0 1 2 (77416948806765) true = box23817_0_gram24_right := by decide +kernel

private def box23817_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram24_left.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160321085b6b265b963b382b36263526152b532b1328132867182717621716021603210b38261526052827176215321502171602160321060527621502171206120))).map Grid.toRows)
private def box23817_0_gram25_run0 : Option (Grid 12) := box23817_0_gram25_run0Rows.map Grid.ofRows
private theorem box23817_0_gram25_run0_eq : (box23817_0_gram24_left.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160321085b6b265b963b382b36263526152b532b1328132867182717621716021603210b38261526052827176215321502171602160321060527621502171206120)) = box23817_0_gram25_run0 := by decide +kernel

private def box23817_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram25_run0.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160))).map Grid.toRows)
private def box23817_0_gram25_run32 : Option (Grid 12) := box23817_0_gram25_run32Rows.map Grid.ofRows
private theorem box23817_0_gram25_run32_eq : (box23817_0_gram25_run0.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160)) = box23817_0_gram25_run32 := by decide +kernel

private def box23817_0_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram25_run32.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b0614061))).map Grid.toRows)
private def box23817_0_gram25_run64 : Option (Grid 12) := box23817_0_gram25_run64Rows.map Grid.ofRows
private theorem box23817_0_gram25_run64_eq : (box23817_0_gram25_run32.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b0614061)) = box23817_0_gram25_run64 := by decide +kernel

private def box23817_0_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram25_run64.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3))).map Grid.toRows)
private def box23817_0_gram25_run96 : Option (Grid 12) := box23817_0_gram25_run96Rows.map Grid.ofRows
private theorem box23817_0_gram25_run96_eq : (box23817_0_gram25_run64.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3)) = box23817_0_gram25_run96 := by decide +kernel

private def box23817_0_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram25_run96.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061))).map Grid.toRows)
private def box23817_0_gram25_run128 : Option (Grid 12) := box23817_0_gram25_run128Rows.map Grid.ofRows
private theorem box23817_0_gram25_run128_eq : (box23817_0_gram25_run96.bind (run row23817Orientation.signs 32 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061)) = box23817_0_gram25_run128 := by decide +kernel

private def box23817_0_gram25_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram25_run128.bind (run row23817Orientation.signs 4 0x74a997b894a79875))).map Grid.toRows)
private def box23817_0_gram25_run160 : Option (Grid 12) := box23817_0_gram25_run160Rows.map Grid.ofRows
private theorem box23817_0_gram25_run160_eq : (box23817_0_gram25_run128.bind (run row23817Orientation.signs 4 0x74a997b894a79875)) = box23817_0_gram25_run160 := by decide +kernel

private theorem box23817_0_gram25_run : box23817_0_gram24_left.bind (run row23817Orientation.signs 164 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160321085b6b265b963b382b36263526152b532b1328132867182717621716021603210b38261526052827176215321502171602160321060527621502171206120) = box23817_0_gram25_run160 :=
  run_from_eq row23817Orientation.signs 32 132 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160321085b6b265b963b382b36263526152b532b1328132867182717621716021603210b38261526052827176215321502171602160321060527621502171206120 box23817_0_gram25_run0_eq (run_from_eq row23817Orientation.signs 32 100 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160 box23817_0_gram25_run32_eq (run_from_eq row23817Orientation.signs 32 68 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b0614061 box23817_0_gram25_run64_eq (run_from_eq row23817Orientation.signs 32 36 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3 box23817_0_gram25_run96_eq (run_from_eq row23817Orientation.signs 32 4 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061 box23817_0_gram25_run128_eq (box23817_0_gram25_run160_eq)))))

def box23817_0_gram25 : Tree 12 := .close 164 0x74a997b894a79875b76597a49853b732b53285b974a997b894a7739573859875b765b26597a4746194b064b085b974a994a797a490b3b95398539753b382b732b53282717461b061406194b064b0716085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b061406194b064b085b994a7b3957385b26597a490b3b953985397538253b382b532b132813282717461b06140617621732194b064b0716085b9b3957385b265b95398538253b382b5328532b13281328271b061406164b085b9b26590b3b9539853b3826052b532b13281328271b061406176215321502164b0b160716085b9b265b9539853b382b532b13281328271b06176217160321085b6b265b963b382b36263526152b532b1328132867182717621716021603210b38261526052827176215321502171602160321060527621502171206120
private theorem box23817_0_gram25_checked : box23817_0_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box23817_0_gram25_run (by decide +kernel)

private def box23817_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram24_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120321073b882b3b382b362b162635261526052b732b13282715461762173215021213071203210b38261528271b321213071203210b18282712130732071203210))).map Grid.toRows)
private def box23817_0_gram26_run0 : Option (Grid 12) := box23817_0_gram26_run0Rows.map Grid.ofRows
private theorem box23817_0_gram26_run0_eq : (box23817_0_gram24_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120321073b882b3b382b362b162635261526052b732b13282715461762173215021213071203210b38261528271b321213071203210b18282712130732071203210)) = box23817_0_gram26_run0 := by decide +kernel

private def box23817_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram26_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120))).map Grid.toRows)
private def box23817_0_gram26_run32 : Option (Grid 12) := box23817_0_gram26_run32Rows.map Grid.ofRows
private theorem box23817_0_gram26_run32_eq : (box23817_0_gram26_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120)) = box23817_0_gram26_run32 := by decide +kernel

private def box23817_0_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_0_gram26_run32.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362))).map Grid.toRows)
private def box23817_0_gram26_run64 : Option (Grid 12) := box23817_0_gram26_run64Rows.map Grid.ofRows
private theorem box23817_0_gram26_run64_eq : (box23817_0_gram26_run32.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362)) = box23817_0_gram26_run64 := by decide +kernel

private theorem box23817_0_gram26_run : box23817_0_gram24_right.bind (run row23817Orientation.signs 96 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120321073b882b3b382b362b162635261526052b732b13282715461762173215021213071203210b38261528271b321213071203210b18282712130732071203210) = box23817_0_gram26_run64 :=
  run_from_eq row23817Orientation.signs 32 64 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120321073b882b3b382b362b162635261526052b732b13282715461762173215021213071203210b38261528271b321213071203210b18282712130732071203210 box23817_0_gram26_run0_eq (run_from_eq row23817Orientation.signs 32 32 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120 box23817_0_gram26_run32_eq (box23817_0_gram26_run64_eq))

def box23817_0_gram26 : Tree 12 := .close 96 0x74a994a797a4975375327461762164b094607160213074a973b894a7b76597a49753b732b532753271327461406164b0946073b894a7b765b0839753b382b362635261526052b732b53275327461b261406176215321502164b0321073b8b76582b3b083b382b3626352b732b5327532b1328271b26180614051716021307120321073b882b3b382b362b162635261526052b732b13282715461762173215021213071203210b38261528271b321213071203210b18282712130732071203210
private theorem box23817_0_gram26_checked : box23817_0_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box23817_0_gram26_run (by decide +kernel)

def box23817_0_gram24 : Tree 12 := .split 0 0x0 1 2 (77416948806765) box23817_0_gram25 box23817_0_gram26
private theorem box23817_0_gram24_checked : box23817_0_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram24_run box23817_0_gram24_left_eq box23817_0_gram24_right_eq box23817_0_gram25_checked box23817_0_gram26_checked

def box23817_0_gram6 : Tree 12 := .split 4 0x2130321021303210 0 7 (166070898493320) box23817_0_gram7 box23817_0_gram24
private theorem box23817_0_gram6_checked : box23817_0_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_0_gram6_run box23817_0_gram6_left_eq box23817_0_gram6_right_eq box23817_0_gram7_checked box23817_0_gram24_checked

def box23817_0_gram0 : Tree 12 := .split 2 0xb0622160 0 7 (127984477941195) box23817_0_gram1 box23817_0_gram6
private theorem box23817_0_gram0_checked : box23817_0_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_0_start = true :=
  Tree.checkToFrom_split_eq box23817_0_gram0_run box23817_0_gram0_left_eq box23817_0_gram0_right_eq box23817_0_gram1_checked box23817_0_gram6_checked

def box23817_0 : CoherenceTree 12 := .box box23817_0_gram0

theorem box23817_0_checked : box23817_0.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box23817_0_gram0)
    box23817_0_start_eq box23817_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

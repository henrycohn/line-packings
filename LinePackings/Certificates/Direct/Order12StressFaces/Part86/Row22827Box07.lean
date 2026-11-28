module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box22827_7_start : Option (Grid 12) := box22827_7_startRows.map Grid.ofRows
private theorem box22827_7_start_eq : (some (angleStart row22827Pattern row22827Cuts (207112806300908, 207482242207841))) = box22827_7_start := by decide +kernel

private def box22827_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_start.bind (run row22827Orientation.signs 12 0x21303210b37521533210b3a9b175a674a382738273516490))).map Grid.toRows)
private def box22827_7_gram0_run0 : Option (Grid 12) := box22827_7_gram0_run0Rows.map Grid.ofRows
private theorem box22827_7_gram0_run0_eq : (box22827_7_start.bind (run row22827Orientation.signs 12 0x21303210b37521533210b3a9b175a674a382738273516490)) = box22827_7_gram0_run0 := by decide +kernel

private theorem box22827_7_gram0_run : box22827_7_start.bind (run row22827Orientation.signs 12 0x21303210b37521533210b3a9b175a674a382738273516490) = box22827_7_gram0_run0 :=
  box22827_7_gram0_run0_eq

private def box22827_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram0_run0 0 0 6 10 (96577337866200) false).map Grid.toRows)
private def box22827_7_gram0_left : Option (Grid 12) := box22827_7_gram0_leftRows.map Grid.ofRows
private theorem box22827_7_gram0_left_eq : splitChild? row22827Orientation.signs box22827_7_gram0_run0 0 0 6 10 (96577337866200) false = box22827_7_gram0_left := by decide +kernel

private def box22827_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram0_run0 0 0 6 10 (96577337866200) true).map Grid.toRows)
private def box22827_7_gram0_right : Option (Grid 12) := box22827_7_gram0_rightRows.map Grid.ofRows
private theorem box22827_7_gram0_right_eq : splitChild? row22827Orientation.signs box22827_7_gram0_run0 0 0 6 10 (96577337866200) true = box22827_7_gram0_right := by decide +kernel

private def box22827_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram0_left.bind (run row22827Orientation.signs 14 0x32102153321080325021213032102153213032102153213032102153))).map Grid.toRows)
private def box22827_7_gram1_run0 : Option (Grid 12) := box22827_7_gram1_run0Rows.map Grid.ofRows
private theorem box22827_7_gram1_run0_eq : (box22827_7_gram0_left.bind (run row22827Orientation.signs 14 0x32102153321080325021213032102153213032102153213032102153)) = box22827_7_gram1_run0 := by decide +kernel

private theorem box22827_7_gram1_run : box22827_7_gram0_left.bind (run row22827Orientation.signs 14 0x32102153321080325021213032102153213032102153213032102153) = box22827_7_gram1_run0 :=
  box22827_7_gram1_run0_eq

private def box22827_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram1_run0 0 0 6 10 (59947372364057) false).map Grid.toRows)
private def box22827_7_gram1_left : Option (Grid 12) := box22827_7_gram1_leftRows.map Grid.ofRows
private theorem box22827_7_gram1_left_eq : splitChild? row22827Orientation.signs box22827_7_gram1_run0 0 0 6 10 (59947372364057) false = box22827_7_gram1_left := by decide +kernel

private def box22827_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram1_run0 0 0 6 10 (59947372364057) true).map Grid.toRows)
private def box22827_7_gram1_right : Option (Grid 12) := box22827_7_gram1_rightRows.map Grid.ofRows
private theorem box22827_7_gram1_right_eq : splitChild? row22827Orientation.signs box22827_7_gram1_run0 0 0 6 10 (59947372364057) true = box22827_7_gram1_right := by decide +kernel

private def box22827_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_7_gram2_run0 : Option (Grid 12) := box22827_7_gram2_run0Rows.map Grid.ofRows
private theorem box22827_7_gram2_run0_eq : (box22827_7_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_7_gram2_run0 := by decide +kernel

private theorem box22827_7_gram2_run : box22827_7_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_7_gram2_run0 :=
  box22827_7_gram2_run0_eq

def box22827_7_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_7_gram2_checked : box22827_7_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_7_gram2_run (by decide +kernel)

private def box22827_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6))).map Grid.toRows)
private def box22827_7_gram3_run0 : Option (Grid 12) := box22827_7_gram3_run0Rows.map Grid.ofRows
private theorem box22827_7_gram3_run0_eq : (box22827_7_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6)) = box22827_7_gram3_run0 := by decide +kernel

private theorem box22827_7_gram3_run : box22827_7_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6) = box22827_7_gram3_run0 :=
  box22827_7_gram3_run0_eq

private def box22827_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram3_run0 0 0 4 6 (-52657771428021) false).map Grid.toRows)
private def box22827_7_gram3_left : Option (Grid 12) := box22827_7_gram3_leftRows.map Grid.ofRows
private theorem box22827_7_gram3_left_eq : splitChild? row22827Orientation.signs box22827_7_gram3_run0 0 0 4 6 (-52657771428021) false = box22827_7_gram3_left := by decide +kernel

private def box22827_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram3_run0 0 0 4 6 (-52657771428021) true).map Grid.toRows)
private def box22827_7_gram3_right : Option (Grid 12) := box22827_7_gram3_rightRows.map Grid.ofRows
private theorem box22827_7_gram3_right_eq : splitChild? row22827Orientation.signs box22827_7_gram3_run0 0 0 4 6 (-52657771428021) true = box22827_7_gram3_right := by decide +kernel

private theorem box22827_7_gram4_run : box22827_7_gram3_left.bind (run row22827Orientation.signs 0 0x0) = box22827_7_gram3_left :=
  run_from_zero row22827Orientation.signs 0 box22827_7_gram3_left

private def box22827_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram3_left 0 0 6 10 (78262355115128) false).map Grid.toRows)
private def box22827_7_gram4_left : Option (Grid 12) := box22827_7_gram4_leftRows.map Grid.ofRows
private theorem box22827_7_gram4_left_eq : splitChild? row22827Orientation.signs box22827_7_gram3_left 0 0 6 10 (78262355115128) false = box22827_7_gram4_left := by decide +kernel

private def box22827_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram3_left 0 0 6 10 (78262355115128) true).map Grid.toRows)
private def box22827_7_gram4_right : Option (Grid 12) := box22827_7_gram4_rightRows.map Grid.ofRows
private theorem box22827_7_gram4_right_eq : splitChild? row22827Orientation.signs box22827_7_gram3_left 0 0 6 10 (78262355115128) true = box22827_7_gram4_right := by decide +kernel

private def box22827_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram4_left.bind (run row22827Orientation.signs 3 0x85b665b776a4))).map Grid.toRows)
private def box22827_7_gram5_run0 : Option (Grid 12) := box22827_7_gram5_run0Rows.map Grid.ofRows
private theorem box22827_7_gram5_run0_eq : (box22827_7_gram4_left.bind (run row22827Orientation.signs 3 0x85b665b776a4)) = box22827_7_gram5_run0 := by decide +kernel

private theorem box22827_7_gram5_run : box22827_7_gram4_left.bind (run row22827Orientation.signs 3 0x85b665b776a4) = box22827_7_gram5_run0 :=
  box22827_7_gram5_run0_eq

private def box22827_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram5_run0 0 0 4 6 (-67327953711075) false).map Grid.toRows)
private def box22827_7_gram5_left : Option (Grid 12) := box22827_7_gram5_leftRows.map Grid.ofRows
private theorem box22827_7_gram5_left_eq : splitChild? row22827Orientation.signs box22827_7_gram5_run0 0 0 4 6 (-67327953711075) false = box22827_7_gram5_left := by decide +kernel

private def box22827_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram5_run0 0 0 4 6 (-67327953711075) true).map Grid.toRows)
private def box22827_7_gram5_right : Option (Grid 12) := box22827_7_gram5_rightRows.map Grid.ofRows
private theorem box22827_7_gram5_right_eq : splitChild? row22827Orientation.signs box22827_7_gram5_run0 0 0 4 6 (-67327953711075) true = box22827_7_gram5_right := by decide +kernel

private def box22827_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram5_left.bind (run row22827Orientation.signs 7 0x647264904260409676a460949064))).map Grid.toRows)
private def box22827_7_gram6_run0 : Option (Grid 12) := box22827_7_gram6_run0Rows.map Grid.ofRows
private theorem box22827_7_gram6_run0_eq : (box22827_7_gram5_left.bind (run row22827Orientation.signs 7 0x647264904260409676a460949064)) = box22827_7_gram6_run0 := by decide +kernel

private theorem box22827_7_gram6_run : box22827_7_gram5_left.bind (run row22827Orientation.signs 7 0x647264904260409676a460949064) = box22827_7_gram6_run0 :=
  box22827_7_gram6_run0_eq

def box22827_7_gram6 : Tree 12 := .close 7 0x647264904260409676a460949064
private theorem box22827_7_gram6_checked : box22827_7_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box22827_7_gram6_run (by decide +kernel)

private def box22827_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram5_right.bind (run row22827Orientation.signs 12 0x8253853285b787648264857184ba87a6b4a6b486427676a4))).map Grid.toRows)
private def box22827_7_gram7_run0 : Option (Grid 12) := box22827_7_gram7_run0Rows.map Grid.ofRows
private theorem box22827_7_gram7_run0_eq : (box22827_7_gram5_right.bind (run row22827Orientation.signs 12 0x8253853285b787648264857184ba87a6b4a6b486427676a4)) = box22827_7_gram7_run0 := by decide +kernel

private theorem box22827_7_gram7_run : box22827_7_gram5_right.bind (run row22827Orientation.signs 12 0x8253853285b787648264857184ba87a6b4a6b486427676a4) = box22827_7_gram7_run0 :=
  box22827_7_gram7_run0_eq

def box22827_7_gram7 : Tree 12 := .close 12 0x8253853285b787648264857184ba87a6b4a6b486427676a4
private theorem box22827_7_gram7_checked : box22827_7_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box22827_7_gram7_run (by decide +kernel)

def box22827_7_gram5 : Tree 12 := .split 3 0x85b665b776a4 4 6 (-67327953711075) box22827_7_gram6 box22827_7_gram7
private theorem box22827_7_gram5_checked : box22827_7_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box22827_7_gram5_run box22827_7_gram5_left_eq box22827_7_gram5_right_eq box22827_7_gram6_checked box22827_7_gram7_checked

private def box22827_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram4_right.bind (run row22827Orientation.signs 24 0xb983986363bab3a9a3b8b375b8937532a3b973b9b386a386b37573b963b9b986b386976463a963a8b8a698a676a4a964))).map Grid.toRows)
private def box22827_7_gram8_run0 : Option (Grid 12) := box22827_7_gram8_run0Rows.map Grid.ofRows
private theorem box22827_7_gram8_run0_eq : (box22827_7_gram4_right.bind (run row22827Orientation.signs 24 0xb983986363bab3a9a3b8b375b8937532a3b973b9b386a386b37573b963b9b986b386976463a963a8b8a698a676a4a964)) = box22827_7_gram8_run0 := by decide +kernel

private theorem box22827_7_gram8_run : box22827_7_gram4_right.bind (run row22827Orientation.signs 24 0xb983986363bab3a9a3b8b375b8937532a3b973b9b386a386b37573b963b9b986b386976463a963a8b8a698a676a4a964) = box22827_7_gram8_run0 :=
  box22827_7_gram8_run0_eq

def box22827_7_gram8 : Tree 12 := .close 24 0xb983986363bab3a9a3b8b375b8937532a3b973b9b386a386b37573b963b9b986b386976463a963a8b8a698a676a4a964
private theorem box22827_7_gram8_checked : box22827_7_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box22827_7_gram8_run (by decide +kernel)

def box22827_7_gram4 : Tree 12 := .split 0 0x0 6 10 (78262355115128) box22827_7_gram5 box22827_7_gram8
private theorem box22827_7_gram4_checked : box22827_7_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_7_gram4_run box22827_7_gram4_left_eq box22827_7_gram4_right_eq box22827_7_gram5_checked box22827_7_gram8_checked

private def box22827_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram3_right.bind (run row22827Orientation.signs 3 0x65b7b4866194))).map Grid.toRows)
private def box22827_7_gram9_run0 : Option (Grid 12) := box22827_7_gram9_run0Rows.map Grid.ofRows
private theorem box22827_7_gram9_run0_eq : (box22827_7_gram3_right.bind (run row22827Orientation.signs 3 0x65b7b4866194)) = box22827_7_gram9_run0 := by decide +kernel

private theorem box22827_7_gram9_run : box22827_7_gram3_right.bind (run row22827Orientation.signs 3 0x65b7b4866194) = box22827_7_gram9_run0 :=
  box22827_7_gram9_run0_eq

private def box22827_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram9_run0 0 0 6 10 (78262355115128) false).map Grid.toRows)
private def box22827_7_gram9_left : Option (Grid 12) := box22827_7_gram9_leftRows.map Grid.ofRows
private theorem box22827_7_gram9_left_eq : splitChild? row22827Orientation.signs box22827_7_gram9_run0 0 0 6 10 (78262355115128) false = box22827_7_gram9_left := by decide +kernel

private def box22827_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram9_run0 0 0 6 10 (78262355115128) true).map Grid.toRows)
private def box22827_7_gram9_right : Option (Grid 12) := box22827_7_gram9_rightRows.map Grid.ofRows
private theorem box22827_7_gram9_right_eq : splitChild? row22827Orientation.signs box22827_7_gram9_run0 0 0 6 10 (78262355115128) true = box22827_7_gram9_right := by decide +kernel

private def box22827_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram9_left.bind (run row22827Orientation.signs 13 0x3285825353828532857185b785b6876484ba65b7b8a6b4a676a4))).map Grid.toRows)
private def box22827_7_gram10_run0 : Option (Grid 12) := box22827_7_gram10_run0Rows.map Grid.ofRows
private theorem box22827_7_gram10_run0_eq : (box22827_7_gram9_left.bind (run row22827Orientation.signs 13 0x3285825353828532857185b785b6876484ba65b7b8a6b4a676a4)) = box22827_7_gram10_run0 := by decide +kernel

private theorem box22827_7_gram10_run : box22827_7_gram9_left.bind (run row22827Orientation.signs 13 0x3285825353828532857185b785b6876484ba65b7b8a6b4a676a4) = box22827_7_gram10_run0 :=
  box22827_7_gram10_run0_eq

def box22827_7_gram10 : Tree 12 := .close 13 0x3285825353828532857185b785b6876484ba65b7b8a6b4a676a4
private theorem box22827_7_gram10_checked : box22827_7_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box22827_7_gram10_run (by decide +kernel)

private def box22827_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram9_right.bind (run row22827Orientation.signs 8 0x85b66571618484bab8a698a6b4a676a4))).map Grid.toRows)
private def box22827_7_gram11_run0 : Option (Grid 12) := box22827_7_gram11_run0Rows.map Grid.ofRows
private theorem box22827_7_gram11_run0_eq : (box22827_7_gram9_right.bind (run row22827Orientation.signs 8 0x85b66571618484bab8a698a6b4a676a4)) = box22827_7_gram11_run0 := by decide +kernel

private theorem box22827_7_gram11_run : box22827_7_gram9_right.bind (run row22827Orientation.signs 8 0x85b66571618484bab8a698a6b4a676a4) = box22827_7_gram11_run0 :=
  box22827_7_gram11_run0_eq

private def box22827_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram11_run0 0 0 4 6 (-37987589144968) false).map Grid.toRows)
private def box22827_7_gram11_left : Option (Grid 12) := box22827_7_gram11_leftRows.map Grid.ofRows
private theorem box22827_7_gram11_left_eq : splitChild? row22827Orientation.signs box22827_7_gram11_run0 0 0 4 6 (-37987589144968) false = box22827_7_gram11_left := by decide +kernel

private def box22827_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_7_gram11_run0 0 0 4 6 (-37987589144968) true).map Grid.toRows)
private def box22827_7_gram11_right : Option (Grid 12) := box22827_7_gram11_rightRows.map Grid.ofRows
private theorem box22827_7_gram11_right_eq : splitChild? row22827Orientation.signs box22827_7_gram11_run0 0 0 4 6 (-37987589144968) true = box22827_7_gram11_right := by decide +kernel

private def box22827_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram11_left.bind (run row22827Orientation.signs 12 0x825353828532851085b785b687648064657184bab4a676a4))).map Grid.toRows)
private def box22827_7_gram12_run0 : Option (Grid 12) := box22827_7_gram12_run0Rows.map Grid.ofRows
private theorem box22827_7_gram12_run0_eq : (box22827_7_gram11_left.bind (run row22827Orientation.signs 12 0x825353828532851085b785b687648064657184bab4a676a4)) = box22827_7_gram12_run0 := by decide +kernel

private theorem box22827_7_gram12_run : box22827_7_gram11_left.bind (run row22827Orientation.signs 12 0x825353828532851085b785b687648064657184bab4a676a4) = box22827_7_gram12_run0 :=
  box22827_7_gram12_run0_eq

def box22827_7_gram12 : Tree 12 := .close 12 0x825353828532851085b785b687648064657184bab4a676a4
private theorem box22827_7_gram12_checked : box22827_7_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box22827_7_gram12_run (by decide +kernel)

private def box22827_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram11_right.bind (run row22827Orientation.signs 16 0x853285b6328565848253538285325481851085b784a682968764926480644260))).map Grid.toRows)
private def box22827_7_gram13_run0 : Option (Grid 12) := box22827_7_gram13_run0Rows.map Grid.ofRows
private theorem box22827_7_gram13_run0_eq : (box22827_7_gram11_right.bind (run row22827Orientation.signs 16 0x853285b6328565848253538285325481851085b784a682968764926480644260)) = box22827_7_gram13_run0 := by decide +kernel

private theorem box22827_7_gram13_run : box22827_7_gram11_right.bind (run row22827Orientation.signs 16 0x853285b6328565848253538285325481851085b784a682968764926480644260) = box22827_7_gram13_run0 :=
  box22827_7_gram13_run0_eq

def box22827_7_gram13 : Tree 12 := .close 16 0x853285b6328565848253538285325481851085b784a682968764926480644260
private theorem box22827_7_gram13_checked : box22827_7_gram13.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box22827_7_gram13_run (by decide +kernel)

def box22827_7_gram11 : Tree 12 := .split 8 0x85b66571618484bab8a698a6b4a676a4 4 6 (-37987589144968) box22827_7_gram12 box22827_7_gram13
private theorem box22827_7_gram11_checked : box22827_7_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box22827_7_gram11_run box22827_7_gram11_left_eq box22827_7_gram11_right_eq box22827_7_gram12_checked box22827_7_gram13_checked

def box22827_7_gram9 : Tree 12 := .split 3 0x65b7b4866194 6 10 (78262355115128) box22827_7_gram10 box22827_7_gram11
private theorem box22827_7_gram9_checked : box22827_7_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box22827_7_gram9_run box22827_7_gram9_left_eq box22827_7_gram9_right_eq box22827_7_gram10_checked box22827_7_gram11_checked

def box22827_7_gram3 : Tree 12 := .split 2 0x98bab8a6 4 6 (-52657771428021) box22827_7_gram4 box22827_7_gram9
private theorem box22827_7_gram3_checked : box22827_7_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_7_gram3_run box22827_7_gram3_left_eq box22827_7_gram3_right_eq box22827_7_gram4_checked box22827_7_gram9_checked

def box22827_7_gram1 : Tree 12 := .split 14 0x32102153321080325021213032102153213032102153213032102153 6 10 (59947372364057) box22827_7_gram2 box22827_7_gram3
private theorem box22827_7_gram1_checked : box22827_7_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_7_gram1_run box22827_7_gram1_left_eq box22827_7_gram1_right_eq box22827_7_gram2_checked box22827_7_gram3_checked

private def box22827_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_7_gram0_right.bind (run row22827Orientation.signs 26 0x63b5b36565b3657363a9b3a863a8a3b6a386b89363a963a8a3b6b3869832b87187212130321063a963a892a676a4215321303210))).map Grid.toRows)
private def box22827_7_gram14_run0 : Option (Grid 12) := box22827_7_gram14_run0Rows.map Grid.ofRows
private theorem box22827_7_gram14_run0_eq : (box22827_7_gram0_right.bind (run row22827Orientation.signs 26 0x63b5b36565b3657363a9b3a863a8a3b6a386b89363a963a8a3b6b3869832b87187212130321063a963a892a676a4215321303210)) = box22827_7_gram14_run0 := by decide +kernel

private theorem box22827_7_gram14_run : box22827_7_gram0_right.bind (run row22827Orientation.signs 26 0x63b5b36565b3657363a9b3a863a8a3b6a386b89363a963a8a3b6b3869832b87187212130321063a963a892a676a4215321303210) = box22827_7_gram14_run0 :=
  box22827_7_gram14_run0_eq

def box22827_7_gram14 : Tree 12 := .close 26 0x63b5b36565b3657363a9b3a863a8a3b6a386b89363a963a8a3b6b3869832b87187212130321063a963a892a676a4215321303210
private theorem box22827_7_gram14_checked : box22827_7_gram14.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box22827_7_gram14_run (by decide +kernel)

def box22827_7_gram0 : Tree 12 := .split 12 0x21303210b37521533210b3a9b175a674a382738273516490 6 10 (96577337866200) box22827_7_gram1 box22827_7_gram14
private theorem box22827_7_gram0_checked : box22827_7_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_7_start = true :=
  Tree.checkToFrom_split_eq box22827_7_gram0_run box22827_7_gram0_left_eq box22827_7_gram0_right_eq box22827_7_gram1_checked box22827_7_gram14_checked

def box22827_7 : CoherenceTree 12 := .box box22827_7_gram0

theorem box22827_7_checked : box22827_7.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22827_7_gram0)
    box22827_7_start_eq box22827_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

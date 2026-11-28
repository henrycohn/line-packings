module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22827_6_start : Option (Grid 12) := box22827_6_startRows.map Grid.ofRows
private theorem box22827_6_start_eq : (some (angleStart row22827Pattern row22827Cuts (206743370393976, 207112806300908))) = box22827_6_start := by decide +kernel

private def box22827_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_start.bind (run row22827Orientation.signs 18 0x21303210215321303210b375215321303210b3a9b175a6742153a3827382735185316490))).map Grid.toRows)
private def box22827_6_gram0_run0 : Option (Grid 12) := box22827_6_gram0_run0Rows.map Grid.ofRows
private theorem box22827_6_gram0_run0_eq : (box22827_6_start.bind (run row22827Orientation.signs 18 0x21303210215321303210b375215321303210b3a9b175a6742153a3827382735185316490)) = box22827_6_gram0_run0 := by decide +kernel

private theorem box22827_6_gram0_run : box22827_6_start.bind (run row22827Orientation.signs 18 0x21303210215321303210b375215321303210b3a9b175a6742153a3827382735185316490) = box22827_6_gram0_run0 :=
  box22827_6_gram0_run0_eq

private def box22827_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram0_run0 0 0 6 10 (96437316154728) false).map Grid.toRows)
private def box22827_6_gram0_left : Option (Grid 12) := box22827_6_gram0_leftRows.map Grid.ofRows
private theorem box22827_6_gram0_left_eq : splitChild? row22827Orientation.signs box22827_6_gram0_run0 0 0 6 10 (96437316154728) false = box22827_6_gram0_left := by decide +kernel

private def box22827_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram0_run0 0 0 6 10 (96437316154728) true).map Grid.toRows)
private def box22827_6_gram0_right : Option (Grid 12) := box22827_6_gram0_rightRows.map Grid.ofRows
private theorem box22827_6_gram0_right_eq : splitChild? row22827Orientation.signs box22827_6_gram0_run0 0 0 6 10 (96437316154728) true = box22827_6_gram0_right := by decide +kernel

private def box22827_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram0_left.bind (run row22827Orientation.signs 13 0x2153803232102153502121303210215321303210215321303210))).map Grid.toRows)
private def box22827_6_gram1_run0 : Option (Grid 12) := box22827_6_gram1_run0Rows.map Grid.ofRows
private theorem box22827_6_gram1_run0_eq : (box22827_6_gram0_left.bind (run row22827Orientation.signs 13 0x2153803232102153502121303210215321303210215321303210)) = box22827_6_gram1_run0 := by decide +kernel

private theorem box22827_6_gram1_run : box22827_6_gram0_left.bind (run row22827Orientation.signs 13 0x2153803232102153502121303210215321303210215321303210) = box22827_6_gram1_run0 :=
  box22827_6_gram1_run0_eq

private def box22827_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram1_run0 0 0 6 10 (59334175276410) false).map Grid.toRows)
private def box22827_6_gram1_left : Option (Grid 12) := box22827_6_gram1_leftRows.map Grid.ofRows
private theorem box22827_6_gram1_left_eq : splitChild? row22827Orientation.signs box22827_6_gram1_run0 0 0 6 10 (59334175276410) false = box22827_6_gram1_left := by decide +kernel

private def box22827_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram1_run0 0 0 6 10 (59334175276410) true).map Grid.toRows)
private def box22827_6_gram1_right : Option (Grid 12) := box22827_6_gram1_rightRows.map Grid.ofRows
private theorem box22827_6_gram1_right_eq : splitChild? row22827Orientation.signs box22827_6_gram1_run0 0 0 6 10 (59334175276410) true = box22827_6_gram1_right := by decide +kernel

private def box22827_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_6_gram2_run0 : Option (Grid 12) := box22827_6_gram2_run0Rows.map Grid.ofRows
private theorem box22827_6_gram2_run0_eq : (box22827_6_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_6_gram2_run0 := by decide +kernel

private theorem box22827_6_gram2_run : box22827_6_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_6_gram2_run0 :=
  box22827_6_gram2_run0_eq

def box22827_6_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_6_gram2_checked : box22827_6_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_6_gram2_run (by decide +kernel)

private def box22827_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6))).map Grid.toRows)
private def box22827_6_gram3_run0 : Option (Grid 12) := box22827_6_gram3_run0Rows.map Grid.ofRows
private theorem box22827_6_gram3_run0_eq : (box22827_6_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6)) = box22827_6_gram3_run0 := by decide +kernel

private theorem box22827_6_gram3_run : box22827_6_gram1_right.bind (run row22827Orientation.signs 2 0x98bab8a6) = box22827_6_gram3_run0 :=
  box22827_6_gram3_run0_eq

private def box22827_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram3_run0 0 0 4 6 (-50758675097715) false).map Grid.toRows)
private def box22827_6_gram3_left : Option (Grid 12) := box22827_6_gram3_leftRows.map Grid.ofRows
private theorem box22827_6_gram3_left_eq : splitChild? row22827Orientation.signs box22827_6_gram3_run0 0 0 4 6 (-50758675097715) false = box22827_6_gram3_left := by decide +kernel

private def box22827_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram3_run0 0 0 4 6 (-50758675097715) true).map Grid.toRows)
private def box22827_6_gram3_right : Option (Grid 12) := box22827_6_gram3_rightRows.map Grid.ofRows
private theorem box22827_6_gram3_right_eq : splitChild? row22827Orientation.signs box22827_6_gram3_run0 0 0 4 6 (-50758675097715) true = box22827_6_gram3_right := by decide +kernel

private def box22827_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram3_left.bind (run row22827Orientation.signs 10 0x619491b7b1866194976476a4649091b740966184))).map Grid.toRows)
private def box22827_6_gram4_run0 : Option (Grid 12) := box22827_6_gram4_run0Rows.map Grid.ofRows
private theorem box22827_6_gram4_run0_eq : (box22827_6_gram3_left.bind (run row22827Orientation.signs 10 0x619491b7b1866194976476a4649091b740966184)) = box22827_6_gram4_run0 := by decide +kernel

private theorem box22827_6_gram4_run : box22827_6_gram3_left.bind (run row22827Orientation.signs 10 0x619491b7b1866194976476a4649091b740966184) = box22827_6_gram4_run0 :=
  box22827_6_gram4_run0_eq

private def box22827_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram4_run0 0 0 6 10 (77885745715569) false).map Grid.toRows)
private def box22827_6_gram4_left : Option (Grid 12) := box22827_6_gram4_leftRows.map Grid.ofRows
private theorem box22827_6_gram4_left_eq : splitChild? row22827Orientation.signs box22827_6_gram4_run0 0 0 6 10 (77885745715569) false = box22827_6_gram4_left := by decide +kernel

private def box22827_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram4_run0 0 0 6 10 (77885745715569) true).map Grid.toRows)
private def box22827_6_gram4_right : Option (Grid 12) := box22827_6_gram4_rightRows.map Grid.ofRows
private theorem box22827_6_gram4_right_eq : splitChild? row22827Orientation.signs box22827_6_gram4_run0 0 0 6 10 (77885745715569) true = box22827_6_gram4_right := by decide +kernel

private def box22827_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram4_left.bind (run row22827Orientation.signs 32 0x514354825382438285328432548142814321213085b742a7a287a2863285819382535382853287618510321085b791b7b186218561946184819380528571876184ba85b791b785b6b4a6b986b486b186619491849764876165b7b8a698a684a676a4a964))).map Grid.toRows)
private def box22827_6_gram5_run0 : Option (Grid 12) := box22827_6_gram5_run0Rows.map Grid.ofRows
private theorem box22827_6_gram5_run0_eq : (box22827_6_gram4_left.bind (run row22827Orientation.signs 32 0x514354825382438285328432548142814321213085b742a7a287a2863285819382535382853287618510321085b791b7b186218561946184819380528571876184ba85b791b785b6b4a6b986b486b186619491849764876165b7b8a698a684a676a4a964)) = box22827_6_gram5_run0 := by decide +kernel

private def box22827_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram5_run0.bind (run row22827Orientation.signs 18 0x514354825382438285328432548142814321213085b742a7a287a2863285819382535382))).map Grid.toRows)
private def box22827_6_gram5_run32 : Option (Grid 12) := box22827_6_gram5_run32Rows.map Grid.ofRows
private theorem box22827_6_gram5_run32_eq : (box22827_6_gram5_run0.bind (run row22827Orientation.signs 18 0x514354825382438285328432548142814321213085b742a7a287a2863285819382535382)) = box22827_6_gram5_run32 := by decide +kernel

private theorem box22827_6_gram5_run : box22827_6_gram4_left.bind (run row22827Orientation.signs 50 0x514354825382438285328432548142814321213085b742a7a287a2863285819382535382853287618510321085b791b7b186218561946184819380528571876184ba85b791b785b6b4a6b986b486b186619491849764876165b7b8a698a684a676a4a964) = box22827_6_gram5_run32 :=
  run_from_eq row22827Orientation.signs 32 18 0x514354825382438285328432548142814321213085b742a7a287a2863285819382535382853287618510321085b791b7b186218561946184819380528571876184ba85b791b785b6b4a6b986b486b186619491849764876165b7b8a698a684a676a4a964 box22827_6_gram5_run0_eq (box22827_6_gram5_run32_eq)

def box22827_6_gram5 : Tree 12 := .close 50 0x514354825382438285328432548142814321213085b742a7a287a2863285819382535382853287618510321085b791b7b186218561946184819380528571876184ba85b791b785b6b4a6b986b486b186619491849764876165b7b8a698a684a676a4a964
private theorem box22827_6_gram5_checked : box22827_6_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box22827_6_gram5_run (by decide +kernel)

private def box22827_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram4_right.bind (run row22827Orientation.signs 21 0x63b863a8b386b375b893a3b973b963b9b386b37573b963b9b986b386976463b963a8b8a698a676a4a964))).map Grid.toRows)
private def box22827_6_gram6_run0 : Option (Grid 12) := box22827_6_gram6_run0Rows.map Grid.ofRows
private theorem box22827_6_gram6_run0_eq : (box22827_6_gram4_right.bind (run row22827Orientation.signs 21 0x63b863a8b386b375b893a3b973b963b9b386b37573b963b9b986b386976463b963a8b8a698a676a4a964)) = box22827_6_gram6_run0 := by decide +kernel

private theorem box22827_6_gram6_run : box22827_6_gram4_right.bind (run row22827Orientation.signs 21 0x63b863a8b386b375b893a3b973b963b9b386b37573b963b9b986b386976463b963a8b8a698a676a4a964) = box22827_6_gram6_run0 :=
  box22827_6_gram6_run0_eq

def box22827_6_gram6 : Tree 12 := .close 21 0x63b863a8b386b375b893a3b973b963b9b386b37573b963b9b986b386976463b963a8b8a698a676a4a964
private theorem box22827_6_gram6_checked : box22827_6_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box22827_6_gram6_run (by decide +kernel)

def box22827_6_gram4 : Tree 12 := .split 10 0x619491b7b1866194976476a4649091b740966184 6 10 (77885745715569) box22827_6_gram5 box22827_6_gram6
private theorem box22827_6_gram4_checked : box22827_6_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_6_gram4_run box22827_6_gram4_left_eq box22827_6_gram4_right_eq box22827_6_gram5_checked box22827_6_gram6_checked

private def box22827_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram3_right.bind (run row22827Orientation.signs 8 0x85b68764658285328510b48676a48064))).map Grid.toRows)
private def box22827_6_gram7_run0 : Option (Grid 12) := box22827_6_gram7_run0Rows.map Grid.ofRows
private theorem box22827_6_gram7_run0_eq : (box22827_6_gram3_right.bind (run row22827Orientation.signs 8 0x85b68764658285328510b48676a48064)) = box22827_6_gram7_run0 := by decide +kernel

private theorem box22827_6_gram7_run : box22827_6_gram3_right.bind (run row22827Orientation.signs 8 0x85b68764658285328510b48676a48064) = box22827_6_gram7_run0 :=
  box22827_6_gram7_run0_eq

private def box22827_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram7_run0 0 0 6 10 (77885745715569) false).map Grid.toRows)
private def box22827_6_gram7_left : Option (Grid 12) := box22827_6_gram7_leftRows.map Grid.ofRows
private theorem box22827_6_gram7_left_eq : splitChild? row22827Orientation.signs box22827_6_gram7_run0 0 0 6 10 (77885745715569) false = box22827_6_gram7_left := by decide +kernel

private def box22827_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram7_run0 0 0 6 10 (77885745715569) true).map Grid.toRows)
private def box22827_6_gram7_right : Option (Grid 12) := box22827_6_gram7_rightRows.map Grid.ofRows
private theorem box22827_6_gram7_right_eq : splitChild? row22827Orientation.signs box22827_6_gram7_run0 0 0 6 10 (77885745715569) true = box22827_6_gram7_right := by decide +kernel

private def box22827_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram7_left.bind (run row22827Orientation.signs 15 0x84324321213042a7a287a28632858253538284ba85b7b8a687a6b4a676a4))).map Grid.toRows)
private def box22827_6_gram8_run0 : Option (Grid 12) := box22827_6_gram8_run0Rows.map Grid.ofRows
private theorem box22827_6_gram8_run0_eq : (box22827_6_gram7_left.bind (run row22827Orientation.signs 15 0x84324321213042a7a287a28632858253538284ba85b7b8a687a6b4a676a4)) = box22827_6_gram8_run0 := by decide +kernel

private theorem box22827_6_gram8_run : box22827_6_gram7_left.bind (run row22827Orientation.signs 15 0x84324321213042a7a287a28632858253538284ba85b7b8a687a6b4a676a4) = box22827_6_gram8_run0 :=
  box22827_6_gram8_run0_eq

def box22827_6_gram8 : Tree 12 := .close 15 0x84324321213042a7a287a28632858253538284ba85b7b8a687a6b4a676a4
private theorem box22827_6_gram8_checked : box22827_6_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box22827_6_gram8_run (by decide +kernel)

private def box22827_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram7_right.bind (run row22827Orientation.signs 15 0x853285b63285825365a885b7a5b6658487645382548184ba85b7b8a6b4a6))).map Grid.toRows)
private def box22827_6_gram9_run0 : Option (Grid 12) := box22827_6_gram9_run0Rows.map Grid.ofRows
private theorem box22827_6_gram9_run0_eq : (box22827_6_gram7_right.bind (run row22827Orientation.signs 15 0x853285b63285825365a885b7a5b6658487645382548184ba85b7b8a6b4a6)) = box22827_6_gram9_run0 := by decide +kernel

private theorem box22827_6_gram9_run : box22827_6_gram7_right.bind (run row22827Orientation.signs 15 0x853285b63285825365a885b7a5b6658487645382548184ba85b7b8a6b4a6) = box22827_6_gram9_run0 :=
  box22827_6_gram9_run0_eq

def box22827_6_gram9 : Tree 12 := .close 15 0x853285b63285825365a885b7a5b6658487645382548184ba85b7b8a6b4a6
private theorem box22827_6_gram9_checked : box22827_6_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box22827_6_gram9_run (by decide +kernel)

def box22827_6_gram7 : Tree 12 := .split 8 0x85b68764658285328510b48676a48064 6 10 (77885745715569) box22827_6_gram8 box22827_6_gram9
private theorem box22827_6_gram7_checked : box22827_6_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box22827_6_gram7_run box22827_6_gram7_left_eq box22827_6_gram7_right_eq box22827_6_gram8_checked box22827_6_gram9_checked

def box22827_6_gram3 : Tree 12 := .split 2 0x98bab8a6 4 6 (-50758675097715) box22827_6_gram4 box22827_6_gram7
private theorem box22827_6_gram3_checked : box22827_6_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_6_gram3_run box22827_6_gram3_left_eq box22827_6_gram3_right_eq box22827_6_gram4_checked box22827_6_gram7_checked

def box22827_6_gram1 : Tree 12 := .split 13 0x2153803232102153502121303210215321303210215321303210 6 10 (59334175276410) box22827_6_gram2 box22827_6_gram3
private theorem box22827_6_gram1_checked : box22827_6_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_6_gram1_run box22827_6_gram1_left_eq box22827_6_gram1_right_eq box22827_6_gram2_checked box22827_6_gram3_checked

private def box22827_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram0_right.bind (run row22827Orientation.signs 25 0xb871857173b9873273b5b386b8713210215387322130321073b597b321533210b386b87187212130321063a963a876a42153))).map Grid.toRows)
private def box22827_6_gram10_run0 : Option (Grid 12) := box22827_6_gram10_run0Rows.map Grid.ofRows
private theorem box22827_6_gram10_run0_eq : (box22827_6_gram0_right.bind (run row22827Orientation.signs 25 0xb871857173b9873273b5b386b8713210215387322130321073b597b321533210b386b87187212130321063a963a876a42153)) = box22827_6_gram10_run0 := by decide +kernel

private theorem box22827_6_gram10_run : box22827_6_gram0_right.bind (run row22827Orientation.signs 25 0xb871857173b9873273b5b386b8713210215387322130321073b597b321533210b386b87187212130321063a963a876a42153) = box22827_6_gram10_run0 :=
  box22827_6_gram10_run0_eq

private def box22827_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram10_run0 0 0 6 10 (133540457033046) false).map Grid.toRows)
private def box22827_6_gram10_left : Option (Grid 12) := box22827_6_gram10_leftRows.map Grid.ofRows
private theorem box22827_6_gram10_left_eq : splitChild? row22827Orientation.signs box22827_6_gram10_run0 0 0 6 10 (133540457033046) false = box22827_6_gram10_left := by decide +kernel

private def box22827_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_6_gram10_run0 0 0 6 10 (133540457033046) true).map Grid.toRows)
private def box22827_6_gram10_right : Option (Grid 12) := box22827_6_gram10_rightRows.map Grid.ofRows
private theorem box22827_6_gram10_right_eq : splitChild? row22827Orientation.signs box22827_6_gram10_run0 0 0 6 10 (133540457033046) true = box22827_6_gram10_right := by decide +kernel

private def box22827_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram10_left.bind (run row22827Orientation.signs 17 0xb38663b5b37565737382538287b1b3a863a885b7b18785b6a3b6b8a6a386b3756573))).map Grid.toRows)
private def box22827_6_gram11_run0 : Option (Grid 12) := box22827_6_gram11_run0Rows.map Grid.ofRows
private theorem box22827_6_gram11_run0_eq : (box22827_6_gram10_left.bind (run row22827Orientation.signs 17 0xb38663b5b37565737382538287b1b3a863a885b7b18785b6a3b6b8a6a386b3756573)) = box22827_6_gram11_run0 := by decide +kernel

private theorem box22827_6_gram11_run : box22827_6_gram10_left.bind (run row22827Orientation.signs 17 0xb38663b5b37565737382538287b1b3a863a885b7b18785b6a3b6b8a6a386b3756573) = box22827_6_gram11_run0 :=
  box22827_6_gram11_run0_eq

def box22827_6_gram11 : Tree 12 := .close 17 0xb38663b5b37565737382538287b1b3a863a885b7b18785b6a3b6b8a6a386b3756573
private theorem box22827_6_gram11_checked : box22827_6_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box22827_6_gram11_run (by decide +kernel)

private def box22827_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_6_gram10_right.bind (run row22827Orientation.signs 2 0xa8b6b8a6))).map Grid.toRows)
private def box22827_6_gram12_run0 : Option (Grid 12) := box22827_6_gram12_run0Rows.map Grid.ofRows
private theorem box22827_6_gram12_run0_eq : (box22827_6_gram10_right.bind (run row22827Orientation.signs 2 0xa8b6b8a6)) = box22827_6_gram12_run0 := by decide +kernel

private theorem box22827_6_gram12_run : box22827_6_gram10_right.bind (run row22827Orientation.signs 2 0xa8b6b8a6) = box22827_6_gram12_run0 :=
  box22827_6_gram12_run0_eq

def box22827_6_gram12 : Tree 12 := .close 2 0xa8b6b8a6
private theorem box22827_6_gram12_checked : box22827_6_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box22827_6_gram12_run (by decide +kernel)

def box22827_6_gram10 : Tree 12 := .split 25 0xb871857173b9873273b5b386b8713210215387322130321073b597b321533210b386b87187212130321063a963a876a42153 6 10 (133540457033046) box22827_6_gram11 box22827_6_gram12
private theorem box22827_6_gram10_checked : box22827_6_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22827_6_gram10_run box22827_6_gram10_left_eq box22827_6_gram10_right_eq box22827_6_gram11_checked box22827_6_gram12_checked

def box22827_6_gram0 : Tree 12 := .split 18 0x21303210215321303210b375215321303210b3a9b175a6742153a3827382735185316490 6 10 (96437316154728) box22827_6_gram1 box22827_6_gram10
private theorem box22827_6_gram0_checked : box22827_6_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_6_start = true :=
  Tree.checkToFrom_split_eq box22827_6_gram0_run box22827_6_gram0_left_eq box22827_6_gram0_right_eq box22827_6_gram1_checked box22827_6_gram10_checked

def box22827_6 : CoherenceTree 12 := .box box22827_6_gram0

theorem box22827_6_checked : box22827_6.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22827_6_gram0)
    box22827_6_start_eq box22827_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

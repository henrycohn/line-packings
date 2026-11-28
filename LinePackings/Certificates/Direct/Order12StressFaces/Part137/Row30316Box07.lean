module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30316_7_start : Option (Grid 12) := box30316_7_startRows.map Grid.ofRows
private theorem box30316_7_start_eq : (some (angleStart row30316Pattern row30316Cuts (206373934487043, 206743370393976))) = box30316_7_start := by decide +kernel

private def box30316_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_start.bind (run row30316Orientation.signs 23 0x53a885a686b5ba65b265a265a972615265baa3b8b4a885a686b5ba6585ba65ba85a6ba6565ba61a58295ba6565a2))).map Grid.toRows)
private def box30316_7_gram0_run0 : Option (Grid 12) := box30316_7_gram0_run0Rows.map Grid.ofRows
private theorem box30316_7_gram0_run0_eq : (box30316_7_start.bind (run row30316Orientation.signs 23 0x53a885a686b5ba65b265a265a972615265baa3b8b4a885a686b5ba6585ba65ba85a6ba6565ba61a58295ba6565a2)) = box30316_7_gram0_run0 := by decide +kernel

private theorem box30316_7_gram0_run : box30316_7_start.bind (run row30316Orientation.signs 23 0x53a885a686b5ba65b265a265a972615265baa3b8b4a885a686b5ba6585ba65ba85a6ba6565ba61a58295ba6565a2) = box30316_7_gram0_run0 :=
  box30316_7_gram0_run0_eq

private def box30316_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram0_run0 0 0 8 9 (110864758776156) false).map Grid.toRows)
private def box30316_7_gram0_left : Option (Grid 12) := box30316_7_gram0_leftRows.map Grid.ofRows
private theorem box30316_7_gram0_left_eq : splitChild? row30316Orientation.signs box30316_7_gram0_run0 0 0 8 9 (110864758776156) false = box30316_7_gram0_left := by decide +kernel

private def box30316_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram0_run0 0 0 8 9 (110864758776156) true).map Grid.toRows)
private def box30316_7_gram0_right : Option (Grid 12) := box30316_7_gram0_rightRows.map Grid.ofRows
private theorem box30316_7_gram0_right_eq : splitChild? row30316Orientation.signs box30316_7_gram0_run0 0 0 8 9 (110864758776156) true = box30316_7_gram0_right := by decide +kernel

private def box30316_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram0_left.bind (run row30316Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30316_7_gram1_run0 : Option (Grid 12) := box30316_7_gram1_run0Rows.map Grid.ofRows
private theorem box30316_7_gram1_run0_eq : (box30316_7_gram0_left.bind (run row30316Orientation.signs 1 0xb498)) = box30316_7_gram1_run0 := by decide +kernel

private theorem box30316_7_gram1_run : box30316_7_gram0_left.bind (run row30316Orientation.signs 1 0xb498) = box30316_7_gram1_run0 :=
  box30316_7_gram1_run0_eq

private def box30316_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram1_run0 0 0 9 10 (118757708804460) false).map Grid.toRows)
private def box30316_7_gram1_left : Option (Grid 12) := box30316_7_gram1_leftRows.map Grid.ofRows
private theorem box30316_7_gram1_left_eq : splitChild? row30316Orientation.signs box30316_7_gram1_run0 0 0 9 10 (118757708804460) false = box30316_7_gram1_left := by decide +kernel

private def box30316_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram1_run0 0 0 9 10 (118757708804460) true).map Grid.toRows)
private def box30316_7_gram1_right : Option (Grid 12) := box30316_7_gram1_rightRows.map Grid.ofRows
private theorem box30316_7_gram1_right_eq : splitChild? row30316Orientation.signs box30316_7_gram1_run0 0 0 9 10 (118757708804460) true = box30316_7_gram1_right := by decide +kernel

private def box30316_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram1_left.bind (run row30316Orientation.signs 19 0x31bab1a291a2a3924297321031ba64b972a961a921a996a7b2a696a592a5a295b1a4b19491a2))).map Grid.toRows)
private def box30316_7_gram2_run0 : Option (Grid 12) := box30316_7_gram2_run0Rows.map Grid.ofRows
private theorem box30316_7_gram2_run0_eq : (box30316_7_gram1_left.bind (run row30316Orientation.signs 19 0x31bab1a291a2a3924297321031ba64b972a961a921a996a7b2a696a592a5a295b1a4b19491a2)) = box30316_7_gram2_run0 := by decide +kernel

private theorem box30316_7_gram2_run : box30316_7_gram1_left.bind (run row30316Orientation.signs 19 0x31bab1a291a2a3924297321031ba64b972a961a921a996a7b2a696a592a5a295b1a4b19491a2) = box30316_7_gram2_run0 :=
  box30316_7_gram2_run0_eq

private def box30316_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram2_run0 0 0 8 9 (66005680124468) false).map Grid.toRows)
private def box30316_7_gram2_left : Option (Grid 12) := box30316_7_gram2_leftRows.map Grid.ofRows
private theorem box30316_7_gram2_left_eq : splitChild? row30316Orientation.signs box30316_7_gram2_run0 0 0 8 9 (66005680124468) false = box30316_7_gram2_left := by decide +kernel

private def box30316_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram2_run0 0 0 8 9 (66005680124468) true).map Grid.toRows)
private def box30316_7_gram2_right : Option (Grid 12) := box30316_7_gram2_rightRows.map Grid.ofRows
private theorem box30316_7_gram2_right_eq : splitChild? row30316Orientation.signs box30316_7_gram2_run0 0 0 8 9 (66005680124468) true = box30316_7_gram2_right := by decide +kernel

private def box30316_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram2_left.bind (run row30316Orientation.signs 15 0x312031ba32a921a993a8a39898b4b194a98391a2a392321021a9b498a983))).map Grid.toRows)
private def box30316_7_gram3_run0 : Option (Grid 12) := box30316_7_gram3_run0Rows.map Grid.ofRows
private theorem box30316_7_gram3_run0_eq : (box30316_7_gram2_left.bind (run row30316Orientation.signs 15 0x312031ba32a921a993a8a39898b4b194a98391a2a392321021a9b498a983)) = box30316_7_gram3_run0 := by decide +kernel

private theorem box30316_7_gram3_run : box30316_7_gram2_left.bind (run row30316Orientation.signs 15 0x312031ba32a921a993a8a39898b4b194a98391a2a392321021a9b498a983) = box30316_7_gram3_run0 :=
  box30316_7_gram3_run0_eq

def box30316_7_gram3 : Tree 12 := .close 15 0x312031ba32a921a993a8a39898b4b194a98391a2a392321021a9b498a983
private theorem box30316_7_gram3_checked : box30316_7_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30316_7_gram3_run (by decide +kernel)

private def box30316_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram2_right.bind (run row30316Orientation.signs 14 0x54a664a1b2a161206032321031ba63a921a9a392a972b1a454bab498))).map Grid.toRows)
private def box30316_7_gram4_run0 : Option (Grid 12) := box30316_7_gram4_run0Rows.map Grid.ofRows
private theorem box30316_7_gram4_run0_eq : (box30316_7_gram2_right.bind (run row30316Orientation.signs 14 0x54a664a1b2a161206032321031ba63a921a9a392a972b1a454bab498)) = box30316_7_gram4_run0 := by decide +kernel

private theorem box30316_7_gram4_run : box30316_7_gram2_right.bind (run row30316Orientation.signs 14 0x54a664a1b2a161206032321031ba63a921a9a392a972b1a454bab498) = box30316_7_gram4_run0 :=
  box30316_7_gram4_run0_eq

private def box30316_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram4_run0 0 0 9 10 (86664207924528) false).map Grid.toRows)
private def box30316_7_gram4_left : Option (Grid 12) := box30316_7_gram4_leftRows.map Grid.ofRows
private theorem box30316_7_gram4_left_eq : splitChild? row30316Orientation.signs box30316_7_gram4_run0 0 0 9 10 (86664207924528) false = box30316_7_gram4_left := by decide +kernel

private def box30316_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram4_run0 0 0 9 10 (86664207924528) true).map Grid.toRows)
private def box30316_7_gram4_right : Option (Grid 12) := box30316_7_gram4_rightRows.map Grid.ofRows
private theorem box30316_7_gram4_right_eq : splitChild? row30316Orientation.signs box30316_7_gram4_run0 0 0 9 10 (86664207924528) true = box30316_7_gram4_right := by decide +kernel

private def box30316_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4))).map Grid.toRows)
private def box30316_7_gram5_run0 : Option (Grid 12) := box30316_7_gram5_run0Rows.map Grid.ofRows
private theorem box30316_7_gram5_run0_eq : (box30316_7_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4)) = box30316_7_gram5_run0 := by decide +kernel

private theorem box30316_7_gram5_run : box30316_7_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4) = box30316_7_gram5_run0 :=
  box30316_7_gram5_run0_eq

def box30316_7_gram5 : Tree 12 := .close 3 0xa19696a591a4
private theorem box30316_7_gram5_checked : box30316_7_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_7_gram5_run (by decide +kernel)

private def box30316_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram4_right.bind (run row30316Orientation.signs 32 0x9142913242a1a241a42121303120321042a932a921a931a893a792a5a195a2658194a29391a2a39242a142512130321065ba42ba31ba32a921a993a7a697a29391a2a392))).map Grid.toRows)
private def box30316_7_gram6_run0 : Option (Grid 12) := box30316_7_gram6_run0Rows.map Grid.ofRows
private theorem box30316_7_gram6_run0_eq : (box30316_7_gram4_right.bind (run row30316Orientation.signs 32 0x9142913242a1a241a42121303120321042a932a921a931a893a792a5a195a2658194a29391a2a39242a142512130321065ba42ba31ba32a921a993a7a697a29391a2a392)) = box30316_7_gram6_run0 := by decide +kernel

private def box30316_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram6_run0.bind (run row30316Orientation.signs 2 0x91429132))).map Grid.toRows)
private def box30316_7_gram6_run32 : Option (Grid 12) := box30316_7_gram6_run32Rows.map Grid.ofRows
private theorem box30316_7_gram6_run32_eq : (box30316_7_gram6_run0.bind (run row30316Orientation.signs 2 0x91429132)) = box30316_7_gram6_run32 := by decide +kernel

private theorem box30316_7_gram6_run : box30316_7_gram4_right.bind (run row30316Orientation.signs 34 0x9142913242a1a241a42121303120321042a932a921a931a893a792a5a195a2658194a29391a2a39242a142512130321065ba42ba31ba32a921a993a7a697a29391a2a392) = box30316_7_gram6_run32 :=
  run_from_eq row30316Orientation.signs 32 2 0x9142913242a1a241a42121303120321042a932a921a931a893a792a5a195a2658194a29391a2a39242a142512130321065ba42ba31ba32a921a993a7a697a29391a2a392 box30316_7_gram6_run0_eq (box30316_7_gram6_run32_eq)

def box30316_7_gram6 : Tree 12 := .close 34 0x9142913242a1a241a42121303120321042a932a921a931a893a792a5a195a2658194a29391a2a39242a142512130321065ba42ba31ba32a921a993a7a697a29391a2a392
private theorem box30316_7_gram6_checked : box30316_7_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_7_gram6_run (by decide +kernel)

def box30316_7_gram4 : Tree 12 := .split 14 0x54a664a1b2a161206032321031ba63a921a9a392a972b1a454bab498 9 10 (86664207924528) box30316_7_gram5 box30316_7_gram6
private theorem box30316_7_gram4_checked : box30316_7_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30316_7_gram4_run box30316_7_gram4_left_eq box30316_7_gram4_right_eq box30316_7_gram5_checked box30316_7_gram6_checked

def box30316_7_gram2 : Tree 12 := .split 19 0x31bab1a291a2a3924297321031ba64b972a961a921a996a7b2a696a592a5a295b1a4b19491a2 8 9 (66005680124468) box30316_7_gram3 box30316_7_gram4
private theorem box30316_7_gram2_checked : box30316_7_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30316_7_gram2_run box30316_7_gram2_left_eq box30316_7_gram2_right_eq box30316_7_gram3_checked box30316_7_gram4_checked

private def box30316_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram1_right.bind (run row30316Orientation.signs 5 0x21bab1a4b19496ba91a4))).map Grid.toRows)
private def box30316_7_gram7_run0 : Option (Grid 12) := box30316_7_gram7_run0Rows.map Grid.ofRows
private theorem box30316_7_gram7_run0_eq : (box30316_7_gram1_right.bind (run row30316Orientation.signs 5 0x21bab1a4b19496ba91a4)) = box30316_7_gram7_run0 := by decide +kernel

private theorem box30316_7_gram7_run : box30316_7_gram1_right.bind (run row30316Orientation.signs 5 0x21bab1a4b19496ba91a4) = box30316_7_gram7_run0 :=
  box30316_7_gram7_run0_eq

private def box30316_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram7_run0 0 0 8 9 (66005680124468) false).map Grid.toRows)
private def box30316_7_gram7_left : Option (Grid 12) := box30316_7_gram7_leftRows.map Grid.ofRows
private theorem box30316_7_gram7_left_eq : splitChild? row30316Orientation.signs box30316_7_gram7_run0 0 0 8 9 (66005680124468) false = box30316_7_gram7_left := by decide +kernel

private def box30316_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram7_run0 0 0 8 9 (66005680124468) true).map Grid.toRows)
private def box30316_7_gram7_right : Option (Grid 12) := box30316_7_gram7_rightRows.map Grid.ofRows
private theorem box30316_7_gram7_right_eq : splitChild? row30316Orientation.signs box30316_7_gram7_run0 0 0 8 9 (66005680124468) true = box30316_7_gram7_right := by decide +kernel

private def box30316_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram7_left.bind (run row30316Orientation.signs 4 0xb984b49898b4b498))).map Grid.toRows)
private def box30316_7_gram8_run0 : Option (Grid 12) := box30316_7_gram8_run0Rows.map Grid.ofRows
private theorem box30316_7_gram8_run0_eq : (box30316_7_gram7_left.bind (run row30316Orientation.signs 4 0xb984b49898b4b498)) = box30316_7_gram8_run0 := by decide +kernel

private theorem box30316_7_gram8_run : box30316_7_gram7_left.bind (run row30316Orientation.signs 4 0xb984b49898b4b498) = box30316_7_gram8_run0 :=
  box30316_7_gram8_run0_eq

def box30316_7_gram8 : Tree 12 := .close 4 0xb984b49898b4b498
private theorem box30316_7_gram8_checked : box30316_7_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30316_7_gram8_run (by decide +kernel)

private def box30316_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram7_right.bind (run row30316Orientation.signs 6 0x42b88293321031ba93a7a983))).map Grid.toRows)
private def box30316_7_gram9_run0 : Option (Grid 12) := box30316_7_gram9_run0Rows.map Grid.ofRows
private theorem box30316_7_gram9_run0_eq : (box30316_7_gram7_right.bind (run row30316Orientation.signs 6 0x42b88293321031ba93a7a983)) = box30316_7_gram9_run0 := by decide +kernel

private theorem box30316_7_gram9_run : box30316_7_gram7_right.bind (run row30316Orientation.signs 6 0x42b88293321031ba93a7a983) = box30316_7_gram9_run0 :=
  box30316_7_gram9_run0_eq

private def box30316_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram9_run0 0 0 9 10 (146959139332370) false).map Grid.toRows)
private def box30316_7_gram9_left : Option (Grid 12) := box30316_7_gram9_leftRows.map Grid.ofRows
private theorem box30316_7_gram9_left_eq : splitChild? row30316Orientation.signs box30316_7_gram9_run0 0 0 9 10 (146959139332370) false = box30316_7_gram9_left := by decide +kernel

private def box30316_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram9_run0 0 0 9 10 (146959139332370) true).map Grid.toRows)
private def box30316_7_gram9_right : Option (Grid 12) := box30316_7_gram9_rightRows.map Grid.ofRows
private theorem box30316_7_gram9_right_eq : splitChild? row30316Orientation.signs box30316_7_gram9_run0 0 0 9 10 (146959139332370) true = box30316_7_gram9_right := by decide +kernel

private def box30316_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram9_left.bind (run row30316Orientation.signs 17 0x31ba21ba93a7a19591a2a392321031ba21ba64b961a993a796a592a5b293a293a392))).map Grid.toRows)
private def box30316_7_gram10_run0 : Option (Grid 12) := box30316_7_gram10_run0Rows.map Grid.ofRows
private theorem box30316_7_gram10_run0_eq : (box30316_7_gram9_left.bind (run row30316Orientation.signs 17 0x31ba21ba93a7a19591a2a392321031ba21ba64b961a993a796a592a5b293a293a392)) = box30316_7_gram10_run0 := by decide +kernel

private theorem box30316_7_gram10_run : box30316_7_gram9_left.bind (run row30316Orientation.signs 17 0x31ba21ba93a7a19591a2a392321031ba21ba64b961a993a796a592a5b293a293a392) = box30316_7_gram10_run0 :=
  box30316_7_gram10_run0_eq

private def box30316_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram10_run0 0 0 8 9 (88435219450312) false).map Grid.toRows)
private def box30316_7_gram10_left : Option (Grid 12) := box30316_7_gram10_leftRows.map Grid.ofRows
private theorem box30316_7_gram10_left_eq : splitChild? row30316Orientation.signs box30316_7_gram10_run0 0 0 8 9 (88435219450312) false = box30316_7_gram10_left := by decide +kernel

private def box30316_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram10_run0 0 0 8 9 (88435219450312) true).map Grid.toRows)
private def box30316_7_gram10_right : Option (Grid 12) := box30316_7_gram10_rightRows.map Grid.ofRows
private theorem box30316_7_gram10_right_eq : splitChild? row30316Orientation.signs box30316_7_gram10_run0 0 0 8 9 (88435219450312) true = box30316_7_gram10_right := by decide +kernel

private def box30316_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram10_left.bind (run row30316Orientation.signs 32 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21ba53a9b39893a7a195b1a4b293a29391a2a392321031baa293b1a2603264a13120321042ba31ba21bab498b39853986397b1a461a4b293a2933210))).map Grid.toRows)
private def box30316_7_gram11_run0 : Option (Grid 12) := box30316_7_gram11_run0Rows.map Grid.ofRows
private theorem box30316_7_gram11_run0_eq : (box30316_7_gram10_left.bind (run row30316Orientation.signs 32 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21ba53a9b39893a7a195b1a4b293a29391a2a392321031baa293b1a2603264a13120321042ba31ba21bab498b39853986397b1a461a4b293a2933210)) = box30316_7_gram11_run0 := by decide +kernel

private def box30316_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram11_run0.bind (run row30316Orientation.signs 32 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392))).map Grid.toRows)
private def box30316_7_gram11_run32 : Option (Grid 12) := box30316_7_gram11_run32Rows.map Grid.ofRows
private theorem box30316_7_gram11_run32_eq : (box30316_7_gram11_run0.bind (run row30316Orientation.signs 32 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392)) = box30316_7_gram11_run32 := by decide +kernel

private def box30316_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram11_run32.bind (run row30316Orientation.signs 32 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265))).map Grid.toRows)
private def box30316_7_gram11_run64 : Option (Grid 12) := box30316_7_gram11_run64Rows.map Grid.ofRows
private theorem box30316_7_gram11_run64_eq : (box30316_7_gram11_run32.bind (run row30316Orientation.signs 32 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265)) = box30316_7_gram11_run64 := by decide +kernel

private def box30316_7_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram11_run64.bind (run row30316Orientation.signs 4 0x54ba31ba21bab398))).map Grid.toRows)
private def box30316_7_gram11_run96 : Option (Grid 12) := box30316_7_gram11_run96Rows.map Grid.ofRows
private theorem box30316_7_gram11_run96_eq : (box30316_7_gram11_run64.bind (run row30316Orientation.signs 4 0x54ba31ba21bab398)) = box30316_7_gram11_run96 := by decide +kernel

private theorem box30316_7_gram11_run : box30316_7_gram10_left.bind (run row30316Orientation.signs 100 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21ba53a9b39893a7a195b1a4b293a29391a2a392321031baa293b1a2603264a13120321042ba31ba21bab498b39853986397b1a461a4b293a2933210) = box30316_7_gram11_run96 :=
  run_from_eq row30316Orientation.signs 32 68 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21ba53a9b39893a7a195b1a4b293a29391a2a392321031baa293b1a2603264a13120321042ba31ba21bab498b39853986397b1a461a4b293a2933210 box30316_7_gram11_run0_eq (run_from_eq row30316Orientation.signs 32 36 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392 box30316_7_gram11_run32_eq (run_from_eq row30316Orientation.signs 32 4 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265 box30316_7_gram11_run64_eq (box30316_7_gram11_run96_eq)))

private def box30316_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram11_run96 0 0 9 10 (132858424068415) false).map Grid.toRows)
private def box30316_7_gram11_left : Option (Grid 12) := box30316_7_gram11_leftRows.map Grid.ofRows
private theorem box30316_7_gram11_left_eq : splitChild? row30316Orientation.signs box30316_7_gram11_run96 0 0 9 10 (132858424068415) false = box30316_7_gram11_left := by decide +kernel

private def box30316_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_7_gram11_run96 0 0 9 10 (132858424068415) true).map Grid.toRows)
private def box30316_7_gram11_right : Option (Grid 12) := box30316_7_gram11_rightRows.map Grid.ofRows
private theorem box30316_7_gram11_right_eq : splitChild? row30316Orientation.signs box30316_7_gram11_run96 0 0 9 10 (132858424068415) true = box30316_7_gram11_right := by decide +kernel

private def box30316_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram11_left.bind (run row30316Orientation.signs 24 0x21b661b5b265b2a4b1a4b5626152ba42b2a142a1213031ba21ba32a9b398429893a792a5a195a293829391a2a3924251))).map Grid.toRows)
private def box30316_7_gram12_run0 : Option (Grid 12) := box30316_7_gram12_run0Rows.map Grid.ofRows
private theorem box30316_7_gram12_run0_eq : (box30316_7_gram11_left.bind (run row30316Orientation.signs 24 0x21b661b5b265b2a4b1a4b5626152ba42b2a142a1213031ba21ba32a9b398429893a792a5a195a293829391a2a3924251)) = box30316_7_gram12_run0 := by decide +kernel

private theorem box30316_7_gram12_run : box30316_7_gram11_left.bind (run row30316Orientation.signs 24 0x21b661b5b265b2a4b1a4b5626152ba42b2a142a1213031ba21ba32a9b398429893a792a5a195a293829391a2a3924251) = box30316_7_gram12_run0 :=
  box30316_7_gram12_run0_eq

def box30316_7_gram12 : Tree 12 := .close 24 0x21b661b5b265b2a4b1a4b5626152ba42b2a142a1213031ba21ba32a9b398429893a792a5a195a293829391a2a3924251
private theorem box30316_7_gram12_checked : box30316_7_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box30316_7_gram12_run (by decide +kernel)

private def box30316_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram11_right.bind (run row30316Orientation.signs 32 0x631063ba61ba31ba63b9a697a195b1a460a4a0b391a2b062a0b1b2a160a140a14031a0212130312096ba64ba31ba21baba98b398a398439893a7a697a195b265b1a491a4a0b3b593b293a293a073a392b062b03270323210))).map Grid.toRows)
private def box30316_7_gram13_run0 : Option (Grid 12) := box30316_7_gram13_run0Rows.map Grid.ofRows
private theorem box30316_7_gram13_run0_eq : (box30316_7_gram11_right.bind (run row30316Orientation.signs 32 0x631063ba61ba31ba63b9a697a195b1a460a4a0b391a2b062a0b1b2a160a140a14031a0212130312096ba64ba31ba21baba98b398a398439893a7a697a195b265b1a491a4a0b3b593b293a293a073a392b062b03270323210)) = box30316_7_gram13_run0 := by decide +kernel

private def box30316_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram13_run0.bind (run row30316Orientation.signs 12 0x631063ba61ba31ba63b9a697a195b1a460a4a0b391a2b062))).map Grid.toRows)
private def box30316_7_gram13_run32 : Option (Grid 12) := box30316_7_gram13_run32Rows.map Grid.ofRows
private theorem box30316_7_gram13_run32_eq : (box30316_7_gram13_run0.bind (run row30316Orientation.signs 12 0x631063ba61ba31ba63b9a697a195b1a460a4a0b391a2b062)) = box30316_7_gram13_run32 := by decide +kernel

private theorem box30316_7_gram13_run : box30316_7_gram11_right.bind (run row30316Orientation.signs 44 0x631063ba61ba31ba63b9a697a195b1a460a4a0b391a2b062a0b1b2a160a140a14031a0212130312096ba64ba31ba21baba98b398a398439893a7a697a195b265b1a491a4a0b3b593b293a293a073a392b062b03270323210) = box30316_7_gram13_run32 :=
  run_from_eq row30316Orientation.signs 32 12 0x631063ba61ba31ba63b9a697a195b1a460a4a0b391a2b062a0b1b2a160a140a14031a0212130312096ba64ba31ba21baba98b398a398439893a7a697a195b265b1a491a4a0b3b593b293a293a073a392b062b03270323210 box30316_7_gram13_run0_eq (box30316_7_gram13_run32_eq)

def box30316_7_gram13 : Tree 12 := .close 44 0x631063ba61ba31ba63b9a697a195b1a460a4a0b391a2b062a0b1b2a160a140a14031a0212130312096ba64ba31ba21baba98b398a398439893a7a697a195b265b1a491a4a0b3b593b293a293a073a392b062b03270323210
private theorem box30316_7_gram13_checked : box30316_7_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30316_7_gram13_run (by decide +kernel)

def box30316_7_gram11 : Tree 12 := .split 100 0x54ba31ba21bab39893a754a692a5a195b265b1a4b593b293a293729391a2a392321031ba21bab39893a792a5a195b265b1a4b593b293a29391a2a392321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21bab39893a7a195b265b1a4b593b293a29391a2a3923120321031ba21ba93a7a195b265b1a4b593b293a29391a2a392321031ba21ba53a9b39893a7a195b1a4b293a29391a2a392321031baa293b1a2603264a13120321042ba31ba21bab498b39853986397b1a461a4b293a2933210 9 10 (132858424068415) box30316_7_gram12 box30316_7_gram13
private theorem box30316_7_gram11_checked : box30316_7_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box30316_7_gram11_run box30316_7_gram11_left_eq box30316_7_gram11_right_eq box30316_7_gram12_checked box30316_7_gram13_checked

private def box30316_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram10_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_7_gram14_run0 : Option (Grid 12) := box30316_7_gram14_run0Rows.map Grid.ofRows
private theorem box30316_7_gram14_run0_eq : (box30316_7_gram10_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_7_gram14_run0 := by decide +kernel

private theorem box30316_7_gram14_run : box30316_7_gram10_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_7_gram14_run0 :=
  box30316_7_gram14_run0_eq

def box30316_7_gram14 : Tree 12 := .close 1 0xa098
private theorem box30316_7_gram14_checked : box30316_7_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box30316_7_gram14_run (by decide +kernel)

def box30316_7_gram10 : Tree 12 := .split 17 0x31ba21ba93a7a19591a2a392321031ba21ba64b961a993a796a592a5b293a293a392 8 9 (88435219450312) box30316_7_gram11 box30316_7_gram14
private theorem box30316_7_gram10_checked : box30316_7_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box30316_7_gram10_run box30316_7_gram10_left_eq box30316_7_gram10_right_eq box30316_7_gram11_checked box30316_7_gram14_checked

private def box30316_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram9_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_7_gram15_run0 : Option (Grid 12) := box30316_7_gram15_run0Rows.map Grid.ofRows
private theorem box30316_7_gram15_run0_eq : (box30316_7_gram9_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_7_gram15_run0 := by decide +kernel

private theorem box30316_7_gram15_run : box30316_7_gram9_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_7_gram15_run0 :=
  box30316_7_gram15_run0_eq

def box30316_7_gram15 : Tree 12 := .close 1 0xa098
private theorem box30316_7_gram15_checked : box30316_7_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30316_7_gram15_run (by decide +kernel)

def box30316_7_gram9 : Tree 12 := .split 6 0x42b88293321031ba93a7a983 9 10 (146959139332370) box30316_7_gram10 box30316_7_gram15
private theorem box30316_7_gram9_checked : box30316_7_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box30316_7_gram9_run box30316_7_gram9_left_eq box30316_7_gram9_right_eq box30316_7_gram10_checked box30316_7_gram15_checked

def box30316_7_gram7 : Tree 12 := .split 5 0x21bab1a4b19496ba91a4 8 9 (66005680124468) box30316_7_gram8 box30316_7_gram9
private theorem box30316_7_gram7_checked : box30316_7_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_7_gram7_run box30316_7_gram7_left_eq box30316_7_gram7_right_eq box30316_7_gram8_checked box30316_7_gram9_checked

def box30316_7_gram1 : Tree 12 := .split 1 0xb498 9 10 (118757708804460) box30316_7_gram2 box30316_7_gram7
private theorem box30316_7_gram1_checked : box30316_7_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_7_gram1_run box30316_7_gram1_left_eq box30316_7_gram1_right_eq box30316_7_gram2_checked box30316_7_gram7_checked

private def box30316_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram0_right.bind (run row30316Orientation.signs 32 0x81b661b5b165b1949184b593b1a2658293828152b4a18651825121ba91b8b4986185b1a4819485939853b1a2b2a121ba86b961a991b853a8b4989687b1a4b1948194859382939853b1a291a28792a97253ba21a953a85398b2a696a592a5a2958295b185918591848593a983))).map Grid.toRows)
private def box30316_7_gram16_run0 : Option (Grid 12) := box30316_7_gram16_run0Rows.map Grid.ofRows
private theorem box30316_7_gram16_run0_eq : (box30316_7_gram0_right.bind (run row30316Orientation.signs 32 0x81b661b5b165b1949184b593b1a2658293828152b4a18651825121ba91b8b4986185b1a4819485939853b1a2b2a121ba86b961a991b853a8b4989687b1a4b1948194859382939853b1a291a28792a97253ba21a953a85398b2a696a592a5a2958295b185918591848593a983)) = box30316_7_gram16_run0 := by decide +kernel

private def box30316_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_7_gram16_run0.bind (run row30316Orientation.signs 22 0x81b661b5b165b1949184b593b1a2658293828152b4a18651825121ba91b8b4986185b1a4819485939853b1a2))).map Grid.toRows)
private def box30316_7_gram16_run32 : Option (Grid 12) := box30316_7_gram16_run32Rows.map Grid.ofRows
private theorem box30316_7_gram16_run32_eq : (box30316_7_gram16_run0.bind (run row30316Orientation.signs 22 0x81b661b5b165b1949184b593b1a2658293828152b4a18651825121ba91b8b4986185b1a4819485939853b1a2)) = box30316_7_gram16_run32 := by decide +kernel

private theorem box30316_7_gram16_run : box30316_7_gram0_right.bind (run row30316Orientation.signs 54 0x81b661b5b165b1949184b593b1a2658293828152b4a18651825121ba91b8b4986185b1a4819485939853b1a2b2a121ba86b961a991b853a8b4989687b1a4b1948194859382939853b1a291a28792a97253ba21a953a85398b2a696a592a5a2958295b185918591848593a983) = box30316_7_gram16_run32 :=
  run_from_eq row30316Orientation.signs 32 22 0x81b661b5b165b1949184b593b1a2658293828152b4a18651825121ba91b8b4986185b1a4819485939853b1a2b2a121ba86b961a991b853a8b4989687b1a4b1948194859382939853b1a291a28792a97253ba21a953a85398b2a696a592a5a2958295b185918591848593a983 box30316_7_gram16_run0_eq (box30316_7_gram16_run32_eq)

def box30316_7_gram16 : Tree 12 := .close 54 0x81b661b5b165b1949184b593b1a2658293828152b4a18651825121ba91b8b4986185b1a4819485939853b1a2b2a121ba86b961a991b853a8b4989687b1a4b1948194859382939853b1a291a28792a97253ba21a953a85398b2a696a592a5a2958295b185918591848593a983
private theorem box30316_7_gram16_checked : box30316_7_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box30316_7_gram16_run (by decide +kernel)

def box30316_7_gram0 : Tree 12 := .split 23 0x53a885a686b5ba65b265a265a972615265baa3b8b4a885a686b5ba6585ba65ba85a6ba6565ba61a58295ba6565a2 8 9 (110864758776156) box30316_7_gram1 box30316_7_gram16
private theorem box30316_7_gram0_checked : box30316_7_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_7_start = true :=
  Tree.checkToFrom_split_eq box30316_7_gram0_run box30316_7_gram0_left_eq box30316_7_gram0_right_eq box30316_7_gram1_checked box30316_7_gram16_checked

def box30316_7 : CoherenceTree 12 := .box box30316_7_gram0

theorem box30316_7_checked : box30316_7.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30316_7_gram0)
    box30316_7_start_eq box30316_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

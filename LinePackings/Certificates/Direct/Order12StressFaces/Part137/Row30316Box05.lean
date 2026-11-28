module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30316_5_start : Option (Grid 12) := box30316_5_startRows.map Grid.ofRows
private theorem box30316_5_start_eq : (some (angleStart row30316Pattern row30316Cuts (205635062673177, 206004498580110))) = box30316_5_start := by decide +kernel

private def box30316_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_start.bind (run row30316Orientation.signs 22 0xb26565baa3b8b4a8ba65a26565baba6565baba6565ba85a686b5ba6565ba85a686b5ba6565ba85a6ba6565ba))).map Grid.toRows)
private def box30316_5_gram0_run0 : Option (Grid 12) := box30316_5_gram0_run0Rows.map Grid.ofRows
private theorem box30316_5_gram0_run0_eq : (box30316_5_start.bind (run row30316Orientation.signs 22 0xb26565baa3b8b4a8ba65a26565baba6565baba6565ba85a686b5ba6565ba85a686b5ba6565ba85a6ba6565ba)) = box30316_5_gram0_run0 := by decide +kernel

private theorem box30316_5_gram0_run : box30316_5_start.bind (run row30316Orientation.signs 22 0xb26565baa3b8b4a8ba65a26565baba6565baba6565ba85a686b5ba6565ba85a686b5ba6565ba85a6ba6565ba) = box30316_5_gram0_run0 :=
  box30316_5_gram0_run0_eq

private def box30316_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram0_run0 0 0 8 9 (111307719103661) false).map Grid.toRows)
private def box30316_5_gram0_left : Option (Grid 12) := box30316_5_gram0_leftRows.map Grid.ofRows
private theorem box30316_5_gram0_left_eq : splitChild? row30316Orientation.signs box30316_5_gram0_run0 0 0 8 9 (111307719103661) false = box30316_5_gram0_left := by decide +kernel

private def box30316_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram0_run0 0 0 8 9 (111307719103661) true).map Grid.toRows)
private def box30316_5_gram0_right : Option (Grid 12) := box30316_5_gram0_rightRows.map Grid.ofRows
private theorem box30316_5_gram0_right_eq : splitChild? row30316Orientation.signs box30316_5_gram0_run0 0 0 8 9 (111307719103661) true = box30316_5_gram0_right := by decide +kernel

private def box30316_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram0_left.bind (run row30316Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30316_5_gram1_run0 : Option (Grid 12) := box30316_5_gram1_run0Rows.map Grid.ofRows
private theorem box30316_5_gram1_run0_eq : (box30316_5_gram0_left.bind (run row30316Orientation.signs 1 0xb498)) = box30316_5_gram1_run0 := by decide +kernel

private theorem box30316_5_gram1_run : box30316_5_gram0_left.bind (run row30316Orientation.signs 1 0xb498) = box30316_5_gram1_run0 :=
  box30316_5_gram1_run0_eq

private def box30316_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram1_run0 0 0 9 10 (117160269783451) false).map Grid.toRows)
private def box30316_5_gram1_left : Option (Grid 12) := box30316_5_gram1_leftRows.map Grid.ofRows
private theorem box30316_5_gram1_left_eq : splitChild? row30316Orientation.signs box30316_5_gram1_run0 0 0 9 10 (117160269783451) false = box30316_5_gram1_left := by decide +kernel

private def box30316_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram1_run0 0 0 9 10 (117160269783451) true).map Grid.toRows)
private def box30316_5_gram1_right : Option (Grid 12) := box30316_5_gram1_rightRows.map Grid.ofRows
private theorem box30316_5_gram1_right_eq : splitChild? row30316Orientation.signs box30316_5_gram1_run0 0 0 9 10 (117160269783451) true = box30316_5_gram1_right := by decide +kernel

private def box30316_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram1_left.bind (run row30316Orientation.signs 15 0x63a921a9a392a972321031ba21a996a796a592a582a5a295b1a4b19491a2))).map Grid.toRows)
private def box30316_5_gram2_run0 : Option (Grid 12) := box30316_5_gram2_run0Rows.map Grid.ofRows
private theorem box30316_5_gram2_run0_eq : (box30316_5_gram1_left.bind (run row30316Orientation.signs 15 0x63a921a9a392a972321031ba21a996a796a592a582a5a295b1a4b19491a2)) = box30316_5_gram2_run0 := by decide +kernel

private theorem box30316_5_gram2_run : box30316_5_gram1_left.bind (run row30316Orientation.signs 15 0x63a921a9a392a972321031ba21a996a796a592a582a5a295b1a4b19491a2) = box30316_5_gram2_run0 :=
  box30316_5_gram2_run0_eq

private def box30316_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram2_run0 0 0 8 9 (65145636670673) false).map Grid.toRows)
private def box30316_5_gram2_left : Option (Grid 12) := box30316_5_gram2_leftRows.map Grid.ofRows
private theorem box30316_5_gram2_left_eq : splitChild? row30316Orientation.signs box30316_5_gram2_run0 0 0 8 9 (65145636670673) false = box30316_5_gram2_left := by decide +kernel

private def box30316_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram2_run0 0 0 8 9 (65145636670673) true).map Grid.toRows)
private def box30316_5_gram2_right : Option (Grid 12) := box30316_5_gram2_rightRows.map Grid.ofRows
private theorem box30316_5_gram2_right_eq : splitChild? row30316Orientation.signs box30316_5_gram2_run0 0 0 8 9 (65145636670673) true = box30316_5_gram2_right := by decide +kernel

private def box30316_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram2_left.bind (run row30316Orientation.signs 9 0x321031ba32a9a398a983a3923120321093a8))).map Grid.toRows)
private def box30316_5_gram3_run0 : Option (Grid 12) := box30316_5_gram3_run0Rows.map Grid.ofRows
private theorem box30316_5_gram3_run0_eq : (box30316_5_gram2_left.bind (run row30316Orientation.signs 9 0x321031ba32a9a398a983a3923120321093a8)) = box30316_5_gram3_run0 := by decide +kernel

private theorem box30316_5_gram3_run : box30316_5_gram2_left.bind (run row30316Orientation.signs 9 0x321031ba32a9a398a983a3923120321093a8) = box30316_5_gram3_run0 :=
  box30316_5_gram3_run0_eq

def box30316_5_gram3 : Tree 12 := .close 9 0x321031ba32a9a398a983a3923120321093a8
private theorem box30316_5_gram3_checked : box30316_5_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30316_5_gram3_run (by decide +kernel)

private def box30316_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram2_right.bind (run row30316Orientation.signs 6 0x61206032321031bab1a4b498))).map Grid.toRows)
private def box30316_5_gram4_run0 : Option (Grid 12) := box30316_5_gram4_run0Rows.map Grid.ofRows
private theorem box30316_5_gram4_run0_eq : (box30316_5_gram2_right.bind (run row30316Orientation.signs 6 0x61206032321031bab1a4b498)) = box30316_5_gram4_run0 := by decide +kernel

private theorem box30316_5_gram4_run : box30316_5_gram2_right.bind (run row30316Orientation.signs 6 0x61206032321031bab1a4b498) = box30316_5_gram4_run0 :=
  box30316_5_gram4_run0_eq

private def box30316_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram4_run0 0 0 9 10 (82920745896282) false).map Grid.toRows)
private def box30316_5_gram4_left : Option (Grid 12) := box30316_5_gram4_leftRows.map Grid.ofRows
private theorem box30316_5_gram4_left_eq : splitChild? row30316Orientation.signs box30316_5_gram4_run0 0 0 9 10 (82920745896282) false = box30316_5_gram4_left := by decide +kernel

private def box30316_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram4_run0 0 0 9 10 (82920745896282) true).map Grid.toRows)
private def box30316_5_gram4_right : Option (Grid 12) := box30316_5_gram4_rightRows.map Grid.ofRows
private theorem box30316_5_gram4_right_eq : splitChild? row30316Orientation.signs box30316_5_gram4_run0 0 0 9 10 (82920745896282) true = box30316_5_gram4_right := by decide +kernel

private def box30316_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4))).map Grid.toRows)
private def box30316_5_gram5_run0 : Option (Grid 12) := box30316_5_gram5_run0Rows.map Grid.ofRows
private theorem box30316_5_gram5_run0_eq : (box30316_5_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4)) = box30316_5_gram5_run0 := by decide +kernel

private theorem box30316_5_gram5_run : box30316_5_gram4_left.bind (run row30316Orientation.signs 3 0xa19696a591a4) = box30316_5_gram5_run0 :=
  box30316_5_gram5_run0_eq

def box30316_5_gram5 : Tree 12 := .close 3 0xa19696a591a4
private theorem box30316_5_gram5_checked : box30316_5_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_5_gram5_run (by decide +kernel)

private def box30316_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram4_right.bind (run row30316Orientation.signs 32 0xa421213042a932a921a942b831a893a7a19582948194a29391a2a39242a142512130321042ba32a921a942b831a854a793a78194a293829391a2a392b2a12130321075a932a921a993a7a293a392))).map Grid.toRows)
private def box30316_5_gram6_run0 : Option (Grid 12) := box30316_5_gram6_run0Rows.map Grid.ofRows
private theorem box30316_5_gram6_run0_eq : (box30316_5_gram4_right.bind (run row30316Orientation.signs 32 0xa421213042a932a921a942b831a893a7a19582948194a29391a2a39242a142512130321042ba32a921a942b831a854a793a78194a293829391a2a392b2a12130321075a932a921a993a7a293a392)) = box30316_5_gram6_run0 := by decide +kernel

private def box30316_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram6_run0.bind (run row30316Orientation.signs 7 0xa421213042a932a921a942b831a8))).map Grid.toRows)
private def box30316_5_gram6_run32 : Option (Grid 12) := box30316_5_gram6_run32Rows.map Grid.ofRows
private theorem box30316_5_gram6_run32_eq : (box30316_5_gram6_run0.bind (run row30316Orientation.signs 7 0xa421213042a932a921a942b831a8)) = box30316_5_gram6_run32 := by decide +kernel

private theorem box30316_5_gram6_run : box30316_5_gram4_right.bind (run row30316Orientation.signs 39 0xa421213042a932a921a942b831a893a7a19582948194a29391a2a39242a142512130321042ba32a921a942b831a854a793a78194a293829391a2a392b2a12130321075a932a921a993a7a293a392) = box30316_5_gram6_run32 :=
  run_from_eq row30316Orientation.signs 32 7 0xa421213042a932a921a942b831a893a7a19582948194a29391a2a39242a142512130321042ba32a921a942b831a854a793a78194a293829391a2a392b2a12130321075a932a921a993a7a293a392 box30316_5_gram6_run0_eq (box30316_5_gram6_run32_eq)

def box30316_5_gram6 : Tree 12 := .close 39 0xa421213042a932a921a942b831a893a7a19582948194a29391a2a39242a142512130321042ba32a921a942b831a854a793a78194a293829391a2a392b2a12130321075a932a921a993a7a293a392
private theorem box30316_5_gram6_checked : box30316_5_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_5_gram6_run (by decide +kernel)

def box30316_5_gram4 : Tree 12 := .split 6 0x61206032321031bab1a4b498 9 10 (82920745896282) box30316_5_gram5 box30316_5_gram6
private theorem box30316_5_gram4_checked : box30316_5_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30316_5_gram4_run box30316_5_gram4_left_eq box30316_5_gram4_right_eq box30316_5_gram5_checked box30316_5_gram6_checked

def box30316_5_gram2 : Tree 12 := .split 15 0x63a921a9a392a972321031ba21a996a796a592a582a5a295b1a4b19491a2 8 9 (65145636670673) box30316_5_gram3 box30316_5_gram4
private theorem box30316_5_gram2_checked : box30316_5_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30316_5_gram2_run box30316_5_gram2_left_eq box30316_5_gram2_right_eq box30316_5_gram3_checked box30316_5_gram4_checked

private def box30316_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram1_right.bind (run row30316Orientation.signs 5 0x21bab1a4b19496ba91a4))).map Grid.toRows)
private def box30316_5_gram7_run0 : Option (Grid 12) := box30316_5_gram7_run0Rows.map Grid.ofRows
private theorem box30316_5_gram7_run0_eq : (box30316_5_gram1_right.bind (run row30316Orientation.signs 5 0x21bab1a4b19496ba91a4)) = box30316_5_gram7_run0 := by decide +kernel

private theorem box30316_5_gram7_run : box30316_5_gram1_right.bind (run row30316Orientation.signs 5 0x21bab1a4b19496ba91a4) = box30316_5_gram7_run0 :=
  box30316_5_gram7_run0_eq

private def box30316_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram7_run0 0 0 8 9 (65145636670673) false).map Grid.toRows)
private def box30316_5_gram7_left : Option (Grid 12) := box30316_5_gram7_leftRows.map Grid.ofRows
private theorem box30316_5_gram7_left_eq : splitChild? row30316Orientation.signs box30316_5_gram7_run0 0 0 8 9 (65145636670673) false = box30316_5_gram7_left := by decide +kernel

private def box30316_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram7_run0 0 0 8 9 (65145636670673) true).map Grid.toRows)
private def box30316_5_gram7_right : Option (Grid 12) := box30316_5_gram7_rightRows.map Grid.ofRows
private theorem box30316_5_gram7_right_eq : splitChild? row30316Orientation.signs box30316_5_gram7_run0 0 0 8 9 (65145636670673) true = box30316_5_gram7_right := by decide +kernel

private def box30316_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram7_left.bind (run row30316Orientation.signs 9 0xb49898b4b49898b4b49898b4b49898b4b498))).map Grid.toRows)
private def box30316_5_gram8_run0 : Option (Grid 12) := box30316_5_gram8_run0Rows.map Grid.ofRows
private theorem box30316_5_gram8_run0_eq : (box30316_5_gram7_left.bind (run row30316Orientation.signs 9 0xb49898b4b49898b4b49898b4b49898b4b498)) = box30316_5_gram8_run0 := by decide +kernel

private theorem box30316_5_gram8_run : box30316_5_gram7_left.bind (run row30316Orientation.signs 9 0xb49898b4b49898b4b49898b4b49898b4b498) = box30316_5_gram8_run0 :=
  box30316_5_gram8_run0_eq

def box30316_5_gram8 : Tree 12 := .close 9 0xb49898b4b49898b4b49898b4b49898b4b498
private theorem box30316_5_gram8_checked : box30316_5_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30316_5_gram8_run (by decide +kernel)

private def box30316_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram7_right.bind (run row30316Orientation.signs 9 0xb194b293321031bab498a39893a78295a983))).map Grid.toRows)
private def box30316_5_gram9_run0 : Option (Grid 12) := box30316_5_gram9_run0Rows.map Grid.ofRows
private theorem box30316_5_gram9_run0_eq : (box30316_5_gram7_right.bind (run row30316Orientation.signs 9 0xb194b293321031bab498a39893a78295a983)) = box30316_5_gram9_run0 := by decide +kernel

private theorem box30316_5_gram9_run : box30316_5_gram7_right.bind (run row30316Orientation.signs 9 0xb194b293321031bab498a39893a78295a983) = box30316_5_gram9_run0 :=
  box30316_5_gram9_run0_eq

private def box30316_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram9_run0 0 0 9 10 (147586082808187) false).map Grid.toRows)
private def box30316_5_gram9_left : Option (Grid 12) := box30316_5_gram9_leftRows.map Grid.ofRows
private theorem box30316_5_gram9_left_eq : splitChild? row30316Orientation.signs box30316_5_gram9_run0 0 0 9 10 (147586082808187) false = box30316_5_gram9_left := by decide +kernel

private def box30316_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram9_run0 0 0 9 10 (147586082808187) true).map Grid.toRows)
private def box30316_5_gram9_right : Option (Grid 12) := box30316_5_gram9_rightRows.map Grid.ofRows
private theorem box30316_5_gram9_right_eq : splitChild? row30316Orientation.signs box30316_5_gram9_run0 0 0 9 10 (147586082808187) true = box30316_5_gram9_right := by decide +kernel

private def box30316_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram9_left.bind (run row30316Orientation.signs 6 0x53a7b2a121ba75a993a7a295))).map Grid.toRows)
private def box30316_5_gram10_run0 : Option (Grid 12) := box30316_5_gram10_run0Rows.map Grid.ofRows
private theorem box30316_5_gram10_run0_eq : (box30316_5_gram9_left.bind (run row30316Orientation.signs 6 0x53a7b2a121ba75a993a7a295)) = box30316_5_gram10_run0 := by decide +kernel

private theorem box30316_5_gram10_run : box30316_5_gram9_left.bind (run row30316Orientation.signs 6 0x53a7b2a121ba75a993a7a295) = box30316_5_gram10_run0 :=
  box30316_5_gram10_run0_eq

private def box30316_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram10_run0 0 0 8 9 (88226677887167) false).map Grid.toRows)
private def box30316_5_gram10_left : Option (Grid 12) := box30316_5_gram10_leftRows.map Grid.ofRows
private theorem box30316_5_gram10_left_eq : splitChild? row30316Orientation.signs box30316_5_gram10_run0 0 0 8 9 (88226677887167) false = box30316_5_gram10_left := by decide +kernel

private def box30316_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram10_run0 0 0 8 9 (88226677887167) true).map Grid.toRows)
private def box30316_5_gram10_right : Option (Grid 12) := box30316_5_gram10_rightRows.map Grid.ofRows
private theorem box30316_5_gram10_right_eq : splitChild? row30316Orientation.signs box30316_5_gram10_run0 0 0 8 9 (88226677887167) true = box30316_5_gram10_right := by decide +kernel

private def box30316_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram10_left.bind (run row30316Orientation.signs 7 0x21bab1a2b1a442b8b49853988293))).map Grid.toRows)
private def box30316_5_gram11_run0 : Option (Grid 12) := box30316_5_gram11_run0Rows.map Grid.ofRows
private theorem box30316_5_gram11_run0_eq : (box30316_5_gram10_left.bind (run row30316Orientation.signs 7 0x21bab1a2b1a442b8b49853988293)) = box30316_5_gram11_run0 := by decide +kernel

private theorem box30316_5_gram11_run : box30316_5_gram10_left.bind (run row30316Orientation.signs 7 0x21bab1a2b1a442b8b49853988293) = box30316_5_gram11_run0 :=
  box30316_5_gram11_run0_eq

private def box30316_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram11_run0 0 0 9 10 (132373176295819) false).map Grid.toRows)
private def box30316_5_gram11_left : Option (Grid 12) := box30316_5_gram11_leftRows.map Grid.ofRows
private theorem box30316_5_gram11_left_eq : splitChild? row30316Orientation.signs box30316_5_gram11_run0 0 0 9 10 (132373176295819) false = box30316_5_gram11_left := by decide +kernel

private def box30316_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_5_gram11_run0 0 0 9 10 (132373176295819) true).map Grid.toRows)
private def box30316_5_gram11_right : Option (Grid 12) := box30316_5_gram11_rightRows.map Grid.ofRows
private theorem box30316_5_gram11_right_eq : splitChild? row30316Orientation.signs box30316_5_gram11_run0 0 0 9 10 (132373176295819) true = box30316_5_gram11_right := by decide +kernel

private def box30316_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram11_left.bind (run row30316Orientation.signs 32 0xa14242a1a2414231a42121303120321032a921a94398429893a731b592a5a1958294b593a2938293b1a291a2a3924392b2a142a1425121303120321042ba31ba32a921a9b39854a793a753a792a5a195b1a4a29391a2a392321031ba75a954a932a921a992a5a295a19591a2))).map Grid.toRows)
private def box30316_5_gram12_run0 : Option (Grid 12) := box30316_5_gram12_run0Rows.map Grid.ofRows
private theorem box30316_5_gram12_run0_eq : (box30316_5_gram11_left.bind (run row30316Orientation.signs 32 0xa14242a1a2414231a42121303120321032a921a94398429893a731b592a5a1958294b593a2938293b1a291a2a3924392b2a142a1425121303120321042ba31ba32a921a9b39854a793a753a792a5a195b1a4a29391a2a392321031ba75a954a932a921a992a5a295a19591a2)) = box30316_5_gram12_run0 := by decide +kernel

private def box30316_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram12_run0.bind (run row30316Orientation.signs 22 0xa14242a1a2414231a42121303120321032a921a94398429893a731b592a5a1958294b593a2938293b1a291a2))).map Grid.toRows)
private def box30316_5_gram12_run32 : Option (Grid 12) := box30316_5_gram12_run32Rows.map Grid.ofRows
private theorem box30316_5_gram12_run32_eq : (box30316_5_gram12_run0.bind (run row30316Orientation.signs 22 0xa14242a1a2414231a42121303120321032a921a94398429893a731b592a5a1958294b593a2938293b1a291a2)) = box30316_5_gram12_run32 := by decide +kernel

private theorem box30316_5_gram12_run : box30316_5_gram11_left.bind (run row30316Orientation.signs 54 0xa14242a1a2414231a42121303120321032a921a94398429893a731b592a5a1958294b593a2938293b1a291a2a3924392b2a142a1425121303120321042ba31ba32a921a9b39854a793a753a792a5a195b1a4a29391a2a392321031ba75a954a932a921a992a5a295a19591a2) = box30316_5_gram12_run32 :=
  run_from_eq row30316Orientation.signs 32 22 0xa14242a1a2414231a42121303120321032a921a94398429893a731b592a5a1958294b593a2938293b1a291a2a3924392b2a142a1425121303120321042ba31ba32a921a9b39854a793a753a792a5a195b1a4a29391a2a392321031ba75a954a932a921a992a5a295a19591a2 box30316_5_gram12_run0_eq (box30316_5_gram12_run32_eq)

def box30316_5_gram12 : Tree 12 := .close 54 0xa14242a1a2414231a42121303120321032a921a94398429893a731b592a5a1958294b593a2938293b1a291a2a3924392b2a142a1425121303120321042ba31ba32a921a9b39854a793a753a792a5a195b1a4a29391a2a392321031ba75a954a932a921a992a5a295a19591a2
private theorem box30316_5_gram12_checked : box30316_5_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box30316_5_gram12_run (by decide +kernel)

private def box30316_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram11_right.bind (run row30316Orientation.signs 32 0x654265b164a142a1b56154612130612064ba61ba31baa697b1a6a195b1a491a26152603264a142512130321096ba54ba63ba42ba61ba31ba21ba54a9ba98b398a39893a7a69761a5a395a19591a4))).map Grid.toRows)
private def box30316_5_gram13_run0 : Option (Grid 12) := box30316_5_gram13_run0Rows.map Grid.ofRows
private theorem box30316_5_gram13_run0_eq : (box30316_5_gram11_right.bind (run row30316Orientation.signs 32 0x654265b164a142a1b56154612130612064ba61ba31baa697b1a6a195b1a491a26152603264a142512130321096ba54ba63ba42ba61ba31ba21ba54a9ba98b398a39893a7a69761a5a395a19591a4)) = box30316_5_gram13_run0 := by decide +kernel

private def box30316_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram13_run0.bind (run row30316Orientation.signs 7 0x654265b164a142a1b56154612130))).map Grid.toRows)
private def box30316_5_gram13_run32 : Option (Grid 12) := box30316_5_gram13_run32Rows.map Grid.ofRows
private theorem box30316_5_gram13_run32_eq : (box30316_5_gram13_run0.bind (run row30316Orientation.signs 7 0x654265b164a142a1b56154612130)) = box30316_5_gram13_run32 := by decide +kernel

private theorem box30316_5_gram13_run : box30316_5_gram11_right.bind (run row30316Orientation.signs 39 0x654265b164a142a1b56154612130612064ba61ba31baa697b1a6a195b1a491a26152603264a142512130321096ba54ba63ba42ba61ba31ba21ba54a9ba98b398a39893a7a69761a5a395a19591a4) = box30316_5_gram13_run32 :=
  run_from_eq row30316Orientation.signs 32 7 0x654265b164a142a1b56154612130612064ba61ba31baa697b1a6a195b1a491a26152603264a142512130321096ba54ba63ba42ba61ba31ba21ba54a9ba98b398a39893a7a69761a5a395a19591a4 box30316_5_gram13_run0_eq (box30316_5_gram13_run32_eq)

def box30316_5_gram13 : Tree 12 := .close 39 0x654265b164a142a1b56154612130612064ba61ba31baa697b1a6a195b1a491a26152603264a142512130321096ba54ba63ba42ba61ba31ba21ba54a9ba98b398a39893a7a69761a5a395a19591a4
private theorem box30316_5_gram13_checked : box30316_5_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box30316_5_gram13_run (by decide +kernel)

def box30316_5_gram11 : Tree 12 := .split 7 0x21bab1a2b1a442b8b49853988293 9 10 (132373176295819) box30316_5_gram12 box30316_5_gram13
private theorem box30316_5_gram11_checked : box30316_5_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box30316_5_gram11_run box30316_5_gram11_left_eq box30316_5_gram11_right_eq box30316_5_gram12_checked box30316_5_gram13_checked

private def box30316_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram10_right.bind (run row30316Orientation.signs 30 0x61303120631063ba61ba31ba21baa697968763b5b265b1a487a3b593b1a2615261326032b2a13120321065ba63ba31ba21baba98b498b398a3985398))).map Grid.toRows)
private def box30316_5_gram14_run0 : Option (Grid 12) := box30316_5_gram14_run0Rows.map Grid.ofRows
private theorem box30316_5_gram14_run0_eq : (box30316_5_gram10_right.bind (run row30316Orientation.signs 30 0x61303120631063ba61ba31ba21baa697968763b5b265b1a487a3b593b1a2615261326032b2a13120321065ba63ba31ba21baba98b498b398a3985398)) = box30316_5_gram14_run0 := by decide +kernel

private theorem box30316_5_gram14_run : box30316_5_gram10_right.bind (run row30316Orientation.signs 30 0x61303120631063ba61ba31ba21baa697968763b5b265b1a487a3b593b1a2615261326032b2a13120321065ba63ba31ba21baba98b498b398a3985398) = box30316_5_gram14_run0 :=
  box30316_5_gram14_run0_eq

def box30316_5_gram14 : Tree 12 := .close 30 0x61303120631063ba61ba31ba21baa697968763b5b265b1a487a3b593b1a2615261326032b2a13120321065ba63ba31ba21baba98b498b398a3985398
private theorem box30316_5_gram14_checked : box30316_5_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30316_5_gram14_run (by decide +kernel)

def box30316_5_gram10 : Tree 12 := .split 6 0x53a7b2a121ba75a993a7a295 8 9 (88226677887167) box30316_5_gram11 box30316_5_gram14
private theorem box30316_5_gram10_checked : box30316_5_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box30316_5_gram10_run box30316_5_gram10_left_eq box30316_5_gram10_right_eq box30316_5_gram11_checked box30316_5_gram14_checked

private def box30316_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram9_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_5_gram15_run0 : Option (Grid 12) := box30316_5_gram15_run0Rows.map Grid.ofRows
private theorem box30316_5_gram15_run0_eq : (box30316_5_gram9_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_5_gram15_run0 := by decide +kernel

private theorem box30316_5_gram15_run : box30316_5_gram9_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_5_gram15_run0 :=
  box30316_5_gram15_run0_eq

def box30316_5_gram15 : Tree 12 := .close 1 0xa098
private theorem box30316_5_gram15_checked : box30316_5_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box30316_5_gram15_run (by decide +kernel)

def box30316_5_gram9 : Tree 12 := .split 9 0xb194b293321031bab498a39893a78295a983 9 10 (147586082808187) box30316_5_gram10 box30316_5_gram15
private theorem box30316_5_gram9_checked : box30316_5_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box30316_5_gram9_run box30316_5_gram9_left_eq box30316_5_gram9_right_eq box30316_5_gram10_checked box30316_5_gram15_checked

def box30316_5_gram7 : Tree 12 := .split 5 0x21bab1a4b19496ba91a4 8 9 (65145636670673) box30316_5_gram8 box30316_5_gram9
private theorem box30316_5_gram7_checked : box30316_5_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_5_gram7_run box30316_5_gram7_left_eq box30316_5_gram7_right_eq box30316_5_gram8_checked box30316_5_gram9_checked

def box30316_5_gram1 : Tree 12 := .split 1 0xb498 9 10 (117160269783451) box30316_5_gram2 box30316_5_gram7
private theorem box30316_5_gram1_checked : box30316_5_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_5_gram1_run box30316_5_gram1_left_eq box30316_5_gram1_right_eq box30316_5_gram2_checked box30316_5_gram7_checked

private def box30316_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram0_right.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba31b5b1a4a293b2a1321031a8b498b18581948593985391a221a953a7a387b1a4b19491a28792a97221a942b87598539872a696a592a5a295829591848293a983))).map Grid.toRows)
private def box30316_5_gram16_run0 : Option (Grid 12) := box30316_5_gram16_run0Rows.map Grid.ofRows
private theorem box30316_5_gram16_run0_eq : (box30316_5_gram0_right.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba31b5b1a4a293b2a1321031a8b498b18581948593985391a221a953a7a387b1a4b19491a28792a97221a942b87598539872a696a592a5a295829591848293a983)) = box30316_5_gram16_run0 := by decide +kernel

private def box30316_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram16_run0.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba))).map Grid.toRows)
private def box30316_5_gram16_run32 : Option (Grid 12) := box30316_5_gram16_run32Rows.map Grid.ofRows
private theorem box30316_5_gram16_run32_eq : (box30316_5_gram16_run0.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba)) = box30316_5_gram16_run32 := by decide +kernel

private def box30316_5_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram16_run32.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194))).map Grid.toRows)
private def box30316_5_gram16_run64 : Option (Grid 12) := box30316_5_gram16_run64Rows.map Grid.ofRows
private theorem box30316_5_gram16_run64_eq : (box30316_5_gram16_run32.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194)) = box30316_5_gram16_run64 := by decide +kernel

private def box30316_5_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram16_run64.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba))).map Grid.toRows)
private def box30316_5_gram16_run96 : Option (Grid 12) := box30316_5_gram16_run96Rows.map Grid.ofRows
private theorem box30316_5_gram16_run96_eq : (box30316_5_gram16_run64.bind (run row30316Orientation.signs 32 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba)) = box30316_5_gram16_run96 := by decide +kernel

private def box30316_5_gram16_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_5_gram16_run96.bind (run row30316Orientation.signs 1 0xb165))).map Grid.toRows)
private def box30316_5_gram16_run128 : Option (Grid 12) := box30316_5_gram16_run128Rows.map Grid.ofRows
private theorem box30316_5_gram16_run128_eq : (box30316_5_gram16_run96.bind (run row30316Orientation.signs 1 0xb165)) = box30316_5_gram16_run128 := by decide +kernel

private theorem box30316_5_gram16_run : box30316_5_gram0_right.bind (run row30316Orientation.signs 129 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba31b5b1a4a293b2a1321031a8b498b18581948593985391a221a953a7a387b1a4b19491a28792a97221a942b87598539872a696a592a5a295829591848293a983) = box30316_5_gram16_run128 :=
  run_from_eq row30316Orientation.signs 32 97 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba31b5b1a4a293b2a1321031a8b498b18581948593985391a221a953a7a387b1a4b19491a28792a97221a942b87598539872a696a592a5a295829591848293a983 box30316_5_gram16_run0_eq (run_from_eq row30316Orientation.signs 32 65 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba box30316_5_gram16_run32_eq (run_from_eq row30316Orientation.signs 32 33 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194 box30316_5_gram16_run64_eq (run_from_eq row30316Orientation.signs 32 1 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba box30316_5_gram16_run96_eq (box30316_5_gram16_run128_eq))))

def box30316_5_gram16 : Tree 12 := .close 129 0xb165b1949184b59365829382815286b1b4a1865182512130612065ba21ba91b853a831a8539885a66185b265b1a482948194b1a2b2a1ba81865142512130612086ba65ba54ba42ba61ba21ba61a991b831a8b265a265b1a48194a2938293b1a261326032b4a1b2a1ba815481321065ba21ba63a991b831a89687b265a265b1a48194a293b1a291a2a972b4a1b2a1ba81321065ba21ba31a831b5b1a48194a293b1a291a2a972b4a1b2a1ba81321021ba31a88194a293b1a291a2a972b2a1321021ba31b5b1a4a293b2a1321031a8b498b18581948593985391a221a953a7a387b1a4b19491a28792a97221a942b87598539872a696a592a5a295829591848293a983
private theorem box30316_5_gram16_checked : box30316_5_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box30316_5_gram16_run (by decide +kernel)

def box30316_5_gram0 : Tree 12 := .split 22 0xb26565baa3b8b4a8ba65a26565baba6565baba6565ba85a686b5ba6565ba85a686b5ba6565ba85a6ba6565ba 8 9 (111307719103661) box30316_5_gram1 box30316_5_gram16
private theorem box30316_5_gram0_checked : box30316_5_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_5_start = true :=
  Tree.checkToFrom_split_eq box30316_5_gram0_run box30316_5_gram0_left_eq box30316_5_gram0_right_eq box30316_5_gram1_checked box30316_5_gram16_checked

def box30316_5 : CoherenceTree 12 := .box box30316_5_gram0

theorem box30316_5_checked : box30316_5.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30316_5_gram0)
    box30316_5_start_eq box30316_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

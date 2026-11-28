module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12270 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12270_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12270Pattern row12270Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12270_14_start : Option (Grid 12) := box12270_14_startRows.map Grid.ofRows
private theorem box12270_14_start_eq : (some (angleStart row12270Pattern row12270Cuts (209329421742506, 209698857649439))) = box12270_14_start := by decide +kernel

private def box12270_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_start.bind (run row12270Orientation.signs 10 0x2130321091a4a194213091a4a19497b691a4b052))).map Grid.toRows)
private def box12270_14_gram0_run0 : Option (Grid 12) := box12270_14_gram0_run0Rows.map Grid.ofRows
private theorem box12270_14_gram0_run0_eq : (box12270_14_start.bind (run row12270Orientation.signs 10 0x2130321091a4a194213091a4a19497b691a4b052)) = box12270_14_gram0_run0 := by decide +kernel

private theorem box12270_14_gram0_run : box12270_14_start.bind (run row12270Orientation.signs 10 0x2130321091a4a194213091a4a19497b691a4b052) = box12270_14_gram0_run0 :=
  box12270_14_gram0_run0_eq

private def box12270_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram0_run0 0 0 3 9 (112090368393917) false).map Grid.toRows)
private def box12270_14_gram0_left : Option (Grid 12) := box12270_14_gram0_leftRows.map Grid.ofRows
private theorem box12270_14_gram0_left_eq : splitChild? row12270Orientation.signs box12270_14_gram0_run0 0 0 3 9 (112090368393917) false = box12270_14_gram0_left := by decide +kernel

private def box12270_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram0_run0 0 0 3 9 (112090368393917) true).map Grid.toRows)
private def box12270_14_gram0_right : Option (Grid 12) := box12270_14_gram0_rightRows.map Grid.ofRows
private theorem box12270_14_gram0_right_eq : splitChild? row12270Orientation.signs box12270_14_gram0_run0 0 0 3 9 (112090368393917) true = box12270_14_gram0_right := by decide +kernel

private theorem box12270_14_gram1_run : box12270_14_gram0_left.bind (run row12270Orientation.signs 0 0x0) = box12270_14_gram0_left :=
  run_from_zero row12270Orientation.signs 0 box12270_14_gram0_left

private def box12270_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram0_left 0 0 7 9 (-133844419259797) false).map Grid.toRows)
private def box12270_14_gram1_left : Option (Grid 12) := box12270_14_gram1_leftRows.map Grid.ofRows
private theorem box12270_14_gram1_left_eq : splitChild? row12270Orientation.signs box12270_14_gram0_left 0 0 7 9 (-133844419259797) false = box12270_14_gram1_left := by decide +kernel

private def box12270_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram0_left 0 0 7 9 (-133844419259797) true).map Grid.toRows)
private def box12270_14_gram1_right : Option (Grid 12) := box12270_14_gram1_rightRows.map Grid.ofRows
private theorem box12270_14_gram1_right_eq : splitChild? row12270Orientation.signs box12270_14_gram0_left 0 0 7 9 (-133844419259797) true = box12270_14_gram1_right := by decide +kernel

private def box12270_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram1_left.bind (run row12270Orientation.signs 3 0x91a4a1949173))).map Grid.toRows)
private def box12270_14_gram2_run0 : Option (Grid 12) := box12270_14_gram2_run0Rows.map Grid.ofRows
private theorem box12270_14_gram2_run0_eq : (box12270_14_gram1_left.bind (run row12270Orientation.signs 3 0x91a4a1949173)) = box12270_14_gram2_run0 := by decide +kernel

private theorem box12270_14_gram2_run : box12270_14_gram1_left.bind (run row12270Orientation.signs 3 0x91a4a1949173) = box12270_14_gram2_run0 :=
  box12270_14_gram2_run0_eq

private def box12270_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram2_run0 0 0 3 9 (69881662560329) false).map Grid.toRows)
private def box12270_14_gram2_left : Option (Grid 12) := box12270_14_gram2_leftRows.map Grid.ofRows
private theorem box12270_14_gram2_left_eq : splitChild? row12270Orientation.signs box12270_14_gram2_run0 0 0 3 9 (69881662560329) false = box12270_14_gram2_left := by decide +kernel

private def box12270_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram2_run0 0 0 3 9 (69881662560329) true).map Grid.toRows)
private def box12270_14_gram2_right : Option (Grid 12) := box12270_14_gram2_rightRows.map Grid.ofRows
private theorem box12270_14_gram2_right_eq : splitChild? row12270Orientation.signs box12270_14_gram2_run0 0 0 3 9 (69881662560329) true = box12270_14_gram2_right := by decide +kernel

private def box12270_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram2_left.bind (run row12270Orientation.signs 32 0xb130b1a7b096907660b4a194b064b4a37093b183b873b1739173b073914390434031431043a9b3a7b39793a4a39497a381a340314310a39440314310403143104031431040314310403143a9709343919031))).map Grid.toRows)
private def box12270_14_gram3_run0 : Option (Grid 12) := box12270_14_gram3_run0Rows.map Grid.ofRows
private theorem box12270_14_gram3_run0_eq : (box12270_14_gram2_left.bind (run row12270Orientation.signs 32 0xb130b1a7b096907660b4a194b064b4a37093b183b873b1739173b073914390434031431043a9b3a7b39793a4a39497a381a340314310a39440314310403143104031431040314310403143a9709343919031)) = box12270_14_gram3_run0 := by decide +kernel

private def box12270_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram3_run0.bind (run row12270Orientation.signs 9 0xb130b1a7b096907660b4a194b064b4a37093))).map Grid.toRows)
private def box12270_14_gram3_run32 : Option (Grid 12) := box12270_14_gram3_run32Rows.map Grid.ofRows
private theorem box12270_14_gram3_run32_eq : (box12270_14_gram3_run0.bind (run row12270Orientation.signs 9 0xb130b1a7b096907660b4a194b064b4a37093)) = box12270_14_gram3_run32 := by decide +kernel

private theorem box12270_14_gram3_run : box12270_14_gram2_left.bind (run row12270Orientation.signs 41 0xb130b1a7b096907660b4a194b064b4a37093b183b873b1739173b073914390434031431043a9b3a7b39793a4a39497a381a340314310a39440314310403143104031431040314310403143a9709343919031) = box12270_14_gram3_run32 :=
  run_from_eq row12270Orientation.signs 32 9 0xb130b1a7b096907660b4a194b064b4a37093b183b873b1739173b073914390434031431043a9b3a7b39793a4a39497a381a340314310a39440314310403143104031431040314310403143a9709343919031 box12270_14_gram3_run0_eq (box12270_14_gram3_run32_eq)

def box12270_14_gram3 : Tree 12 := .close 41 0xb130b1a7b096907660b4a194b064b4a37093b183b873b1739173b073914390434031431043a9b3a7b39793a4a39497a381a340314310a39440314310403143104031431040314310403143a9709343919031
private theorem box12270_14_gram3_checked : box12270_14_gram3.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box12270_14_gram3_run (by decide +kernel)

private def box12270_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram2_right.bind (run row12270Orientation.signs 1 0x9073))).map Grid.toRows)
private def box12270_14_gram4_run0 : Option (Grid 12) := box12270_14_gram4_run0Rows.map Grid.ofRows
private theorem box12270_14_gram4_run0_eq : (box12270_14_gram2_right.bind (run row12270Orientation.signs 1 0x9073)) = box12270_14_gram4_run0 := by decide +kernel

private theorem box12270_14_gram4_run : box12270_14_gram2_right.bind (run row12270Orientation.signs 1 0x9073) = box12270_14_gram4_run0 :=
  box12270_14_gram4_run0_eq

def box12270_14_gram4 : Tree 12 := .close 1 0x9073
private theorem box12270_14_gram4_checked : box12270_14_gram4.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box12270_14_gram4_run (by decide +kernel)

def box12270_14_gram2 : Tree 12 := .split 3 0x91a4a1949173 3 9 (69881662560329) box12270_14_gram3 box12270_14_gram4
private theorem box12270_14_gram2_checked : box12270_14_gram2.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12270_14_gram2_run box12270_14_gram2_left_eq box12270_14_gram2_right_eq box12270_14_gram3_checked box12270_14_gram4_checked

private def box12270_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram1_right.bind (run row12270Orientation.signs 8 0xb1a4617461a9a697b497a19461949174))).map Grid.toRows)
private def box12270_14_gram5_run0 : Option (Grid 12) := box12270_14_gram5_run0Rows.map Grid.ofRows
private theorem box12270_14_gram5_run0_eq : (box12270_14_gram1_right.bind (run row12270Orientation.signs 8 0xb1a4617461a9a697b497a19461949174)) = box12270_14_gram5_run0 := by decide +kernel

private theorem box12270_14_gram5_run : box12270_14_gram1_right.bind (run row12270Orientation.signs 8 0xb1a4617461a9a697b497a19461949174) = box12270_14_gram5_run0 :=
  box12270_14_gram5_run0_eq

private def box12270_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram5_run0 0 0 3 9 (70983370173759) false).map Grid.toRows)
private def box12270_14_gram5_left : Option (Grid 12) := box12270_14_gram5_leftRows.map Grid.ofRows
private theorem box12270_14_gram5_left_eq : splitChild? row12270Orientation.signs box12270_14_gram5_run0 0 0 3 9 (70983370173759) false = box12270_14_gram5_left := by decide +kernel

private def box12270_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram5_run0 0 0 3 9 (70983370173759) true).map Grid.toRows)
private def box12270_14_gram5_right : Option (Grid 12) := box12270_14_gram5_rightRows.map Grid.ofRows
private theorem box12270_14_gram5_right_eq : splitChild? row12270Orientation.signs box12270_14_gram5_run0 0 0 3 9 (70983370173759) true = box12270_14_gram5_right := by decide +kernel

private def box12270_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram5_left.bind (run row12270Orientation.signs 8 0x403143104031431040314310403143a9))).map Grid.toRows)
private def box12270_14_gram6_run0 : Option (Grid 12) := box12270_14_gram6_run0Rows.map Grid.ofRows
private theorem box12270_14_gram6_run0_eq : (box12270_14_gram5_left.bind (run row12270Orientation.signs 8 0x403143104031431040314310403143a9)) = box12270_14_gram6_run0 := by decide +kernel

private theorem box12270_14_gram6_run : box12270_14_gram5_left.bind (run row12270Orientation.signs 8 0x403143104031431040314310403143a9) = box12270_14_gram6_run0 :=
  box12270_14_gram6_run0_eq

private def box12270_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram6_run0 0 0 7 9 (-95917200064976) false).map Grid.toRows)
private def box12270_14_gram6_left : Option (Grid 12) := box12270_14_gram6_leftRows.map Grid.ofRows
private theorem box12270_14_gram6_left_eq : splitChild? row12270Orientation.signs box12270_14_gram6_run0 0 0 7 9 (-95917200064976) false = box12270_14_gram6_left := by decide +kernel

private def box12270_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram6_run0 0 0 7 9 (-95917200064976) true).map Grid.toRows)
private def box12270_14_gram6_right : Option (Grid 12) := box12270_14_gram6_rightRows.map Grid.ofRows
private theorem box12270_14_gram6_right_eq : splitChild? row12270Orientation.signs box12270_14_gram6_run0 0 0 7 9 (-95917200064976) true = box12270_14_gram6_right := by decide +kernel

private def box12270_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram6_left.bind (run row12270Orientation.signs 8 0x7094907370439031431074a940314310))).map Grid.toRows)
private def box12270_14_gram7_run0 : Option (Grid 12) := box12270_14_gram7_run0Rows.map Grid.ofRows
private theorem box12270_14_gram7_run0_eq : (box12270_14_gram6_left.bind (run row12270Orientation.signs 8 0x7094907370439031431074a940314310)) = box12270_14_gram7_run0 := by decide +kernel

private theorem box12270_14_gram7_run : box12270_14_gram6_left.bind (run row12270Orientation.signs 8 0x7094907370439031431074a940314310) = box12270_14_gram7_run0 :=
  box12270_14_gram7_run0_eq

def box12270_14_gram7 : Tree 12 := .close 8 0x7094907370439031431074a940314310
private theorem box12270_14_gram7_checked : box12270_14_gram7.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box12270_14_gram7_run (by decide +kernel)

private def box12270_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram6_right.bind (run row12270Orientation.signs 18 0x70646083706363b974a964a963b7b3a7a69797b6a3947093b391903140314310b697b197))).map Grid.toRows)
private def box12270_14_gram8_run0 : Option (Grid 12) := box12270_14_gram8_run0Rows.map Grid.ofRows
private theorem box12270_14_gram8_run0_eq : (box12270_14_gram6_right.bind (run row12270Orientation.signs 18 0x70646083706363b974a964a963b7b3a7a69797b6a3947093b391903140314310b697b197)) = box12270_14_gram8_run0 := by decide +kernel

private theorem box12270_14_gram8_run : box12270_14_gram6_right.bind (run row12270Orientation.signs 18 0x70646083706363b974a964a963b7b3a7a69797b6a3947093b391903140314310b697b197) = box12270_14_gram8_run0 :=
  box12270_14_gram8_run0_eq

def box12270_14_gram8 : Tree 12 := .close 18 0x70646083706363b974a964a963b7b3a7a69797b6a3947093b391903140314310b697b197
private theorem box12270_14_gram8_checked : box12270_14_gram8.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box12270_14_gram8_run (by decide +kernel)

def box12270_14_gram6 : Tree 12 := .split 8 0x403143104031431040314310403143a9 7 9 (-95917200064976) box12270_14_gram7 box12270_14_gram8
private theorem box12270_14_gram6_checked : box12270_14_gram6.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box12270_14_gram6_run box12270_14_gram6_left_eq box12270_14_gram6_right_eq box12270_14_gram7_checked box12270_14_gram8_checked

private def box12270_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram5_right.bind (run row12270Orientation.signs 10 0x6073637140316120607363716120709343919031))).map Grid.toRows)
private def box12270_14_gram9_run0 : Option (Grid 12) := box12270_14_gram9_run0Rows.map Grid.ofRows
private theorem box12270_14_gram9_run0_eq : (box12270_14_gram5_right.bind (run row12270Orientation.signs 10 0x6073637140316120607363716120709343919031)) = box12270_14_gram9_run0 := by decide +kernel

private theorem box12270_14_gram9_run : box12270_14_gram5_right.bind (run row12270Orientation.signs 10 0x6073637140316120607363716120709343919031) = box12270_14_gram9_run0 :=
  box12270_14_gram9_run0_eq

private def box12270_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram9_run0 0 0 7 9 (-95917200064976) false).map Grid.toRows)
private def box12270_14_gram9_left : Option (Grid 12) := box12270_14_gram9_leftRows.map Grid.ofRows
private theorem box12270_14_gram9_left_eq : splitChild? row12270Orientation.signs box12270_14_gram9_run0 0 0 7 9 (-95917200064976) false = box12270_14_gram9_left := by decide +kernel

private def box12270_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_14_gram9_run0 0 0 7 9 (-95917200064976) true).map Grid.toRows)
private def box12270_14_gram9_right : Option (Grid 12) := box12270_14_gram9_rightRows.map Grid.ofRows
private theorem box12270_14_gram9_right_eq : splitChild? row12270Orientation.signs box12270_14_gram9_run0 0 0 7 9 (-95917200064976) true = box12270_14_gram9_right := by decide +kernel

private def box12270_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram9_left.bind (run row12270Orientation.signs 5 0xa197a194719491749173))).map Grid.toRows)
private def box12270_14_gram10_run0 : Option (Grid 12) := box12270_14_gram10_run0Rows.map Grid.ofRows
private theorem box12270_14_gram10_run0_eq : (box12270_14_gram9_left.bind (run row12270Orientation.signs 5 0xa197a194719491749173)) = box12270_14_gram10_run0 := by decide +kernel

private theorem box12270_14_gram10_run : box12270_14_gram9_left.bind (run row12270Orientation.signs 5 0xa197a194719491749173) = box12270_14_gram10_run0 :=
  box12270_14_gram10_run0_eq

def box12270_14_gram10 : Tree 12 := .close 5 0xa197a194719491749173
private theorem box12270_14_gram10_checked : box12270_14_gram10.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12270_14_gram10_run (by decide +kernel)

private def box12270_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram9_right.bind (run row12270Orientation.signs 19 0x43104076607470644391603140316130431060b964a9a6976397b0977496b976917440314310))).map Grid.toRows)
private def box12270_14_gram11_run0 : Option (Grid 12) := box12270_14_gram11_run0Rows.map Grid.ofRows
private theorem box12270_14_gram11_run0_eq : (box12270_14_gram9_right.bind (run row12270Orientation.signs 19 0x43104076607470644391603140316130431060b964a9a6976397b0977496b976917440314310)) = box12270_14_gram11_run0 := by decide +kernel

private theorem box12270_14_gram11_run : box12270_14_gram9_right.bind (run row12270Orientation.signs 19 0x43104076607470644391603140316130431060b964a9a6976397b0977496b976917440314310) = box12270_14_gram11_run0 :=
  box12270_14_gram11_run0_eq

def box12270_14_gram11 : Tree 12 := .close 19 0x43104076607470644391603140316130431060b964a9a6976397b0977496b976917440314310
private theorem box12270_14_gram11_checked : box12270_14_gram11.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12270_14_gram11_run (by decide +kernel)

def box12270_14_gram9 : Tree 12 := .split 10 0x6073637140316120607363716120709343919031 7 9 (-95917200064976) box12270_14_gram10 box12270_14_gram11
private theorem box12270_14_gram9_checked : box12270_14_gram9.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12270_14_gram9_run box12270_14_gram9_left_eq box12270_14_gram9_right_eq box12270_14_gram10_checked box12270_14_gram11_checked

def box12270_14_gram5 : Tree 12 := .split 8 0xb1a4617461a9a697b497a19461949174 3 9 (70983370173759) box12270_14_gram6 box12270_14_gram9
private theorem box12270_14_gram5_checked : box12270_14_gram5.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12270_14_gram5_run box12270_14_gram5_left_eq box12270_14_gram5_right_eq box12270_14_gram6_checked box12270_14_gram9_checked

def box12270_14_gram1 : Tree 12 := .split 0 0x0 7 9 (-133844419259797) box12270_14_gram2 box12270_14_gram5
private theorem box12270_14_gram1_checked : box12270_14_gram1.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12270_14_gram1_run box12270_14_gram1_left_eq box12270_14_gram1_right_eq box12270_14_gram2_checked box12270_14_gram5_checked

private def box12270_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_14_gram0_right.bind (run row12270Orientation.signs 5 0x91a7a194917491739731))).map Grid.toRows)
private def box12270_14_gram12_run0 : Option (Grid 12) := box12270_14_gram12_run0Rows.map Grid.ofRows
private theorem box12270_14_gram12_run0_eq : (box12270_14_gram0_right.bind (run row12270Orientation.signs 5 0x91a7a194917491739731)) = box12270_14_gram12_run0 := by decide +kernel

private theorem box12270_14_gram12_run : box12270_14_gram0_right.bind (run row12270Orientation.signs 5 0x91a7a194917491739731) = box12270_14_gram12_run0 :=
  box12270_14_gram12_run0_eq

def box12270_14_gram12 : Tree 12 := .close 5 0x91a7a194917491739731
private theorem box12270_14_gram12_checked : box12270_14_gram12.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12270_14_gram12_run (by decide +kernel)

def box12270_14_gram0 : Tree 12 := .split 10 0x2130321091a4a194213091a4a19497b691a4b052 3 9 (112090368393917) box12270_14_gram1 box12270_14_gram12
private theorem box12270_14_gram0_checked : box12270_14_gram0.checkToFrom row12270Orientation.signs (fun _ => false) box12270_14_start = true :=
  Tree.checkToFrom_split_eq box12270_14_gram0_run box12270_14_gram0_left_eq box12270_14_gram0_right_eq box12270_14_gram1_checked box12270_14_gram12_checked

def box12270_14 : CoherenceTree 12 := .box box12270_14_gram0

theorem box12270_14_checked : box12270_14.withAngles row12270Pattern row12270Orientation.signs row12270Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12270Pattern) (s := row12270Orientation.signs) (cuts := row12270Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12270_14_gram0)
    box12270_14_start_eq box12270_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

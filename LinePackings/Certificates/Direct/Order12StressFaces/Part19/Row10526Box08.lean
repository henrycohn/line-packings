module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10526_8_start : Option (Grid 12) := box10526_8_startRows.map Grid.ofRows
private theorem box10526_8_start_eq : (some (angleStart row10526Pattern row10526Cuts (206743370393976, 207112806300908))) = box10526_8_start := by decide +kernel

private def box10526_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_start.bind (run row10526Orientation.signs 3 0x213082a33260))).map Grid.toRows)
private def box10526_8_gram0_run0 : Option (Grid 12) := box10526_8_gram0_run0Rows.map Grid.ofRows
private theorem box10526_8_gram0_run0_eq : (box10526_8_start.bind (run row10526Orientation.signs 3 0x213082a33260)) = box10526_8_gram0_run0 := by decide +kernel

private theorem box10526_8_gram0_run : box10526_8_start.bind (run row10526Orientation.signs 3 0x213082a33260) = box10526_8_gram0_run0 :=
  box10526_8_gram0_run0_eq

private def box10526_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram0_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box10526_8_gram0_left : Option (Grid 12) := box10526_8_gram0_leftRows.map Grid.ofRows
private theorem box10526_8_gram0_left_eq : splitChild? row10526Orientation.signs box10526_8_gram0_run0 0 0 4 7 (-114671920349500) false = box10526_8_gram0_left := by decide +kernel

private def box10526_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram0_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box10526_8_gram0_right : Option (Grid 12) := box10526_8_gram0_rightRows.map Grid.ofRows
private theorem box10526_8_gram0_right_eq : splitChild? row10526Orientation.signs box10526_8_gram0_run0 0 0 4 7 (-114671920349500) true = box10526_8_gram0_right := by decide +kernel

private def box10526_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram0_left.bind (run row10526Orientation.signs 1 0x75b4))).map Grid.toRows)
private def box10526_8_gram1_run0 : Option (Grid 12) := box10526_8_gram1_run0Rows.map Grid.ofRows
private theorem box10526_8_gram1_run0_eq : (box10526_8_gram0_left.bind (run row10526Orientation.signs 1 0x75b4)) = box10526_8_gram1_run0 := by decide +kernel

private theorem box10526_8_gram1_run : box10526_8_gram0_left.bind (run row10526Orientation.signs 1 0x75b4) = box10526_8_gram1_run0 :=
  box10526_8_gram1_run0_eq

private def box10526_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram1_run0 0 0 3 4 (89642597248768) false).map Grid.toRows)
private def box10526_8_gram1_left : Option (Grid 12) := box10526_8_gram1_leftRows.map Grid.ofRows
private theorem box10526_8_gram1_left_eq : splitChild? row10526Orientation.signs box10526_8_gram1_run0 0 0 3 4 (89642597248768) false = box10526_8_gram1_left := by decide +kernel

private def box10526_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram1_run0 0 0 3 4 (89642597248768) true).map Grid.toRows)
private def box10526_8_gram1_right : Option (Grid 12) := box10526_8_gram1_rightRows.map Grid.ofRows
private theorem box10526_8_gram1_right_eq : splitChild? row10526Orientation.signs box10526_8_gram1_run0 0 0 3 4 (89642597248768) true = box10526_8_gram1_right := by decide +kernel

private def box10526_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram1_left.bind (run row10526Orientation.signs 17 0x53b7b374b1834380a687b3748743804340314380a041403143806483a18381434031))).map Grid.toRows)
private def box10526_8_gram2_run0 : Option (Grid 12) := box10526_8_gram2_run0Rows.map Grid.ofRows
private theorem box10526_8_gram2_run0_eq : (box10526_8_gram1_left.bind (run row10526Orientation.signs 17 0x53b7b374b1834380a687b3748743804340314380a041403143806483a18381434031)) = box10526_8_gram2_run0 := by decide +kernel

private theorem box10526_8_gram2_run : box10526_8_gram1_left.bind (run row10526Orientation.signs 17 0x53b7b374b1834380a687b3748743804340314380a041403143806483a18381434031) = box10526_8_gram2_run0 :=
  box10526_8_gram2_run0_eq

private def box10526_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram2_run0 0 0 4 7 (-138080595988029) false).map Grid.toRows)
private def box10526_8_gram2_left : Option (Grid 12) := box10526_8_gram2_leftRows.map Grid.ofRows
private theorem box10526_8_gram2_left_eq : splitChild? row10526Orientation.signs box10526_8_gram2_run0 0 0 4 7 (-138080595988029) false = box10526_8_gram2_left := by decide +kernel

private def box10526_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram2_run0 0 0 4 7 (-138080595988029) true).map Grid.toRows)
private def box10526_8_gram2_right : Option (Grid 12) := box10526_8_gram2_rightRows.map Grid.ofRows
private theorem box10526_8_gram2_right_eq : splitChild? row10526Orientation.signs box10526_8_gram2_run0 0 0 4 7 (-138080595988029) true = box10526_8_gram2_right := by decide +kernel

private def box10526_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram2_left.bind (run row10526Orientation.signs 2 0x83b1b174))).map Grid.toRows)
private def box10526_8_gram3_run0 : Option (Grid 12) := box10526_8_gram3_run0Rows.map Grid.ofRows
private theorem box10526_8_gram3_run0_eq : (box10526_8_gram2_left.bind (run row10526Orientation.signs 2 0x83b1b174)) = box10526_8_gram3_run0 := by decide +kernel

private theorem box10526_8_gram3_run : box10526_8_gram2_left.bind (run row10526Orientation.signs 2 0x83b1b174) = box10526_8_gram3_run0 :=
  box10526_8_gram3_run0_eq

def box10526_8_gram3 : Tree 12 := .close 2 0x83b1b174
private theorem box10526_8_gram3_checked : box10526_8_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_8_gram3_run (by decide +kernel)

private def box10526_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram2_right.bind (run row10526Orientation.signs 4 0x65a354a7a694a974))).map Grid.toRows)
private def box10526_8_gram4_run0 : Option (Grid 12) := box10526_8_gram4_run0Rows.map Grid.ofRows
private theorem box10526_8_gram4_run0_eq : (box10526_8_gram2_right.bind (run row10526Orientation.signs 4 0x65a354a7a694a974)) = box10526_8_gram4_run0 := by decide +kernel

private theorem box10526_8_gram4_run : box10526_8_gram2_right.bind (run row10526Orientation.signs 4 0x65a354a7a694a974) = box10526_8_gram4_run0 :=
  box10526_8_gram4_run0_eq

private def box10526_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram4_run0 0 0 3 4 (69592565956486) false).map Grid.toRows)
private def box10526_8_gram4_left : Option (Grid 12) := box10526_8_gram4_leftRows.map Grid.ofRows
private theorem box10526_8_gram4_left_eq : splitChild? row10526Orientation.signs box10526_8_gram4_run0 0 0 3 4 (69592565956486) false = box10526_8_gram4_left := by decide +kernel

private def box10526_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram4_run0 0 0 3 4 (69592565956486) true).map Grid.toRows)
private def box10526_8_gram4_right : Option (Grid 12) := box10526_8_gram4_rightRows.map Grid.ofRows
private theorem box10526_8_gram4_right_eq : splitChild? row10526Orientation.signs box10526_8_gram4_run0 0 0 3 4 (69592565956486) true = box10526_8_gram4_right := by decide +kernel

private def box10526_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram4_left.bind (run row10526Orientation.signs 32 0xb05454a3b0435062b48043805340a3b7b0a553b450b4ba94b37465a354a35062b480ba405340b07465a370838743b043a043804350624380a6946084648340838043))).map Grid.toRows)
private def box10526_8_gram5_run0 : Option (Grid 12) := box10526_8_gram5_run0Rows.map Grid.ofRows
private theorem box10526_8_gram5_run0_eq : (box10526_8_gram4_left.bind (run row10526Orientation.signs 32 0xb05454a3b0435062b48043805340a3b7b0a553b450b4ba94b37465a354a35062b480ba405340b07465a370838743b043a043804350624380a6946084648340838043)) = box10526_8_gram5_run0 := by decide +kernel

private def box10526_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram5_run0.bind (run row10526Orientation.signs 1 0xb054))).map Grid.toRows)
private def box10526_8_gram5_run32 : Option (Grid 12) := box10526_8_gram5_run32Rows.map Grid.ofRows
private theorem box10526_8_gram5_run32_eq : (box10526_8_gram5_run0.bind (run row10526Orientation.signs 1 0xb054)) = box10526_8_gram5_run32 := by decide +kernel

private theorem box10526_8_gram5_run : box10526_8_gram4_left.bind (run row10526Orientation.signs 33 0xb05454a3b0435062b48043805340a3b7b0a553b450b4ba94b37465a354a35062b480ba405340b07465a370838743b043a043804350624380a6946084648340838043) = box10526_8_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 1 0xb05454a3b0435062b48043805340a3b7b0a553b450b4ba94b37465a354a35062b480ba405340b07465a370838743b043a043804350624380a6946084648340838043 box10526_8_gram5_run0_eq (box10526_8_gram5_run32_eq)

def box10526_8_gram5 : Tree 12 := .close 33 0xb05454a3b0435062b48043805340a3b7b0a553b450b4ba94b37465a354a35062b480ba405340b07465a370838743b043a043804350624380a6946084648340838043
private theorem box10526_8_gram5_checked : box10526_8_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_8_gram5_run (by decide +kernel)

private def box10526_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram4_right.bind (run row10526Orientation.signs 32 0xba50ba40a0b550b4b05454a3a043506254b0b480ba405340a3b7b0a553b450b4ba9465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7ba9465a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031))).map Grid.toRows)
private def box10526_8_gram6_run0 : Option (Grid 12) := box10526_8_gram6_run0Rows.map Grid.ofRows
private theorem box10526_8_gram6_run0_eq : (box10526_8_gram4_right.bind (run row10526Orientation.signs 32 0xba50ba40a0b550b4b05454a3a043506254b0b480ba405340a3b7b0a553b450b4ba9465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7ba9465a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031)) = box10526_8_gram6_run0 := by decide +kernel

private def box10526_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram6_run0.bind (run row10526Orientation.signs 21 0xba50ba40a0b550b4b05454a3a043506254b0b480ba405340a3b7b0a553b450b4ba9465a354a3a0435062))).map Grid.toRows)
private def box10526_8_gram6_run32 : Option (Grid 12) := box10526_8_gram6_run32Rows.map Grid.ofRows
private theorem box10526_8_gram6_run32_eq : (box10526_8_gram6_run0.bind (run row10526Orientation.signs 21 0xba50ba40a0b550b4b05454a3a043506254b0b480ba405340a3b7b0a553b450b4ba9465a354a3a0435062)) = box10526_8_gram6_run32 := by decide +kernel

private theorem box10526_8_gram6_run : box10526_8_gram4_right.bind (run row10526Orientation.signs 53 0xba50ba40a0b550b4b05454a3a043506254b0b480ba405340a3b7b0a553b450b4ba9465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7ba9465a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031) = box10526_8_gram6_run32 :=
  run_from_eq row10526Orientation.signs 32 21 0xba50ba40a0b550b4b05454a3a043506254b0b480ba405340a3b7b0a553b450b4ba9465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7ba9465a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031 box10526_8_gram6_run0_eq (box10526_8_gram6_run32_eq)

def box10526_8_gram6 : Tree 12 := .close 53 0xba50ba40a0b550b4b05454a3a043506254b0b480ba405340a3b7b0a553b450b4ba9465a354a3a0435062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7ba9465a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031
private theorem box10526_8_gram6_checked : box10526_8_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_8_gram6_run (by decide +kernel)

def box10526_8_gram4 : Tree 12 := .split 4 0x65a354a7a694a974 3 4 (69592565956486) box10526_8_gram5 box10526_8_gram6
private theorem box10526_8_gram4_checked : box10526_8_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_8_gram4_run box10526_8_gram4_left_eq box10526_8_gram4_right_eq box10526_8_gram5_checked box10526_8_gram6_checked

def box10526_8_gram2 : Tree 12 := .split 17 0x53b7b374b1834380a687b3748743804340314380a041403143806483a18381434031 4 7 (-138080595988029) box10526_8_gram3 box10526_8_gram4
private theorem box10526_8_gram2_checked : box10526_8_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_8_gram2_run box10526_8_gram2_left_eq box10526_8_gram2_right_eq box10526_8_gram3_checked box10526_8_gram4_checked

private def box10526_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram1_right.bind (run row10526Orientation.signs 1 0xb374))).map Grid.toRows)
private def box10526_8_gram7_run0 : Option (Grid 12) := box10526_8_gram7_run0Rows.map Grid.ofRows
private theorem box10526_8_gram7_run0_eq : (box10526_8_gram1_right.bind (run row10526Orientation.signs 1 0xb374)) = box10526_8_gram7_run0 := by decide +kernel

private theorem box10526_8_gram7_run : box10526_8_gram1_right.bind (run row10526Orientation.signs 1 0xb374) = box10526_8_gram7_run0 :=
  box10526_8_gram7_run0_eq

def box10526_8_gram7 : Tree 12 := .close 1 0xb374
private theorem box10526_8_gram7_checked : box10526_8_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_8_gram7_run (by decide +kernel)

def box10526_8_gram1 : Tree 12 := .split 1 0x75b4 3 4 (89642597248768) box10526_8_gram2 box10526_8_gram7
private theorem box10526_8_gram1_checked : box10526_8_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_8_gram1_run box10526_8_gram1_left_eq box10526_8_gram1_right_eq box10526_8_gram2_checked box10526_8_gram7_checked

private def box10526_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram0_right.bind (run row10526Orientation.signs 15 0x403143104031438043104031438043104031438043104031438043104031))).map Grid.toRows)
private def box10526_8_gram8_run0 : Option (Grid 12) := box10526_8_gram8_run0Rows.map Grid.ofRows
private theorem box10526_8_gram8_run0_eq : (box10526_8_gram0_right.bind (run row10526Orientation.signs 15 0x403143104031438043104031438043104031438043104031438043104031)) = box10526_8_gram8_run0 := by decide +kernel

private theorem box10526_8_gram8_run : box10526_8_gram0_right.bind (run row10526Orientation.signs 15 0x403143104031438043104031438043104031438043104031438043104031) = box10526_8_gram8_run0 :=
  box10526_8_gram8_run0_eq

private def box10526_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram8_run0 0 0 3 4 (94565615824648) false).map Grid.toRows)
private def box10526_8_gram8_left : Option (Grid 12) := box10526_8_gram8_leftRows.map Grid.ofRows
private theorem box10526_8_gram8_left_eq : splitChild? row10526Orientation.signs box10526_8_gram8_run0 0 0 3 4 (94565615824648) false = box10526_8_gram8_left := by decide +kernel

private def box10526_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram8_run0 0 0 3 4 (94565615824648) true).map Grid.toRows)
private def box10526_8_gram8_right : Option (Grid 12) := box10526_8_gram8_rightRows.map Grid.ofRows
private theorem box10526_8_gram8_right_eq : splitChild? row10526Orientation.signs box10526_8_gram8_run0 0 0 3 4 (94565615824648) true = box10526_8_gram8_right := by decide +kernel

private def box10526_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram8_left.bind (run row10526Orientation.signs 12 0x7691a0414031438076b961846483a183b64381434031b384))).map Grid.toRows)
private def box10526_8_gram9_run0 : Option (Grid 12) := box10526_8_gram9_run0Rows.map Grid.ofRows
private theorem box10526_8_gram9_run0_eq : (box10526_8_gram8_left.bind (run row10526Orientation.signs 12 0x7691a0414031438076b961846483a183b64381434031b384)) = box10526_8_gram9_run0 := by decide +kernel

private theorem box10526_8_gram9_run : box10526_8_gram8_left.bind (run row10526Orientation.signs 12 0x7691a0414031438076b961846483a183b64381434031b384) = box10526_8_gram9_run0 :=
  box10526_8_gram9_run0_eq

private def box10526_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram9_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box10526_8_gram9_left : Option (Grid 12) := box10526_8_gram9_leftRows.map Grid.ofRows
private theorem box10526_8_gram9_left_eq : splitChild? row10526Orientation.signs box10526_8_gram9_run0 0 0 4 7 (-68451477373796) false = box10526_8_gram9_left := by decide +kernel

private def box10526_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram9_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box10526_8_gram9_right : Option (Grid 12) := box10526_8_gram9_rightRows.map Grid.ofRows
private theorem box10526_8_gram9_right_eq : splitChild? row10526Orientation.signs box10526_8_gram9_run0 0 0 4 7 (-68451477373796) true = box10526_8_gram9_right := by decide +kernel

private def box10526_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram9_left.bind (run row10526Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10526_8_gram10_run0 : Option (Grid 12) := box10526_8_gram10_run0Rows.map Grid.ofRows
private theorem box10526_8_gram10_run0_eq : (box10526_8_gram9_left.bind (run row10526Orientation.signs 1 0xa974)) = box10526_8_gram10_run0 := by decide +kernel

private theorem box10526_8_gram10_run : box10526_8_gram9_left.bind (run row10526Orientation.signs 1 0xa974) = box10526_8_gram10_run0 :=
  box10526_8_gram10_run0_eq

private def box10526_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram10_run0 0 0 3 4 (71353859417947) false).map Grid.toRows)
private def box10526_8_gram10_left : Option (Grid 12) := box10526_8_gram10_leftRows.map Grid.ofRows
private theorem box10526_8_gram10_left_eq : splitChild? row10526Orientation.signs box10526_8_gram10_run0 0 0 3 4 (71353859417947) false = box10526_8_gram10_left := by decide +kernel

private def box10526_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram10_run0 0 0 3 4 (71353859417947) true).map Grid.toRows)
private def box10526_8_gram10_right : Option (Grid 12) := box10526_8_gram10_rightRows.map Grid.ofRows
private theorem box10526_8_gram10_right_eq : splitChild? row10526Orientation.signs box10526_8_gram10_run0 0 0 3 4 (71353859417947) true = box10526_8_gram10_right := by decide +kernel

private def box10526_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram10_left.bind (run row10526Orientation.signs 32 0xa04242a0428082a6a2b5b2a5a694a2634263a643b243824343806470ba40a840324042637063b043a0433240632042104296b0846084603276918031438064706170764032402130429691a4a694b38492637063a14381437143804370436032769143803260421093a4618460846483a1834083b07381438043))).map Grid.toRows)
private def box10526_8_gram11_run0 : Option (Grid 12) := box10526_8_gram11_run0Rows.map Grid.ofRows
private theorem box10526_8_gram11_run0_eq : (box10526_8_gram10_left.bind (run row10526Orientation.signs 32 0xa04242a0428082a6a2b5b2a5a694a2634263a643b243824343806470ba40a840324042637063b043a0433240632042104296b0846084603276918031438064706170764032402130429691a4a694b38492637063a14381437143804370436032769143803260421093a4618460846483a1834083b07381438043)) = box10526_8_gram11_run0 := by decide +kernel

private def box10526_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram11_run0.bind (run row10526Orientation.signs 29 0xa04242a0428082a6a2b5b2a5a694a2634263a643b243824343806470ba40a840324042637063b043a0433240632042104296b084608460327691))).map Grid.toRows)
private def box10526_8_gram11_run32 : Option (Grid 12) := box10526_8_gram11_run32Rows.map Grid.ofRows
private theorem box10526_8_gram11_run32_eq : (box10526_8_gram11_run0.bind (run row10526Orientation.signs 29 0xa04242a0428082a6a2b5b2a5a694a2634263a643b243824343806470ba40a840324042637063b043a0433240632042104296b084608460327691)) = box10526_8_gram11_run32 := by decide +kernel

private theorem box10526_8_gram11_run : box10526_8_gram10_left.bind (run row10526Orientation.signs 61 0xa04242a0428082a6a2b5b2a5a694a2634263a643b243824343806470ba40a840324042637063b043a0433240632042104296b0846084603276918031438064706170764032402130429691a4a694b38492637063a14381437143804370436032769143803260421093a4618460846483a1834083b07381438043) = box10526_8_gram11_run32 :=
  run_from_eq row10526Orientation.signs 32 29 0xa04242a0428082a6a2b5b2a5a694a2634263a643b243824343806470ba40a840324042637063b043a0433240632042104296b0846084603276918031438064706170764032402130429691a4a694b38492637063a14381437143804370436032769143803260421093a4618460846483a1834083b07381438043 box10526_8_gram11_run0_eq (box10526_8_gram11_run32_eq)

def box10526_8_gram11 : Tree 12 := .close 61 0xa04242a0428082a6a2b5b2a5a694a2634263a643b243824343806470ba40a840324042637063b043a0433240632042104296b0846084603276918031438064706170764032402130429691a4a694b38492637063a14381437143804370436032769143803260421093a4618460846483a1834083b07381438043
private theorem box10526_8_gram11_checked : box10526_8_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box10526_8_gram11_run (by decide +kernel)

private def box10526_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram10_right.bind (run row10526Orientation.signs 8 0x213032606032b073a043704360434031))).map Grid.toRows)
private def box10526_8_gram12_run0 : Option (Grid 12) := box10526_8_gram12_run0Rows.map Grid.ofRows
private theorem box10526_8_gram12_run0_eq : (box10526_8_gram10_right.bind (run row10526Orientation.signs 8 0x213032606032b073a043704360434031)) = box10526_8_gram12_run0 := by decide +kernel

private theorem box10526_8_gram12_run : box10526_8_gram10_right.bind (run row10526Orientation.signs 8 0x213032606032b073a043704360434031) = box10526_8_gram12_run0 :=
  box10526_8_gram12_run0_eq

private def box10526_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram12_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box10526_8_gram12_left : Option (Grid 12) := box10526_8_gram12_leftRows.map Grid.ofRows
private theorem box10526_8_gram12_left_eq : splitChild? row10526Orientation.signs box10526_8_gram12_run0 0 0 4 7 (-91561698861648) false = box10526_8_gram12_left := by decide +kernel

private def box10526_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram12_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box10526_8_gram12_right : Option (Grid 12) := box10526_8_gram12_rightRows.map Grid.ofRows
private theorem box10526_8_gram12_right_eq : splitChild? row10526Orientation.signs box10526_8_gram12_run0 0 0 4 7 (-91561698861648) true = box10526_8_gram12_right := by decide +kernel

private def box10526_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374))).map Grid.toRows)
private def box10526_8_gram13_run0 : Option (Grid 12) := box10526_8_gram13_run0Rows.map Grid.ofRows
private theorem box10526_8_gram13_run0_eq : (box10526_8_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374)) = box10526_8_gram13_run0 := by decide +kernel

private theorem box10526_8_gram13_run : box10526_8_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374) = box10526_8_gram13_run0 :=
  box10526_8_gram13_run0_eq

private def box10526_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram13_run0 0 0 3 4 (82959737621297) false).map Grid.toRows)
private def box10526_8_gram13_left : Option (Grid 12) := box10526_8_gram13_leftRows.map Grid.ofRows
private theorem box10526_8_gram13_left_eq : splitChild? row10526Orientation.signs box10526_8_gram13_run0 0 0 3 4 (82959737621297) false = box10526_8_gram13_left := by decide +kernel

private def box10526_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_8_gram13_run0 0 0 3 4 (82959737621297) true).map Grid.toRows)
private def box10526_8_gram13_right : Option (Grid 12) := box10526_8_gram13_rightRows.map Grid.ofRows
private theorem box10526_8_gram13_right_eq : splitChild? row10526Orientation.signs box10526_8_gram13_run0 0 0 3 4 (82959737621297) true = box10526_8_gram13_right := by decide +kernel

private def box10526_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram13_left.bind (run row10526Orientation.signs 32 0xa82082a6a2b5a694a263a6326470b24032404286a2b56032423182a06470b24032402130a2b54231b2403240213042966032769142316470617092603240213042104296a694608464703260ba40a840a0749263704360327691326070b493a491a490a4618460846483a1438143b043a04380434031))).map Grid.toRows)
private def box10526_8_gram14_run0 : Option (Grid 12) := box10526_8_gram14_run0Rows.map Grid.ofRows
private theorem box10526_8_gram14_run0_eq : (box10526_8_gram13_left.bind (run row10526Orientation.signs 32 0xa82082a6a2b5a694a263a6326470b24032404286a2b56032423182a06470b24032402130a2b54231b2403240213042966032769142316470617092603240213042104296a694608464703260ba40a840a0749263704360327691326070b493a491a490a4618460846483a1438143b043a04380434031)) = box10526_8_gram14_run0 := by decide +kernel

private def box10526_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram14_run0.bind (run row10526Orientation.signs 27 0xa82082a6a2b5a694a263a6326470b24032404286a2b56032423182a06470b24032402130a2b54231b240324021304296603276914231))).map Grid.toRows)
private def box10526_8_gram14_run32 : Option (Grid 12) := box10526_8_gram14_run32Rows.map Grid.ofRows
private theorem box10526_8_gram14_run32_eq : (box10526_8_gram14_run0.bind (run row10526Orientation.signs 27 0xa82082a6a2b5a694a263a6326470b24032404286a2b56032423182a06470b24032402130a2b54231b240324021304296603276914231)) = box10526_8_gram14_run32 := by decide +kernel

private theorem box10526_8_gram14_run : box10526_8_gram13_left.bind (run row10526Orientation.signs 59 0xa82082a6a2b5a694a263a6326470b24032404286a2b56032423182a06470b24032402130a2b54231b2403240213042966032769142316470617092603240213042104296a694608464703260ba40a840a0749263704360327691326070b493a491a490a4618460846483a1438143b043a04380434031) = box10526_8_gram14_run32 :=
  run_from_eq row10526Orientation.signs 32 27 0xa82082a6a2b5a694a263a6326470b24032404286a2b56032423182a06470b24032402130a2b54231b2403240213042966032769142316470617092603240213042104296a694608464703260ba40a840a0749263704360327691326070b493a491a490a4618460846483a1438143b043a04380434031 box10526_8_gram14_run0_eq (box10526_8_gram14_run32_eq)

def box10526_8_gram14 : Tree 12 := .close 59 0xa82082a6a2b5a694a263a6326470b24032404286a2b56032423182a06470b24032402130a2b54231b2403240213042966032769142316470617092603240213042104296a694608464703260ba40a840a0749263704360327691326070b493a491a490a4618460846483a1438143b043a04380434031
private theorem box10526_8_gram14_checked : box10526_8_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box10526_8_gram14_run (by decide +kernel)

private def box10526_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram13_right.bind (run row10526Orientation.signs 32 0x432032a8a3b782a6a2b5a6944263a63264324231b240324021304286423182a0a2b5ba40a840b2403240213082a342a3a043423132402130a3b74231ba4032404210a694b07442a36483b043a043804370434031))).map Grid.toRows)
private def box10526_8_gram15_run0 : Option (Grid 12) := box10526_8_gram15_run0Rows.map Grid.ofRows
private theorem box10526_8_gram15_run0_eq : (box10526_8_gram13_right.bind (run row10526Orientation.signs 32 0x432032a8a3b782a6a2b5a6944263a63264324231b240324021304286423182a0a2b5ba40a840b2403240213082a342a3a043423132402130a3b74231ba4032404210a694b07442a36483b043a043804370434031)) = box10526_8_gram15_run0 := by decide +kernel

private def box10526_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram15_run0.bind (run row10526Orientation.signs 10 0x432032a8a3b782a6a2b5a6944263a63264324231))).map Grid.toRows)
private def box10526_8_gram15_run32 : Option (Grid 12) := box10526_8_gram15_run32Rows.map Grid.ofRows
private theorem box10526_8_gram15_run32_eq : (box10526_8_gram15_run0.bind (run row10526Orientation.signs 10 0x432032a8a3b782a6a2b5a6944263a63264324231)) = box10526_8_gram15_run32 := by decide +kernel

private theorem box10526_8_gram15_run : box10526_8_gram13_right.bind (run row10526Orientation.signs 42 0x432032a8a3b782a6a2b5a6944263a63264324231b240324021304286423182a0a2b5ba40a840b2403240213082a342a3a043423132402130a3b74231ba4032404210a694b07442a36483b043a043804370434031) = box10526_8_gram15_run32 :=
  run_from_eq row10526Orientation.signs 32 10 0x432032a8a3b782a6a2b5a6944263a63264324231b240324021304286423182a0a2b5ba40a840b2403240213082a342a3a043423132402130a3b74231ba4032404210a694b07442a36483b043a043804370434031 box10526_8_gram15_run0_eq (box10526_8_gram15_run32_eq)

def box10526_8_gram15 : Tree 12 := .close 42 0x432032a8a3b782a6a2b5a6944263a63264324231b240324021304286423182a0a2b5ba40a840b2403240213082a342a3a043423132402130a3b74231ba4032404210a694b07442a36483b043a043804370434031
private theorem box10526_8_gram15_checked : box10526_8_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box10526_8_gram15_run (by decide +kernel)

def box10526_8_gram13 : Tree 12 := .split 2 0xa974b374 3 4 (82959737621297) box10526_8_gram14 box10526_8_gram15
private theorem box10526_8_gram13_checked : box10526_8_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box10526_8_gram13_run box10526_8_gram13_left_eq box10526_8_gram13_right_eq box10526_8_gram14_checked box10526_8_gram15_checked

private def box10526_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram12_right.bind (run row10526Orientation.signs 32 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b074726370636032769164706170324021306320421042966174607470636032769164706170926032607640617460747183926387436032769164706170a840874093a491a490a4ba94a974a374a174a07471437043))).map Grid.toRows)
private def box10526_8_gram16_run0 : Option (Grid 12) := box10526_8_gram16_run0Rows.map Grid.ofRows
private theorem box10526_8_gram16_run0_eq : (box10526_8_gram12_right.bind (run row10526Orientation.signs 32 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b074726370636032769164706170324021306320421042966174607470636032769164706170926032607640617460747183926387436032769164706170a840874093a491a490a4ba94a974a374a174a07471437043)) = box10526_8_gram16_run0 := by decide +kernel

private def box10526_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram16_run0.bind (run row10526Orientation.signs 32 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b0747263706360327691647061703240213063204210))).map Grid.toRows)
private def box10526_8_gram16_run32 : Option (Grid 12) := box10526_8_gram16_run32Rows.map Grid.ofRows
private theorem box10526_8_gram16_run32_eq : (box10526_8_gram16_run0.bind (run row10526Orientation.signs 32 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b0747263706360327691647061703240213063204210)) = box10526_8_gram16_run32 := by decide +kernel

private def box10526_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram16_run32.bind (run row10526Orientation.signs 19 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042))).map Grid.toRows)
private def box10526_8_gram16_run64 : Option (Grid 12) := box10526_8_gram16_run64Rows.map Grid.ofRows
private theorem box10526_8_gram16_run64_eq : (box10526_8_gram16_run32.bind (run row10526Orientation.signs 19 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042)) = box10526_8_gram16_run64 := by decide +kernel

private theorem box10526_8_gram16_run : box10526_8_gram12_right.bind (run row10526Orientation.signs 83 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b074726370636032769164706170324021306320421042966174607470636032769164706170926032607640617460747183926387436032769164706170a840874093a491a490a4ba94a974a374a174a07471437043) = box10526_8_gram16_run64 :=
  run_from_eq row10526Orientation.signs 32 51 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b074726370636032769164706170324021306320421042966174607470636032769164706170926032607640617460747183926387436032769164706170a840874093a491a490a4ba94a974a374a174a07471437043 box10526_8_gram16_run0_eq (run_from_eq row10526Orientation.signs 32 19 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b0747263706360327691647061703240213063204210 box10526_8_gram16_run32_eq (box10526_8_gram16_run64_eq))

def box10526_8_gram16 : Tree 12 := .close 83 0xa673764374a2a682a842a34282a042a0a280428082a6a2b5b2a5a69482a3a2634263a062a042a63264707640b24072403240a2b5a6944263603242316470b24032402130426342313240213042104276b074726370636032769164706170324021306320421042966174607470636032769164706170926032607640617460747183926387436032769164706170a840874093a491a490a4ba94a974a374a174a07471437043
private theorem box10526_8_gram16_checked : box10526_8_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box10526_8_gram16_run (by decide +kernel)

def box10526_8_gram12 : Tree 12 := .split 8 0x213032606032b073a043704360434031 4 7 (-91561698861648) box10526_8_gram13 box10526_8_gram16
private theorem box10526_8_gram12_checked : box10526_8_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_8_gram12_run box10526_8_gram12_left_eq box10526_8_gram12_right_eq box10526_8_gram13_checked box10526_8_gram16_checked

def box10526_8_gram10 : Tree 12 := .split 1 0xa974 3 4 (71353859417947) box10526_8_gram11 box10526_8_gram12
private theorem box10526_8_gram10_checked : box10526_8_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_8_gram10_run box10526_8_gram10_left_eq box10526_8_gram10_right_eq box10526_8_gram11_checked box10526_8_gram12_checked

private def box10526_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram9_right.bind (run row10526Orientation.signs 15 0x639793a4a97463746473764376916470617074a9a9746074607376437043))).map Grid.toRows)
private def box10526_8_gram17_run0 : Option (Grid 12) := box10526_8_gram17_run0Rows.map Grid.ofRows
private theorem box10526_8_gram17_run0_eq : (box10526_8_gram9_right.bind (run row10526Orientation.signs 15 0x639793a4a97463746473764376916470617074a9a9746074607376437043)) = box10526_8_gram17_run0 := by decide +kernel

private theorem box10526_8_gram17_run : box10526_8_gram9_right.bind (run row10526Orientation.signs 15 0x639793a4a97463746473764376916470617074a9a9746074607376437043) = box10526_8_gram17_run0 :=
  box10526_8_gram17_run0_eq

def box10526_8_gram17 : Tree 12 := .close 15 0x639793a4a97463746473764376916470617074a9a9746074607376437043
private theorem box10526_8_gram17_checked : box10526_8_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_8_gram17_run (by decide +kernel)

def box10526_8_gram9 : Tree 12 := .split 12 0x7691a0414031438076b961846483a183b64381434031b384 4 7 (-68451477373796) box10526_8_gram10 box10526_8_gram17
private theorem box10526_8_gram9_checked : box10526_8_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_8_gram9_run box10526_8_gram9_left_eq box10526_8_gram9_right_eq box10526_8_gram10_checked box10526_8_gram17_checked

private def box10526_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram8_right.bind (run row10526Orientation.signs 32 0x4086608480646032403164803260642063204310428660848043643260324231403142a08240324021306420431060846483a0438043603242314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310))).map Grid.toRows)
private def box10526_8_gram18_run0 : Option (Grid 12) := box10526_8_gram18_run0Rows.map Grid.ofRows
private theorem box10526_8_gram18_run0_eq : (box10526_8_gram8_right.bind (run row10526Orientation.signs 32 0x4086608480646032403164803260642063204310428660848043643260324231403142a08240324021306420431060846483a0438043603242314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310)) = box10526_8_gram18_run0 := by decide +kernel

private def box10526_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_8_gram18_run0.bind (run row10526Orientation.signs 18 0x4086608480646032403164803260642063204310428660848043643260324231403142a0))).map Grid.toRows)
private def box10526_8_gram18_run32 : Option (Grid 12) := box10526_8_gram18_run32Rows.map Grid.ofRows
private theorem box10526_8_gram18_run32_eq : (box10526_8_gram18_run0.bind (run row10526Orientation.signs 18 0x4086608480646032403164803260642063204310428660848043643260324231403142a0)) = box10526_8_gram18_run32 := by decide +kernel

private theorem box10526_8_gram18_run : box10526_8_gram8_right.bind (run row10526Orientation.signs 50 0x4086608480646032403164803260642063204310428660848043643260324231403142a08240324021306420431060846483a0438043603242314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310) = box10526_8_gram18_run32 :=
  run_from_eq row10526Orientation.signs 32 18 0x4086608480646032403164803260642063204310428660848043643260324231403142a08240324021306420431060846483a0438043603242314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310 box10526_8_gram18_run0_eq (box10526_8_gram18_run32_eq)

def box10526_8_gram18 : Tree 12 := .close 50 0x4086608480646032403164803260642063204310428660848043643260324231403142a08240324021306420431060846483a0438043603242314031324021304310a041423140313240213043104210a1838143403132604310608442a3649340314310
private theorem box10526_8_gram18_checked : box10526_8_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_8_gram18_run (by decide +kernel)

def box10526_8_gram8 : Tree 12 := .split 15 0x403143104031438043104031438043104031438043104031438043104031 3 4 (94565615824648) box10526_8_gram9 box10526_8_gram18
private theorem box10526_8_gram8_checked : box10526_8_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_8_gram8_run box10526_8_gram8_left_eq box10526_8_gram8_right_eq box10526_8_gram9_checked box10526_8_gram18_checked

def box10526_8_gram0 : Tree 12 := .split 3 0x213082a33260 4 7 (-114671920349500) box10526_8_gram1 box10526_8_gram8
private theorem box10526_8_gram0_checked : box10526_8_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_8_start = true :=
  Tree.checkToFrom_split_eq box10526_8_gram0_run box10526_8_gram0_left_eq box10526_8_gram0_right_eq box10526_8_gram1_checked box10526_8_gram8_checked

def box10526_8 : CoherenceTree 12 := .box box10526_8_gram0

theorem box10526_8_checked : box10526_8.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10526_8_gram0)
    box10526_8_start_eq box10526_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

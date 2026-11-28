module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10526_6_start : Option (Grid 12) := box10526_6_startRows.map Grid.ofRows
private theorem box10526_6_start_eq : (some (angleStart row10526Pattern row10526Cuts (206004498580110, 206373934487043))) = box10526_6_start := by decide +kernel

private def box10526_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_start.bind (run row10526Orientation.signs 3 0x2130a0833260))).map Grid.toRows)
private def box10526_6_gram0_run0 : Option (Grid 12) := box10526_6_gram0_run0Rows.map Grid.ofRows
private theorem box10526_6_gram0_run0_eq : (box10526_6_start.bind (run row10526Orientation.signs 3 0x2130a0833260)) = box10526_6_gram0_run0 := by decide +kernel

private theorem box10526_6_gram0_run : box10526_6_start.bind (run row10526Orientation.signs 3 0x2130a0833260) = box10526_6_gram0_run0 :=
  box10526_6_gram0_run0_eq

private def box10526_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram0_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box10526_6_gram0_left : Option (Grid 12) := box10526_6_gram0_leftRows.map Grid.ofRows
private theorem box10526_6_gram0_left_eq : splitChild? row10526Orientation.signs box10526_6_gram0_run0 0 0 4 7 (-113219021286511) false = box10526_6_gram0_left := by decide +kernel

private def box10526_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram0_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box10526_6_gram0_right : Option (Grid 12) := box10526_6_gram0_rightRows.map Grid.ofRows
private theorem box10526_6_gram0_right_eq : splitChild? row10526Orientation.signs box10526_6_gram0_run0 0 0 4 7 (-113219021286511) true = box10526_6_gram0_right := by decide +kernel

private def box10526_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram0_left.bind (run row10526Orientation.signs 1 0x75b4))).map Grid.toRows)
private def box10526_6_gram1_run0 : Option (Grid 12) := box10526_6_gram1_run0Rows.map Grid.ofRows
private theorem box10526_6_gram1_run0_eq : (box10526_6_gram0_left.bind (run row10526Orientation.signs 1 0x75b4)) = box10526_6_gram1_run0 := by decide +kernel

private theorem box10526_6_gram1_run : box10526_6_gram0_left.bind (run row10526Orientation.signs 1 0x75b4) = box10526_6_gram1_run0 :=
  box10526_6_gram1_run0_eq

private def box10526_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram1_run0 0 0 3 4 (89828644220637) false).map Grid.toRows)
private def box10526_6_gram1_left : Option (Grid 12) := box10526_6_gram1_leftRows.map Grid.ofRows
private theorem box10526_6_gram1_left_eq : splitChild? row10526Orientation.signs box10526_6_gram1_run0 0 0 3 4 (89828644220637) false = box10526_6_gram1_left := by decide +kernel

private def box10526_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram1_run0 0 0 3 4 (89828644220637) true).map Grid.toRows)
private def box10526_6_gram1_right : Option (Grid 12) := box10526_6_gram1_rightRows.map Grid.ofRows
private theorem box10526_6_gram1_right_eq : splitChild? row10526Orientation.signs box10526_6_gram1_run0 0 0 3 4 (89828644220637) true = box10526_6_gram1_right := by decide +kernel

private def box10526_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram1_left.bind (run row10526Orientation.signs 15 0xb1832130b3744380326060846483a04140314380a1838143603240314380))).map Grid.toRows)
private def box10526_6_gram2_run0 : Option (Grid 12) := box10526_6_gram2_run0Rows.map Grid.ofRows
private theorem box10526_6_gram2_run0_eq : (box10526_6_gram1_left.bind (run row10526Orientation.signs 15 0xb1832130b3744380326060846483a04140314380a1838143603240314380)) = box10526_6_gram2_run0 := by decide +kernel

private theorem box10526_6_gram2_run : box10526_6_gram1_left.bind (run row10526Orientation.signs 15 0xb1832130b3744380326060846483a04140314380a1838143603240314380) = box10526_6_gram2_run0 :=
  box10526_6_gram2_run0_eq

private def box10526_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram2_run0 0 0 4 7 (-140532292124693) false).map Grid.toRows)
private def box10526_6_gram2_left : Option (Grid 12) := box10526_6_gram2_leftRows.map Grid.ofRows
private theorem box10526_6_gram2_left_eq : splitChild? row10526Orientation.signs box10526_6_gram2_run0 0 0 4 7 (-140532292124693) false = box10526_6_gram2_left := by decide +kernel

private def box10526_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram2_run0 0 0 4 7 (-140532292124693) true).map Grid.toRows)
private def box10526_6_gram2_right : Option (Grid 12) := box10526_6_gram2_rightRows.map Grid.ofRows
private theorem box10526_6_gram2_right_eq : splitChild? row10526Orientation.signs box10526_6_gram2_run0 0 0 4 7 (-140532292124693) true = box10526_6_gram2_right := by decide +kernel

private def box10526_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174))).map Grid.toRows)
private def box10526_6_gram3_run0 : Option (Grid 12) := box10526_6_gram3_run0Rows.map Grid.ofRows
private theorem box10526_6_gram3_run0_eq : (box10526_6_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174)) = box10526_6_gram3_run0 := by decide +kernel

private theorem box10526_6_gram3_run : box10526_6_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174) = box10526_6_gram3_run0 :=
  box10526_6_gram3_run0_eq

def box10526_6_gram3 : Tree 12 := .close 3 0x83b1b374b174
private theorem box10526_6_gram3_checked : box10526_6_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_6_gram3_run (by decide +kernel)

private def box10526_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974))).map Grid.toRows)
private def box10526_6_gram4_run0 : Option (Grid 12) := box10526_6_gram4_run0Rows.map Grid.ofRows
private theorem box10526_6_gram4_run0_eq : (box10526_6_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974)) = box10526_6_gram4_run0 := by decide +kernel

private theorem box10526_6_gram4_run : box10526_6_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974) = box10526_6_gram4_run0 :=
  box10526_6_gram4_run0_eq

private def box10526_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram4_run0 0 0 3 4 (68631777704334) false).map Grid.toRows)
private def box10526_6_gram4_left : Option (Grid 12) := box10526_6_gram4_leftRows.map Grid.ofRows
private theorem box10526_6_gram4_left_eq : splitChild? row10526Orientation.signs box10526_6_gram4_run0 0 0 3 4 (68631777704334) false = box10526_6_gram4_left := by decide +kernel

private def box10526_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram4_run0 0 0 3 4 (68631777704334) true).map Grid.toRows)
private def box10526_6_gram4_right : Option (Grid 12) := box10526_6_gram4_rightRows.map Grid.ofRows
private theorem box10526_6_gram4_right_eq : splitChild? row10526Orientation.signs box10526_6_gram4_run0 0 0 3 4 (68631777704334) true = box10526_6_gram4_right := by decide +kernel

private def box10526_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram4_left.bind (run row10526Orientation.signs 32 0x632032b882a6b286a2b5b2a5a694608464a382a382a0a260ba40a840b240a6204210a3b74296a2b59263b043a043603243809260ba40b24032402130a3b7429693b490b490a4a6946084b374b0746483708392638743b643b043a0438043603243803260ba40421093b46084b0746483708340838743b043a04380434031))).map Grid.toRows)
private def box10526_6_gram5_run0 : Option (Grid 12) := box10526_6_gram5_run0Rows.map Grid.ofRows
private theorem box10526_6_gram5_run0_eq : (box10526_6_gram4_left.bind (run row10526Orientation.signs 32 0x632032b882a6b286a2b5b2a5a694608464a382a382a0a260ba40a840b240a6204210a3b74296a2b59263b043a043603243809260ba40b24032402130a3b7429693b490b490a4a6946084b374b0746483708392638743b643b043a0438043603243803260ba40421093b46084b0746483708340838743b043a04380434031)) = box10526_6_gram5_run0 := by decide +kernel

private def box10526_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram5_run0.bind (run row10526Orientation.signs 31 0x632032b882a6b286a2b5b2a5a694608464a382a382a0a260ba40a840b240a6204210a3b74296a2b59263b043a043603243809260ba40b24032402130a3b7))).map Grid.toRows)
private def box10526_6_gram5_run32 : Option (Grid 12) := box10526_6_gram5_run32Rows.map Grid.ofRows
private theorem box10526_6_gram5_run32_eq : (box10526_6_gram5_run0.bind (run row10526Orientation.signs 31 0x632032b882a6b286a2b5b2a5a694608464a382a382a0a260ba40a840b240a6204210a3b74296a2b59263b043a043603243809260ba40b24032402130a3b7)) = box10526_6_gram5_run32 := by decide +kernel

private theorem box10526_6_gram5_run : box10526_6_gram4_left.bind (run row10526Orientation.signs 63 0x632032b882a6b286a2b5b2a5a694608464a382a382a0a260ba40a840b240a6204210a3b74296a2b59263b043a043603243809260ba40b24032402130a3b7429693b490b490a4a6946084b374b0746483708392638743b643b043a0438043603243803260ba40421093b46084b0746483708340838743b043a04380434031) = box10526_6_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 31 0x632032b882a6b286a2b5b2a5a694608464a382a382a0a260ba40a840b240a6204210a3b74296a2b59263b043a043603243809260ba40b24032402130a3b7429693b490b490a4a6946084b374b0746483708392638743b643b043a0438043603243803260ba40421093b46084b0746483708340838743b043a04380434031 box10526_6_gram5_run0_eq (box10526_6_gram5_run32_eq)

def box10526_6_gram5 : Tree 12 := .close 63 0x632032b882a6b286a2b5b2a5a694608464a382a382a0a260ba40a840b240a6204210a3b74296a2b59263b043a043603243809260ba40b24032402130a3b7429693b490b490a4a6946084b374b0746483708392638743b643b043a0438043603243803260ba40421093b46084b0746483708340838743b043a04380434031
private theorem box10526_6_gram5_checked : box10526_6_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_6_gram5_run (by decide +kernel)

private def box10526_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram4_right.bind (run row10526Orientation.signs 32 0x652060b850b4b05465a354a3a653506254b0b4805340b0a553b465a354a3a04350625340a3b750b4ba9465a354a35062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7b9a765a3b643b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031))).map Grid.toRows)
private def box10526_6_gram6_run0 : Option (Grid 12) := box10526_6_gram6_run0Rows.map Grid.ofRows
private theorem box10526_6_gram6_run0_eq : (box10526_6_gram4_right.bind (run row10526Orientation.signs 32 0x652060b850b4b05465a354a3a653506254b0b4805340b0a553b465a354a3a04350625340a3b750b4ba9465a354a35062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7b9a765a3b643b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031)) = box10526_6_gram6_run0 := by decide +kernel

private def box10526_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram6_run0.bind (run row10526Orientation.signs 25 0x652060b850b4b05465a354a3a653506254b0b4805340b0a553b465a354a3a04350625340a3b750b4ba9465a354a35062b480))).map Grid.toRows)
private def box10526_6_gram6_run32 : Option (Grid 12) := box10526_6_gram6_run32Rows.map Grid.ofRows
private theorem box10526_6_gram6_run32_eq : (box10526_6_gram6_run0.bind (run row10526Orientation.signs 25 0x652060b850b4b05465a354a3a653506254b0b4805340b0a553b465a354a3a04350625340a3b750b4ba9465a354a35062b480)) = box10526_6_gram6_run32 := by decide +kernel

private theorem box10526_6_gram6_run : box10526_6_gram4_right.bind (run row10526Orientation.signs 57 0x652060b850b4b05465a354a3a653506254b0b4805340b0a553b465a354a3a04350625340a3b750b4ba9465a354a35062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7b9a765a3b643b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031) = box10526_6_gram6_run32 :=
  run_from_eq row10526Orientation.signs 32 25 0x652060b850b4b05465a354a3a653506254b0b4805340b0a553b465a354a3a04350625340a3b750b4ba9465a354a35062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7b9a765a3b643b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031 box10526_6_gram6_run0_eq (box10526_6_gram6_run32_eq)

def box10526_6_gram6 : Tree 12 := .close 57 0x652060b850b4b05465a354a3a653506254b0b4805340b0a553b465a354a3a04350625340a3b750b4ba9465a354a35062b480ba405340a3b7b9a7ba9465a354a3b043a0435062b480ba40a3b7b9a765a3b643b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031
private theorem box10526_6_gram6_checked : box10526_6_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_6_gram6_run (by decide +kernel)

def box10526_6_gram4 : Tree 12 := .split 3 0x54a7ba94a974 3 4 (68631777704334) box10526_6_gram5 box10526_6_gram6
private theorem box10526_6_gram4_checked : box10526_6_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_6_gram4_run box10526_6_gram4_left_eq box10526_6_gram4_right_eq box10526_6_gram5_checked box10526_6_gram6_checked

def box10526_6_gram2 : Tree 12 := .split 15 0xb1832130b3744380326060846483a04140314380a1838143603240314380 4 7 (-140532292124693) box10526_6_gram3 box10526_6_gram4
private theorem box10526_6_gram2_checked : box10526_6_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_6_gram2_run box10526_6_gram2_left_eq box10526_6_gram2_right_eq box10526_6_gram3_checked box10526_6_gram4_checked

private def box10526_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram1_right.bind (run row10526Orientation.signs 1 0xb374))).map Grid.toRows)
private def box10526_6_gram7_run0 : Option (Grid 12) := box10526_6_gram7_run0Rows.map Grid.ofRows
private theorem box10526_6_gram7_run0_eq : (box10526_6_gram1_right.bind (run row10526Orientation.signs 1 0xb374)) = box10526_6_gram7_run0 := by decide +kernel

private theorem box10526_6_gram7_run : box10526_6_gram1_right.bind (run row10526Orientation.signs 1 0xb374) = box10526_6_gram7_run0 :=
  box10526_6_gram7_run0_eq

def box10526_6_gram7 : Tree 12 := .close 1 0xb374
private theorem box10526_6_gram7_checked : box10526_6_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_6_gram7_run (by decide +kernel)

def box10526_6_gram1 : Tree 12 := .split 1 0x75b4 3 4 (89828644220637) box10526_6_gram2 box10526_6_gram7
private theorem box10526_6_gram1_checked : box10526_6_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_6_gram1_run box10526_6_gram1_left_eq box10526_6_gram1_right_eq box10526_6_gram2_checked box10526_6_gram7_checked

private def box10526_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram0_right.bind (run row10526Orientation.signs 6 0x403143104031438043104031))).map Grid.toRows)
private def box10526_6_gram8_run0 : Option (Grid 12) := box10526_6_gram8_run0Rows.map Grid.ofRows
private theorem box10526_6_gram8_run0_eq : (box10526_6_gram0_right.bind (run row10526Orientation.signs 6 0x403143104031438043104031)) = box10526_6_gram8_run0 := by decide +kernel

private theorem box10526_6_gram8_run : box10526_6_gram0_right.bind (run row10526Orientation.signs 6 0x403143104031438043104031) = box10526_6_gram8_run0 :=
  box10526_6_gram8_run0_eq

private def box10526_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram8_run0 0 0 3 4 (92782524585318) false).map Grid.toRows)
private def box10526_6_gram8_left : Option (Grid 12) := box10526_6_gram8_leftRows.map Grid.ofRows
private theorem box10526_6_gram8_left_eq : splitChild? row10526Orientation.signs box10526_6_gram8_run0 0 0 3 4 (92782524585318) false = box10526_6_gram8_left := by decide +kernel

private def box10526_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram8_run0 0 0 3 4 (92782524585318) true).map Grid.toRows)
private def box10526_6_gram8_right : Option (Grid 12) := box10526_6_gram8_rightRows.map Grid.ofRows
private theorem box10526_6_gram8_right_eq : splitChild? row10526Orientation.signs box10526_6_gram8_run0 0 0 3 4 (92782524585318) true = box10526_6_gram8_right := by decide +kernel

private def box10526_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram8_left.bind (run row10526Orientation.signs 14 0x213060323260604360324031438076b961846483a183b64381434031))).map Grid.toRows)
private def box10526_6_gram9_run0 : Option (Grid 12) := box10526_6_gram9_run0Rows.map Grid.ofRows
private theorem box10526_6_gram9_run0_eq : (box10526_6_gram8_left.bind (run row10526Orientation.signs 14 0x213060323260604360324031438076b961846483a183b64381434031)) = box10526_6_gram9_run0 := by decide +kernel

private theorem box10526_6_gram9_run : box10526_6_gram8_left.bind (run row10526Orientation.signs 14 0x213060323260604360324031438076b961846483a183b64381434031) = box10526_6_gram9_run0 :=
  box10526_6_gram9_run0_eq

private def box10526_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram9_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box10526_6_gram9_left : Option (Grid 12) := box10526_6_gram9_leftRows.map Grid.ofRows
private theorem box10526_6_gram9_left_eq : splitChild? row10526Orientation.signs box10526_6_gram9_run0 0 0 4 7 (-66641564686245) false = box10526_6_gram9_left := by decide +kernel

private def box10526_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram9_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box10526_6_gram9_right : Option (Grid 12) := box10526_6_gram9_rightRows.map Grid.ofRows
private theorem box10526_6_gram9_right_eq : splitChild? row10526Orientation.signs box10526_6_gram9_run0 0 0 4 7 (-66641564686245) true = box10526_6_gram9_right := by decide +kernel

private theorem box10526_6_gram10_run : box10526_6_gram9_left.bind (run row10526Orientation.signs 0 0x0) = box10526_6_gram9_left :=
  run_from_zero row10526Orientation.signs 0 box10526_6_gram9_left

private def box10526_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram9_left 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box10526_6_gram10_left : Option (Grid 12) := box10526_6_gram10_leftRows.map Grid.ofRows
private theorem box10526_6_gram10_left_eq : splitChild? row10526Orientation.signs box10526_6_gram9_left 0 0 4 7 (-89930292986378) false = box10526_6_gram10_left := by decide +kernel

private def box10526_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram9_left 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box10526_6_gram10_right : Option (Grid 12) := box10526_6_gram10_rightRows.map Grid.ofRows
private theorem box10526_6_gram10_right_eq : splitChild? row10526Orientation.signs box10526_6_gram9_left 0 0 4 7 (-89930292986378) true = box10526_6_gram10_right := by decide +kernel

private def box10526_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram10_left.bind (run row10526Orientation.signs 8 0xb073a04153b775b4a974b374b174a174))).map Grid.toRows)
private def box10526_6_gram11_run0 : Option (Grid 12) := box10526_6_gram11_run0Rows.map Grid.ofRows
private theorem box10526_6_gram11_run0_eq : (box10526_6_gram10_left.bind (run row10526Orientation.signs 8 0xb073a04153b775b4a974b374b174a174)) = box10526_6_gram11_run0 := by decide +kernel

private theorem box10526_6_gram11_run : box10526_6_gram10_left.bind (run row10526Orientation.signs 8 0xb073a04153b775b4a974b374b174a174) = box10526_6_gram11_run0 :=
  box10526_6_gram11_run0_eq

private def box10526_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram11_run0 0 0 3 4 (69739781796523) false).map Grid.toRows)
private def box10526_6_gram11_left : Option (Grid 12) := box10526_6_gram11_leftRows.map Grid.ofRows
private theorem box10526_6_gram11_left_eq : splitChild? row10526Orientation.signs box10526_6_gram11_run0 0 0 3 4 (69739781796523) false = box10526_6_gram11_left := by decide +kernel

private def box10526_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram11_run0 0 0 3 4 (69739781796523) true).map Grid.toRows)
private def box10526_6_gram11_right : Option (Grid 12) := box10526_6_gram11_rightRows.map Grid.ofRows
private theorem box10526_6_gram11_right_eq : splitChild? row10526Orientation.signs box10526_6_gram11_run0 0 0 3 4 (69739781796523) true = box10526_6_gram11_right := by decide +kernel

private def box10526_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram11_left.bind (run row10526Orientation.signs 32 0x632032a6a2b5ba9460846374a6437643b243b97143806470764032406320a3974296937691a4a694b38460849374b1837083647392638743a143714380437043603276914380926032604210a39793a491a490a4b3846184608464834083a1438143a0438043))).map Grid.toRows)
private def box10526_6_gram12_run0 : Option (Grid 12) := box10526_6_gram12_run0Rows.map Grid.ofRows
private theorem box10526_6_gram12_run0_eq : (box10526_6_gram11_left.bind (run row10526Orientation.signs 32 0x632032a6a2b5ba9460846374a6437643b243b97143806470764032406320a3974296937691a4a694b38460849374b1837083647392638743a143714380437043603276914380926032604210a39793a491a490a4b3846184608464834083a1438143a0438043)) = box10526_6_gram12_run0 := by decide +kernel

private def box10526_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram12_run0.bind (run row10526Orientation.signs 19 0x632032a6a2b5ba9460846374a6437643b243b97143806470764032406320a3974296937691a4))).map Grid.toRows)
private def box10526_6_gram12_run32 : Option (Grid 12) := box10526_6_gram12_run32Rows.map Grid.ofRows
private theorem box10526_6_gram12_run32_eq : (box10526_6_gram12_run0.bind (run row10526Orientation.signs 19 0x632032a6a2b5ba9460846374a6437643b243b97143806470764032406320a3974296937691a4)) = box10526_6_gram12_run32 := by decide +kernel

private theorem box10526_6_gram12_run : box10526_6_gram11_left.bind (run row10526Orientation.signs 51 0x632032a6a2b5ba9460846374a6437643b243b97143806470764032406320a3974296937691a4a694b38460849374b1837083647392638743a143714380437043603276914380926032604210a39793a491a490a4b3846184608464834083a1438143a0438043) = box10526_6_gram12_run32 :=
  run_from_eq row10526Orientation.signs 32 19 0x632032a6a2b5ba9460846374a6437643b243b97143806470764032406320a3974296937691a4a694b38460849374b1837083647392638743a143714380437043603276914380926032604210a39793a491a490a4b3846184608464834083a1438143a0438043 box10526_6_gram12_run0_eq (box10526_6_gram12_run32_eq)

def box10526_6_gram12 : Tree 12 := .close 51 0x632032a6a2b5ba9460846374a6437643b243b97143806470764032406320a3974296937691a4a694b38460849374b1837083647392638743a143714380437043603276914380926032604210a39793a491a490a4b3846184608464834083a1438143a0438043
private theorem box10526_6_gram12_checked : box10526_6_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box10526_6_gram12_run (by decide +kernel)

private def box10526_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram11_right.bind (run row10526Orientation.signs 14 0xba9442106032213053a8b0433260a8406184b3746483a04360434031))).map Grid.toRows)
private def box10526_6_gram13_run0 : Option (Grid 12) := box10526_6_gram13_run0Rows.map Grid.ofRows
private theorem box10526_6_gram13_run0_eq : (box10526_6_gram11_right.bind (run row10526Orientation.signs 14 0xba9442106032213053a8b0433260a8406184b3746483a04360434031)) = box10526_6_gram13_run0 := by decide +kernel

private theorem box10526_6_gram13_run : box10526_6_gram11_right.bind (run row10526Orientation.signs 14 0xba9442106032213053a8b0433260a8406184b3746483a04360434031) = box10526_6_gram13_run0 :=
  box10526_6_gram13_run0_eq

private def box10526_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram13_run0 0 0 4 7 (-101574657136445) false).map Grid.toRows)
private def box10526_6_gram13_left : Option (Grid 12) := box10526_6_gram13_leftRows.map Grid.ofRows
private theorem box10526_6_gram13_left_eq : splitChild? row10526Orientation.signs box10526_6_gram13_run0 0 0 4 7 (-101574657136445) false = box10526_6_gram13_left := by decide +kernel

private def box10526_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram13_run0 0 0 4 7 (-101574657136445) true).map Grid.toRows)
private def box10526_6_gram13_right : Option (Grid 12) := box10526_6_gram13_rightRows.map Grid.ofRows
private theorem box10526_6_gram13_right_eq : splitChild? row10526Orientation.signs box10526_6_gram13_run0 0 0 4 7 (-101574657136445) true = box10526_6_gram13_right := by decide +kernel

private def box10526_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram13_left.bind (run row10526Orientation.signs 32 0xb0a550b4ba9454a3a0435062b480534060b8a3b7b9a7b0a5ba9465a3a0435062b691b4805340a3b7b9a7b0a591a4ba9465a354a3a143a04350625340b9a7a19765a354a350625340a3b7ba9465a3506253a8a3b7b9a791a4ba9465a3a840a3b7b9a7ba94b183a043a3b753b7b9a754a775b4ba94a694ba74a974b374))).map Grid.toRows)
private def box10526_6_gram14_run0 : Option (Grid 12) := box10526_6_gram14_run0Rows.map Grid.ofRows
private theorem box10526_6_gram14_run0_eq : (box10526_6_gram13_left.bind (run row10526Orientation.signs 32 0xb0a550b4ba9454a3a0435062b480534060b8a3b7b9a7b0a5ba9465a3a0435062b691b4805340a3b7b9a7b0a591a4ba9465a354a3a143a04350625340b9a7a19765a354a350625340a3b7ba9465a3506253a8a3b7b9a791a4ba9465a3a840a3b7b9a7ba94b183a043a3b753b7b9a754a775b4ba94a694ba74a974b374)) = box10526_6_gram14_run0 := by decide +kernel

private def box10526_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram14_run0.bind (run row10526Orientation.signs 30 0xb0a550b4ba9454a3a0435062b480534060b8a3b7b9a7b0a5ba9465a3a0435062b691b4805340a3b7b9a7b0a591a4ba9465a354a3a143a04350625340))).map Grid.toRows)
private def box10526_6_gram14_run32 : Option (Grid 12) := box10526_6_gram14_run32Rows.map Grid.ofRows
private theorem box10526_6_gram14_run32_eq : (box10526_6_gram14_run0.bind (run row10526Orientation.signs 30 0xb0a550b4ba9454a3a0435062b480534060b8a3b7b9a7b0a5ba9465a3a0435062b691b4805340a3b7b9a7b0a591a4ba9465a354a3a143a04350625340)) = box10526_6_gram14_run32 := by decide +kernel

private theorem box10526_6_gram14_run : box10526_6_gram13_left.bind (run row10526Orientation.signs 62 0xb0a550b4ba9454a3a0435062b480534060b8a3b7b9a7b0a5ba9465a3a0435062b691b4805340a3b7b9a7b0a591a4ba9465a354a3a143a04350625340b9a7a19765a354a350625340a3b7ba9465a3506253a8a3b7b9a791a4ba9465a3a840a3b7b9a7ba94b183a043a3b753b7b9a754a775b4ba94a694ba74a974b374) = box10526_6_gram14_run32 :=
  run_from_eq row10526Orientation.signs 32 30 0xb0a550b4ba9454a3a0435062b480534060b8a3b7b9a7b0a5ba9465a3a0435062b691b4805340a3b7b9a7b0a591a4ba9465a354a3a143a04350625340b9a7a19765a354a350625340a3b7ba9465a3506253a8a3b7b9a791a4ba9465a3a840a3b7b9a7ba94b183a043a3b753b7b9a754a775b4ba94a694ba74a974b374 box10526_6_gram14_run0_eq (box10526_6_gram14_run32_eq)

def box10526_6_gram14 : Tree 12 := .close 62 0xb0a550b4ba9454a3a0435062b480534060b8a3b7b9a7b0a5ba9465a3a0435062b691b4805340a3b7b9a7b0a591a4ba9465a354a3a143a04350625340b9a7a19765a354a350625340a3b7ba9465a3506253a8a3b7b9a791a4ba9465a3a840a3b7b9a7ba94b183a043a3b753b7b9a754a775b4ba94a694ba74a974b374
private theorem box10526_6_gram14_checked : box10526_6_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box10526_6_gram14_run (by decide +kernel)

private def box10526_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram13_right.bind (run row10526Orientation.signs 32 0x312021b9b9a732a69276a2b5b2a5ba94a694ba74b183a263b48064707260b340b240724032404296b0a5ba94a694608472635062603276916470617092603240b9a7429690a460846174a07465a364939263a6437043a39770a49374a043769193a491a4a694ba74a974a374a1747143))).map Grid.toRows)
private def box10526_6_gram15_run0 : Option (Grid 12) := box10526_6_gram15_run0Rows.map Grid.ofRows
private theorem box10526_6_gram15_run0_eq : (box10526_6_gram13_right.bind (run row10526Orientation.signs 32 0x312021b9b9a732a69276a2b5b2a5ba94a694ba74b183a263b48064707260b340b240724032404296b0a5ba94a694608472635062603276916470617092603240b9a7429690a460846174a07465a364939263a6437043a39770a49374a043769193a491a4a694ba74a974a374a1747143)) = box10526_6_gram15_run0 := by decide +kernel

private def box10526_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram15_run0.bind (run row10526Orientation.signs 24 0x312021b9b9a732a69276a2b5b2a5ba94a694ba74b183a263b48064707260b340b240724032404296b0a5ba94a6946084))).map Grid.toRows)
private def box10526_6_gram15_run32 : Option (Grid 12) := box10526_6_gram15_run32Rows.map Grid.ofRows
private theorem box10526_6_gram15_run32_eq : (box10526_6_gram15_run0.bind (run row10526Orientation.signs 24 0x312021b9b9a732a69276a2b5b2a5ba94a694ba74b183a263b48064707260b340b240724032404296b0a5ba94a6946084)) = box10526_6_gram15_run32 := by decide +kernel

private theorem box10526_6_gram15_run : box10526_6_gram13_right.bind (run row10526Orientation.signs 56 0x312021b9b9a732a69276a2b5b2a5ba94a694ba74b183a263b48064707260b340b240724032404296b0a5ba94a694608472635062603276916470617092603240b9a7429690a460846174a07465a364939263a6437043a39770a49374a043769193a491a4a694ba74a974a374a1747143) = box10526_6_gram15_run32 :=
  run_from_eq row10526Orientation.signs 32 24 0x312021b9b9a732a69276a2b5b2a5ba94a694ba74b183a263b48064707260b340b240724032404296b0a5ba94a694608472635062603276916470617092603240b9a7429690a460846174a07465a364939263a6437043a39770a49374a043769193a491a4a694ba74a974a374a1747143 box10526_6_gram15_run0_eq (box10526_6_gram15_run32_eq)

def box10526_6_gram15 : Tree 12 := .close 56 0x312021b9b9a732a69276a2b5b2a5ba94a694ba74b183a263b48064707260b340b240724032404296b0a5ba94a694608472635062603276916470617092603240b9a7429690a460846174a07465a364939263a6437043a39770a49374a043769193a491a4a694ba74a974a374a1747143
private theorem box10526_6_gram15_checked : box10526_6_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box10526_6_gram15_run (by decide +kernel)

def box10526_6_gram13 : Tree 12 := .split 14 0xba9442106032213053a8b0433260a8406184b3746483a04360434031 4 7 (-101574657136445) box10526_6_gram14 box10526_6_gram15
private theorem box10526_6_gram13_checked : box10526_6_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box10526_6_gram13_run box10526_6_gram13_left_eq box10526_6_gram13_right_eq box10526_6_gram14_checked box10526_6_gram15_checked

def box10526_6_gram11 : Tree 12 := .split 8 0xb073a04153b775b4a974b374b174a174 3 4 (69739781796523) box10526_6_gram12 box10526_6_gram13
private theorem box10526_6_gram11_checked : box10526_6_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_6_gram11_run box10526_6_gram11_left_eq box10526_6_gram11_right_eq box10526_6_gram12_checked box10526_6_gram13_checked

private def box10526_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram10_right.bind (run row10526Orientation.signs 6 0xba74769191a4ba94a974a174))).map Grid.toRows)
private def box10526_6_gram16_run0 : Option (Grid 12) := box10526_6_gram16_run0Rows.map Grid.ofRows
private theorem box10526_6_gram16_run0_eq : (box10526_6_gram10_right.bind (run row10526Orientation.signs 6 0xba74769191a4ba94a974a174)) = box10526_6_gram16_run0 := by decide +kernel

private theorem box10526_6_gram16_run : box10526_6_gram10_right.bind (run row10526Orientation.signs 6 0xba74769191a4ba94a974a174) = box10526_6_gram16_run0 :=
  box10526_6_gram16_run0_eq

private def box10526_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram16_run0 0 0 3 4 (69739781796523) false).map Grid.toRows)
private def box10526_6_gram16_left : Option (Grid 12) := box10526_6_gram16_leftRows.map Grid.ofRows
private theorem box10526_6_gram16_left_eq : splitChild? row10526Orientation.signs box10526_6_gram16_run0 0 0 3 4 (69739781796523) false = box10526_6_gram16_left := by decide +kernel

private def box10526_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_6_gram16_run0 0 0 3 4 (69739781796523) true).map Grid.toRows)
private def box10526_6_gram16_right : Option (Grid 12) := box10526_6_gram16_rightRows.map Grid.ofRows
private theorem box10526_6_gram16_right_eq : splitChild? row10526Orientation.signs box10526_6_gram16_run0 0 0 3 4 (69739781796523) true = box10526_6_gram16_right := by decide +kernel

private def box10526_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram16_left.bind (run row10526Orientation.signs 6 0x607464834083607376437043))).map Grid.toRows)
private def box10526_6_gram17_run0 : Option (Grid 12) := box10526_6_gram17_run0Rows.map Grid.ofRows
private theorem box10526_6_gram17_run0_eq : (box10526_6_gram16_left.bind (run row10526Orientation.signs 6 0x607464834083607376437043)) = box10526_6_gram17_run0 := by decide +kernel

private theorem box10526_6_gram17_run : box10526_6_gram16_left.bind (run row10526Orientation.signs 6 0x607464834083607376437043) = box10526_6_gram17_run0 :=
  box10526_6_gram17_run0_eq

def box10526_6_gram17 : Tree 12 := .close 6 0x607464834083607376437043
private theorem box10526_6_gram17_checked : box10526_6_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box10526_6_gram17_run (by decide +kernel)

private def box10526_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram16_right.bind (run row10526Orientation.signs 32 0xb2a5a263b24342603240a694637460744263603242316470326076402130632042966074926360327691647061703260421093a46184b374a3746074648370434031))).map Grid.toRows)
private def box10526_6_gram18_run0 : Option (Grid 12) := box10526_6_gram18_run0Rows.map Grid.ofRows
private theorem box10526_6_gram18_run0_eq : (box10526_6_gram16_right.bind (run row10526Orientation.signs 32 0xb2a5a263b24342603240a694637460744263603242316470326076402130632042966074926360327691647061703260421093a46184b374a3746074648370434031)) = box10526_6_gram18_run0 := by decide +kernel

private def box10526_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram18_run0.bind (run row10526Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box10526_6_gram18_run32 : Option (Grid 12) := box10526_6_gram18_run32Rows.map Grid.ofRows
private theorem box10526_6_gram18_run32_eq : (box10526_6_gram18_run0.bind (run row10526Orientation.signs 1 0xb2a5)) = box10526_6_gram18_run32 := by decide +kernel

private theorem box10526_6_gram18_run : box10526_6_gram16_right.bind (run row10526Orientation.signs 33 0xb2a5a263b24342603240a694637460744263603242316470326076402130632042966074926360327691647061703260421093a46184b374a3746074648370434031) = box10526_6_gram18_run32 :=
  run_from_eq row10526Orientation.signs 32 1 0xb2a5a263b24342603240a694637460744263603242316470326076402130632042966074926360327691647061703260421093a46184b374a3746074648370434031 box10526_6_gram18_run0_eq (box10526_6_gram18_run32_eq)

def box10526_6_gram18 : Tree 12 := .close 33 0xb2a5a263b24342603240a694637460744263603242316470326076402130632042966074926360327691647061703260421093a46184b374a3746074648370434031
private theorem box10526_6_gram18_checked : box10526_6_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box10526_6_gram18_run (by decide +kernel)

def box10526_6_gram16 : Tree 12 := .split 6 0xba74769191a4ba94a974a174 3 4 (69739781796523) box10526_6_gram17 box10526_6_gram18
private theorem box10526_6_gram16_checked : box10526_6_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_6_gram16_run box10526_6_gram16_left_eq box10526_6_gram16_right_eq box10526_6_gram17_checked box10526_6_gram18_checked

def box10526_6_gram10 : Tree 12 := .split 0 0x0 4 7 (-89930292986378) box10526_6_gram11 box10526_6_gram16
private theorem box10526_6_gram10_checked : box10526_6_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_6_gram10_run box10526_6_gram10_left_eq box10526_6_gram10_right_eq box10526_6_gram11_checked box10526_6_gram16_checked

private def box10526_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram9_right.bind (run row10526Orientation.signs 19 0x70646473607376437691403164706170763074a943b8639793a4a974b3746073706376437043))).map Grid.toRows)
private def box10526_6_gram19_run0 : Option (Grid 12) := box10526_6_gram19_run0Rows.map Grid.ofRows
private theorem box10526_6_gram19_run0_eq : (box10526_6_gram9_right.bind (run row10526Orientation.signs 19 0x70646473607376437691403164706170763074a943b8639793a4a974b3746073706376437043)) = box10526_6_gram19_run0 := by decide +kernel

private theorem box10526_6_gram19_run : box10526_6_gram9_right.bind (run row10526Orientation.signs 19 0x70646473607376437691403164706170763074a943b8639793a4a974b3746073706376437043) = box10526_6_gram19_run0 :=
  box10526_6_gram19_run0_eq

def box10526_6_gram19 : Tree 12 := .close 19 0x70646473607376437691403164706170763074a943b8639793a4a974b3746073706376437043
private theorem box10526_6_gram19_checked : box10526_6_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_6_gram19_run (by decide +kernel)

def box10526_6_gram9 : Tree 12 := .split 14 0x213060323260604360324031438076b961846483a183b64381434031 4 7 (-66641564686245) box10526_6_gram10 box10526_6_gram19
private theorem box10526_6_gram9_checked : box10526_6_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_6_gram9_run box10526_6_gram9_left_eq box10526_6_gram9_right_eq box10526_6_gram10_checked box10526_6_gram19_checked

private def box10526_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram8_right.bind (run row10526Orientation.signs 32 0x60848043603240316480326064306320431060846432603232406420608480434231403132402130642043106043603242314031324021304310423140313240213043104210403132604310608442a3649340314310))).map Grid.toRows)
private def box10526_6_gram20_run0 : Option (Grid 12) := box10526_6_gram20_run0Rows.map Grid.ofRows
private theorem box10526_6_gram20_run0_eq : (box10526_6_gram8_right.bind (run row10526Orientation.signs 32 0x60848043603240316480326064306320431060846432603232406420608480434231403132402130642043106043603242314031324021304310423140313240213043104210403132604310608442a3649340314310)) = box10526_6_gram20_run0 := by decide +kernel

private def box10526_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_6_gram20_run0.bind (run row10526Orientation.signs 11 0x60848043603240316480326064306320431060846432))).map Grid.toRows)
private def box10526_6_gram20_run32 : Option (Grid 12) := box10526_6_gram20_run32Rows.map Grid.ofRows
private theorem box10526_6_gram20_run32_eq : (box10526_6_gram20_run0.bind (run row10526Orientation.signs 11 0x60848043603240316480326064306320431060846432)) = box10526_6_gram20_run32 := by decide +kernel

private theorem box10526_6_gram20_run : box10526_6_gram8_right.bind (run row10526Orientation.signs 43 0x60848043603240316480326064306320431060846432603232406420608480434231403132402130642043106043603242314031324021304310423140313240213043104210403132604310608442a3649340314310) = box10526_6_gram20_run32 :=
  run_from_eq row10526Orientation.signs 32 11 0x60848043603240316480326064306320431060846432603232406420608480434231403132402130642043106043603242314031324021304310423140313240213043104210403132604310608442a3649340314310 box10526_6_gram20_run0_eq (box10526_6_gram20_run32_eq)

def box10526_6_gram20 : Tree 12 := .close 43 0x60848043603240316480326064306320431060846432603232406420608480434231403132402130642043106043603242314031324021304310423140313240213043104210403132604310608442a3649340314310
private theorem box10526_6_gram20_checked : box10526_6_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_6_gram20_run (by decide +kernel)

def box10526_6_gram8 : Tree 12 := .split 6 0x403143104031438043104031 3 4 (92782524585318) box10526_6_gram9 box10526_6_gram20
private theorem box10526_6_gram8_checked : box10526_6_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_6_gram8_run box10526_6_gram8_left_eq box10526_6_gram8_right_eq box10526_6_gram9_checked box10526_6_gram20_checked

def box10526_6_gram0 : Tree 12 := .split 3 0x2130a0833260 4 7 (-113219021286511) box10526_6_gram1 box10526_6_gram8
private theorem box10526_6_gram0_checked : box10526_6_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_6_start = true :=
  Tree.checkToFrom_split_eq box10526_6_gram0_run box10526_6_gram0_left_eq box10526_6_gram0_right_eq box10526_6_gram1_checked box10526_6_gram8_checked

def box10526_6 : CoherenceTree 12 := .box box10526_6_gram0

theorem box10526_6_checked : box10526_6.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10526_6_gram0)
    box10526_6_start_eq box10526_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10526_5_start : Option (Grid 12) := box10526_5_startRows.map Grid.ofRows
private theorem box10526_5_start_eq : (some (angleStart row10526Pattern row10526Cuts (205635062673177, 206004498580110))) = box10526_5_start := by decide +kernel

private def box10526_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_start.bind (run row10526Orientation.signs 2 0x21303260))).map Grid.toRows)
private def box10526_5_gram0_run0 : Option (Grid 12) := box10526_5_gram0_run0Rows.map Grid.ofRows
private theorem box10526_5_gram0_run0_eq : (box10526_5_start.bind (run row10526Orientation.signs 2 0x21303260)) = box10526_5_gram0_run0 := by decide +kernel

private theorem box10526_5_gram0_run : box10526_5_start.bind (run row10526Orientation.signs 2 0x21303260) = box10526_5_gram0_run0 :=
  box10526_5_gram0_run0_eq

private def box10526_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram0_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box10526_5_gram0_left : Option (Grid 12) := box10526_5_gram0_leftRows.map Grid.ofRows
private theorem box10526_5_gram0_left_eq : splitChild? row10526Orientation.signs box10526_5_gram0_run0 0 0 4 7 (-112494026408898) false = box10526_5_gram0_left := by decide +kernel

private def box10526_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram0_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box10526_5_gram0_right : Option (Grid 12) := box10526_5_gram0_rightRows.map Grid.ofRows
private theorem box10526_5_gram0_right_eq : splitChild? row10526Orientation.signs box10526_5_gram0_run0 0 0 4 7 (-112494026408898) true = box10526_5_gram0_right := by decide +kernel

private def box10526_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram0_left.bind (run row10526Orientation.signs 2 0x75b44371))).map Grid.toRows)
private def box10526_5_gram1_run0 : Option (Grid 12) := box10526_5_gram1_run0Rows.map Grid.ofRows
private theorem box10526_5_gram1_run0_eq : (box10526_5_gram0_left.bind (run row10526Orientation.signs 2 0x75b44371)) = box10526_5_gram1_run0 := by decide +kernel

private theorem box10526_5_gram1_run : box10526_5_gram0_left.bind (run row10526Orientation.signs 2 0x75b44371) = box10526_5_gram1_run0 :=
  box10526_5_gram1_run0_eq

private def box10526_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram1_run0 0 0 3 4 (89912503218963) false).map Grid.toRows)
private def box10526_5_gram1_left : Option (Grid 12) := box10526_5_gram1_leftRows.map Grid.ofRows
private theorem box10526_5_gram1_left_eq : splitChild? row10526Orientation.signs box10526_5_gram1_run0 0 0 3 4 (89912503218963) false = box10526_5_gram1_left := by decide +kernel

private def box10526_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram1_run0 0 0 3 4 (89912503218963) true).map Grid.toRows)
private def box10526_5_gram1_right : Option (Grid 12) := box10526_5_gram1_rightRows.map Grid.ofRows
private theorem box10526_5_gram1_right_eq : splitChild? row10526Orientation.signs box10526_5_gram1_run0 0 0 3 4 (89912503218963) true = box10526_5_gram1_right := by decide +kernel

private def box10526_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram1_left.bind (run row10526Orientation.signs 16 0xb374b18343802130a0414031438032606084b3746483a1834031438081434031))).map Grid.toRows)
private def box10526_5_gram2_run0 : Option (Grid 12) := box10526_5_gram2_run0Rows.map Grid.ofRows
private theorem box10526_5_gram2_run0_eq : (box10526_5_gram1_left.bind (run row10526Orientation.signs 16 0xb374b18343802130a0414031438032606084b3746483a1834031438081434031)) = box10526_5_gram2_run0 := by decide +kernel

private theorem box10526_5_gram2_run : box10526_5_gram1_left.bind (run row10526Orientation.signs 16 0xb374b18343802130a0414031438032606084b3746483a1834031438081434031) = box10526_5_gram2_run0 :=
  box10526_5_gram2_run0_eq

private def box10526_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram2_run0 0 0 4 7 (-141636389076597) false).map Grid.toRows)
private def box10526_5_gram2_left : Option (Grid 12) := box10526_5_gram2_leftRows.map Grid.ofRows
private theorem box10526_5_gram2_left_eq : splitChild? row10526Orientation.signs box10526_5_gram2_run0 0 0 4 7 (-141636389076597) false = box10526_5_gram2_left := by decide +kernel

private def box10526_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram2_run0 0 0 4 7 (-141636389076597) true).map Grid.toRows)
private def box10526_5_gram2_right : Option (Grid 12) := box10526_5_gram2_rightRows.map Grid.ofRows
private theorem box10526_5_gram2_right_eq : splitChild? row10526Orientation.signs box10526_5_gram2_run0 0 0 4 7 (-141636389076597) true = box10526_5_gram2_right := by decide +kernel

private def box10526_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174))).map Grid.toRows)
private def box10526_5_gram3_run0 : Option (Grid 12) := box10526_5_gram3_run0Rows.map Grid.ofRows
private theorem box10526_5_gram3_run0_eq : (box10526_5_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174)) = box10526_5_gram3_run0 := by decide +kernel

private theorem box10526_5_gram3_run : box10526_5_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174) = box10526_5_gram3_run0 :=
  box10526_5_gram3_run0_eq

def box10526_5_gram3 : Tree 12 := .close 3 0x83b1b374b174
private theorem box10526_5_gram3_checked : box10526_5_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_5_gram3_run (by decide +kernel)

private def box10526_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974))).map Grid.toRows)
private def box10526_5_gram4_run0 : Option (Grid 12) := box10526_5_gram4_run0Rows.map Grid.ofRows
private theorem box10526_5_gram4_run0_eq : (box10526_5_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974)) = box10526_5_gram4_run0 := by decide +kernel

private theorem box10526_5_gram4_run : box10526_5_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974) = box10526_5_gram4_run0 :=
  box10526_5_gram4_run0_eq

private def box10526_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram4_run0 0 0 3 4 (68172566154564) false).map Grid.toRows)
private def box10526_5_gram4_left : Option (Grid 12) := box10526_5_gram4_leftRows.map Grid.ofRows
private theorem box10526_5_gram4_left_eq : splitChild? row10526Orientation.signs box10526_5_gram4_run0 0 0 3 4 (68172566154564) false = box10526_5_gram4_left := by decide +kernel

private def box10526_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram4_run0 0 0 3 4 (68172566154564) true).map Grid.toRows)
private def box10526_5_gram4_right : Option (Grid 12) := box10526_5_gram4_rightRows.map Grid.ofRows
private theorem box10526_5_gram4_right_eq : splitChild? row10526Orientation.signs box10526_5_gram4_run0 0 0 3 4 (68172566154564) true = box10526_5_gram4_right := by decide +kernel

private def box10526_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram4_left.bind (run row10526Orientation.signs 32 0x60426432603242b0b2403240b4204286b2a5b0a564a382a3a043506282a042a0a260ba40a840a620a3b7a2b565a3b043a04360324380ba40b240324053b74296a6946084b374b0746483708392638743b043a04380434380421093b440838043))).map Grid.toRows)
private def box10526_5_gram5_run0 : Option (Grid 12) := box10526_5_gram5_run0Rows.map Grid.ofRows
private theorem box10526_5_gram5_run0_eq : (box10526_5_gram4_left.bind (run row10526Orientation.signs 32 0x60426432603242b0b2403240b4204286b2a5b0a564a382a3a043506282a042a0a260ba40a840a620a3b7a2b565a3b043a04360324380ba40b240324053b74296a6946084b374b0746483708392638743b043a04380434380421093b440838043)) = box10526_5_gram5_run0 := by decide +kernel

private def box10526_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram5_run0.bind (run row10526Orientation.signs 16 0x60426432603242b0b2403240b4204286b2a5b0a564a382a3a043506282a042a0))).map Grid.toRows)
private def box10526_5_gram5_run32 : Option (Grid 12) := box10526_5_gram5_run32Rows.map Grid.ofRows
private theorem box10526_5_gram5_run32_eq : (box10526_5_gram5_run0.bind (run row10526Orientation.signs 16 0x60426432603242b0b2403240b4204286b2a5b0a564a382a3a043506282a042a0)) = box10526_5_gram5_run32 := by decide +kernel

private theorem box10526_5_gram5_run : box10526_5_gram4_left.bind (run row10526Orientation.signs 48 0x60426432603242b0b2403240b4204286b2a5b0a564a382a3a043506282a042a0a260ba40a840a620a3b7a2b565a3b043a04360324380ba40b240324053b74296a6946084b374b0746483708392638743b043a04380434380421093b440838043) = box10526_5_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 16 0x60426432603242b0b2403240b4204286b2a5b0a564a382a3a043506282a042a0a260ba40a840a620a3b7a2b565a3b043a04360324380ba40b240324053b74296a6946084b374b0746483708392638743b043a04380434380421093b440838043 box10526_5_gram5_run0_eq (box10526_5_gram5_run32_eq)

def box10526_5_gram5 : Tree 12 := .close 48 0x60426432603242b0b2403240b4204286b2a5b0a564a382a3a043506282a042a0a260ba40a840a620a3b7a2b565a3b043a04360324380ba40b240324053b74296a6946084b374b0746483708392638743b043a04380434380421093b440838043
private theorem box10526_5_gram5_checked : box10526_5_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_5_gram5_run (by decide +kernel)

private def box10526_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram4_right.bind (run row10526Orientation.signs 32 0xb05454a3506254b0b480534060b8a3b753b450b4ba94b05465a354a3a653506254b0b480ba405340a3b7b0a550b465a354a35062b480ba40534065a354a3a04350625340a3b765a354a35062ba40a3b765a3b643b043ba4053b7a687a6946084b374b07464838743b043a043804370434031))).map Grid.toRows)
private def box10526_5_gram6_run0 : Option (Grid 12) := box10526_5_gram6_run0Rows.map Grid.ofRows
private theorem box10526_5_gram6_run0_eq : (box10526_5_gram4_right.bind (run row10526Orientation.signs 32 0xb05454a3506254b0b480534060b8a3b753b450b4ba94b05465a354a3a653506254b0b480ba405340a3b7b0a550b465a354a35062b480ba40534065a354a3a04350625340a3b765a354a35062ba40a3b765a3b643b043ba4053b7a687a6946084b374b07464838743b043a043804370434031)) = box10526_5_gram6_run0 := by decide +kernel

private def box10526_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram6_run0.bind (run row10526Orientation.signs 25 0xb05454a3506254b0b480534060b8a3b753b450b4ba94b05465a354a3a653506254b0b480ba405340a3b7b0a550b465a354a3))).map Grid.toRows)
private def box10526_5_gram6_run32 : Option (Grid 12) := box10526_5_gram6_run32Rows.map Grid.ofRows
private theorem box10526_5_gram6_run32_eq : (box10526_5_gram6_run0.bind (run row10526Orientation.signs 25 0xb05454a3506254b0b480534060b8a3b753b450b4ba94b05465a354a3a653506254b0b480ba405340a3b7b0a550b465a354a3)) = box10526_5_gram6_run32 := by decide +kernel

private theorem box10526_5_gram6_run : box10526_5_gram4_right.bind (run row10526Orientation.signs 57 0xb05454a3506254b0b480534060b8a3b753b450b4ba94b05465a354a3a653506254b0b480ba405340a3b7b0a550b465a354a35062b480ba40534065a354a3a04350625340a3b765a354a35062ba40a3b765a3b643b043ba4053b7a687a6946084b374b07464838743b043a043804370434031) = box10526_5_gram6_run32 :=
  run_from_eq row10526Orientation.signs 32 25 0xb05454a3506254b0b480534060b8a3b753b450b4ba94b05465a354a3a653506254b0b480ba405340a3b7b0a550b465a354a35062b480ba40534065a354a3a04350625340a3b765a354a35062ba40a3b765a3b643b043ba4053b7a687a6946084b374b07464838743b043a043804370434031 box10526_5_gram6_run0_eq (box10526_5_gram6_run32_eq)

def box10526_5_gram6 : Tree 12 := .close 57 0xb05454a3506254b0b480534060b8a3b753b450b4ba94b05465a354a3a653506254b0b480ba405340a3b7b0a550b465a354a35062b480ba40534065a354a3a04350625340a3b765a354a35062ba40a3b765a3b643b043ba4053b7a687a6946084b374b07464838743b043a043804370434031
private theorem box10526_5_gram6_checked : box10526_5_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_5_gram6_run (by decide +kernel)

def box10526_5_gram4 : Tree 12 := .split 3 0x54a7ba94a974 3 4 (68172566154564) box10526_5_gram5 box10526_5_gram6
private theorem box10526_5_gram4_checked : box10526_5_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_5_gram4_run box10526_5_gram4_left_eq box10526_5_gram4_right_eq box10526_5_gram5_checked box10526_5_gram6_checked

def box10526_5_gram2 : Tree 12 := .split 16 0xb374b18343802130a0414031438032606084b3746483a1834031438081434031 4 7 (-141636389076597) box10526_5_gram3 box10526_5_gram4
private theorem box10526_5_gram2_checked : box10526_5_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_5_gram2_run box10526_5_gram2_left_eq box10526_5_gram2_right_eq box10526_5_gram3_checked box10526_5_gram4_checked

private def box10526_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram1_right.bind (run row10526Orientation.signs 32 0x312032a8a3b782962196a2b591b4ba946184b483b18381439871ba40a840b240923043104210b9a7a097ba87648791b471b490b470b490a4ba94a9749374817487b374b3b483b183b0738143b043a0438043704340314310b37442a34031))).map Grid.toRows)
private def box10526_5_gram7_run0 : Option (Grid 12) := box10526_5_gram7_run0Rows.map Grid.ofRows
private theorem box10526_5_gram7_run0_eq : (box10526_5_gram1_right.bind (run row10526Orientation.signs 32 0x312032a8a3b782962196a2b591b4ba946184b483b18381439871ba40a840b240923043104210b9a7a097ba87648791b471b490b470b490a4ba94a9749374817487b374b3b483b183b0738143b043a0438043704340314310b37442a34031)) = box10526_5_gram7_run0 := by decide +kernel

private def box10526_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram7_run0.bind (run row10526Orientation.signs 15 0x312032a8a3b782962196a2b591b4ba946184b483b18381439871ba40a840))).map Grid.toRows)
private def box10526_5_gram7_run32 : Option (Grid 12) := box10526_5_gram7_run32Rows.map Grid.ofRows
private theorem box10526_5_gram7_run32_eq : (box10526_5_gram7_run0.bind (run row10526Orientation.signs 15 0x312032a8a3b782962196a2b591b4ba946184b483b18381439871ba40a840)) = box10526_5_gram7_run32 := by decide +kernel

private theorem box10526_5_gram7_run : box10526_5_gram1_right.bind (run row10526Orientation.signs 47 0x312032a8a3b782962196a2b591b4ba946184b483b18381439871ba40a840b240923043104210b9a7a097ba87648791b471b490b470b490a4ba94a9749374817487b374b3b483b183b0738143b043a0438043704340314310b37442a34031) = box10526_5_gram7_run32 :=
  run_from_eq row10526Orientation.signs 32 15 0x312032a8a3b782962196a2b591b4ba946184b483b18381439871ba40a840b240923043104210b9a7a097ba87648791b471b490b470b490a4ba94a9749374817487b374b3b483b183b0738143b043a0438043704340314310b37442a34031 box10526_5_gram7_run0_eq (box10526_5_gram7_run32_eq)

def box10526_5_gram7 : Tree 12 := .close 47 0x312032a8a3b782962196a2b591b4ba946184b483b18381439871ba40a840b240923043104210b9a7a097ba87648791b471b490b470b490a4ba94a9749374817487b374b3b483b183b0738143b043a0438043704340314310b37442a34031
private theorem box10526_5_gram7_checked : box10526_5_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_5_gram7_run (by decide +kernel)

def box10526_5_gram1 : Tree 12 := .split 2 0x75b44371 3 4 (89912503218963) box10526_5_gram2 box10526_5_gram7
private theorem box10526_5_gram1_checked : box10526_5_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_5_gram1_run box10526_5_gram1_left_eq box10526_5_gram1_right_eq box10526_5_gram2_checked box10526_5_gram7_checked

private def box10526_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram0_right.bind (run row10526Orientation.signs 8 0x43104031438043104031438040314380))).map Grid.toRows)
private def box10526_5_gram8_run0 : Option (Grid 12) := box10526_5_gram8_run0Rows.map Grid.ofRows
private theorem box10526_5_gram8_run0_eq : (box10526_5_gram0_right.bind (run row10526Orientation.signs 8 0x43104031438043104031438040314380)) = box10526_5_gram8_run0 := by decide +kernel

private theorem box10526_5_gram8_run : box10526_5_gram0_right.bind (run row10526Orientation.signs 8 0x43104031438043104031438040314380) = box10526_5_gram8_run0 :=
  box10526_5_gram8_run0_eq

private def box10526_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram8_run0 0 0 3 4 (91899337755125) false).map Grid.toRows)
private def box10526_5_gram8_left : Option (Grid 12) := box10526_5_gram8_leftRows.map Grid.ofRows
private theorem box10526_5_gram8_left_eq : splitChild? row10526Orientation.signs box10526_5_gram8_run0 0 0 3 4 (91899337755125) false = box10526_5_gram8_left := by decide +kernel

private def box10526_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram8_run0 0 0 3 4 (91899337755125) true).map Grid.toRows)
private def box10526_5_gram8_right : Option (Grid 12) := box10526_5_gram8_rightRows.map Grid.ofRows
private theorem box10526_5_gram8_right_eq : splitChild? row10526Orientation.signs box10526_5_gram8_run0 0 0 3 4 (91899337755125) true = box10526_5_gram8_right := by decide +kernel

private def box10526_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram8_left.bind (run row10526Orientation.signs 18 0x21307063438032606032769140314380326076b9b384618460846483a183b64381434031))).map Grid.toRows)
private def box10526_5_gram9_run0 : Option (Grid 12) := box10526_5_gram9_run0Rows.map Grid.ofRows
private theorem box10526_5_gram9_run0_eq : (box10526_5_gram8_left.bind (run row10526Orientation.signs 18 0x21307063438032606032769140314380326076b9b384618460846483a183b64381434031)) = box10526_5_gram9_run0 := by decide +kernel

private theorem box10526_5_gram9_run : box10526_5_gram8_left.bind (run row10526Orientation.signs 18 0x21307063438032606032769140314380326076b9b384618460846483a183b64381434031) = box10526_5_gram9_run0 :=
  box10526_5_gram9_run0_eq

private def box10526_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram9_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box10526_5_gram9_left : Option (Grid 12) := box10526_5_gram9_leftRows.map Grid.ofRows
private theorem box10526_5_gram9_left_eq : splitChild? row10526Orientation.signs box10526_5_gram9_run0 0 0 4 7 (-65738790323292) false = box10526_5_gram9_left := by decide +kernel

private def box10526_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram9_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box10526_5_gram9_right : Option (Grid 12) := box10526_5_gram9_rightRows.map Grid.ofRows
private theorem box10526_5_gram9_right_eq : splitChild? row10526Orientation.signs box10526_5_gram9_run0 0 0 4 7 (-65738790323292) true = box10526_5_gram9_right := by decide +kernel

private theorem box10526_5_gram10_run : box10526_5_gram9_left.bind (run row10526Orientation.signs 0 0x0) = box10526_5_gram9_left :=
  run_from_zero row10526Orientation.signs 0 box10526_5_gram9_left

private def box10526_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram9_left 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box10526_5_gram10_left : Option (Grid 12) := box10526_5_gram10_leftRows.map Grid.ofRows
private theorem box10526_5_gram10_left_eq : splitChild? row10526Orientation.signs box10526_5_gram9_left 0 0 4 7 (-89116408366095) false = box10526_5_gram10_left := by decide +kernel

private def box10526_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram9_left 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box10526_5_gram10_right : Option (Grid 12) := box10526_5_gram10_rightRows.map Grid.ofRows
private theorem box10526_5_gram10_right_eq : splitChild? row10526Orientation.signs box10526_5_gram9_left 0 0 4 7 (-89116408366095) true = box10526_5_gram10_right := by decide +kernel

private def box10526_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram10_left.bind (run row10526Orientation.signs 14 0xba74ba94b9a7ba94b073a041b9a775b491a4ba94a974a17470838743))).map Grid.toRows)
private def box10526_5_gram11_run0 : Option (Grid 12) := box10526_5_gram11_run0Rows.map Grid.ofRows
private theorem box10526_5_gram11_run0_eq : (box10526_5_gram10_left.bind (run row10526Orientation.signs 14 0xba74ba94b9a7ba94b073a041b9a775b491a4ba94a974a17470838743)) = box10526_5_gram11_run0 := by decide +kernel

private theorem box10526_5_gram11_run : box10526_5_gram10_left.bind (run row10526Orientation.signs 14 0xba74ba94b9a7ba94b073a041b9a775b491a4ba94a974a17470838743) = box10526_5_gram11_run0 :=
  box10526_5_gram11_run0_eq

private def box10526_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram11_run0 0 0 3 4 (68935834562411) false).map Grid.toRows)
private def box10526_5_gram11_left : Option (Grid 12) := box10526_5_gram11_leftRows.map Grid.ofRows
private theorem box10526_5_gram11_left_eq : splitChild? row10526Orientation.signs box10526_5_gram11_run0 0 0 3 4 (68935834562411) false = box10526_5_gram11_left := by decide +kernel

private def box10526_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram11_run0 0 0 3 4 (68935834562411) true).map Grid.toRows)
private def box10526_5_gram11_right : Option (Grid 12) := box10526_5_gram11_rightRows.map Grid.ofRows
private theorem box10526_5_gram11_right_eq : splitChild? row10526Orientation.signs box10526_5_gram11_run0 0 0 3 4 (68935834562411) true = box10526_5_gram11_right := by decide +kernel

private def box10526_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram11_left.bind (run row10526Orientation.signs 32 0x20a882b782a672a6a2b572b5b2a5a69482a3a26372638743a6437643b243a04343806470a840874032406320a39742969376a694b38460849374a07464739263a04380437043769143809260421093a490a461846084a3746483408381437143a04380434031))).map Grid.toRows)
private def box10526_5_gram12_run0 : Option (Grid 12) := box10526_5_gram12_run0Rows.map Grid.ofRows
private theorem box10526_5_gram12_run0_eq : (box10526_5_gram11_left.bind (run row10526Orientation.signs 32 0x20a882b782a672a6a2b572b5b2a5a69482a3a26372638743a6437643b243a04343806470a840874032406320a39742969376a694b38460849374a07464739263a04380437043769143809260421093a490a461846084a3746483408381437143a04380434031)) = box10526_5_gram12_run0 := by decide +kernel

private def box10526_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram12_run0.bind (run row10526Orientation.signs 19 0x20a882b782a672a6a2b572b5b2a5a69482a3a26372638743a6437643b243a04343806470a840))).map Grid.toRows)
private def box10526_5_gram12_run32 : Option (Grid 12) := box10526_5_gram12_run32Rows.map Grid.ofRows
private theorem box10526_5_gram12_run32_eq : (box10526_5_gram12_run0.bind (run row10526Orientation.signs 19 0x20a882b782a672a6a2b572b5b2a5a69482a3a26372638743a6437643b243a04343806470a840)) = box10526_5_gram12_run32 := by decide +kernel

private theorem box10526_5_gram12_run : box10526_5_gram11_left.bind (run row10526Orientation.signs 51 0x20a882b782a672a6a2b572b5b2a5a69482a3a26372638743a6437643b243a04343806470a840874032406320a39742969376a694b38460849374a07464739263a04380437043769143809260421093a490a461846084a3746483408381437143a04380434031) = box10526_5_gram12_run32 :=
  run_from_eq row10526Orientation.signs 32 19 0x20a882b782a672a6a2b572b5b2a5a69482a3a26372638743a6437643b243a04343806470a840874032406320a39742969376a694b38460849374a07464739263a04380437043769143809260421093a490a461846084a3746483408381437143a04380434031 box10526_5_gram12_run0_eq (box10526_5_gram12_run32_eq)

def box10526_5_gram12 : Tree 12 := .close 51 0x20a882b782a672a6a2b572b5b2a5a69482a3a26372638743a6437643b243a04343806470a840874032406320a39742969376a694b38460849374a07464739263a04380437043769143809260421093a490a461846084a3746483408381437143a04380434031
private theorem box10526_5_gram12_checked : box10526_5_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box10526_5_gram12_run (by decide +kernel)

private def box10526_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram11_right.bind (run row10526Orientation.signs 20 0x6032326060323260603232606032326053a8b18360436032a84070b46184b3746483b043a0434031))).map Grid.toRows)
private def box10526_5_gram13_run0 : Option (Grid 12) := box10526_5_gram13_run0Rows.map Grid.ofRows
private theorem box10526_5_gram13_run0_eq : (box10526_5_gram11_right.bind (run row10526Orientation.signs 20 0x6032326060323260603232606032326053a8b18360436032a84070b46184b3746483b043a0434031)) = box10526_5_gram13_run0 := by decide +kernel

private theorem box10526_5_gram13_run : box10526_5_gram11_right.bind (run row10526Orientation.signs 20 0x6032326060323260603232606032326053a8b18360436032a84070b46184b3746483b043a0434031) = box10526_5_gram13_run0 :=
  box10526_5_gram13_run0_eq

private def box10526_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram13_run0 0 0 4 7 (-100805217387497) false).map Grid.toRows)
private def box10526_5_gram13_left : Option (Grid 12) := box10526_5_gram13_leftRows.map Grid.ofRows
private theorem box10526_5_gram13_left_eq : splitChild? row10526Orientation.signs box10526_5_gram13_run0 0 0 4 7 (-100805217387497) false = box10526_5_gram13_left := by decide +kernel

private def box10526_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram13_run0 0 0 4 7 (-100805217387497) true).map Grid.toRows)
private def box10526_5_gram13_right : Option (Grid 12) := box10526_5_gram13_rightRows.map Grid.ofRows
private theorem box10526_5_gram13_right_eq : splitChild? row10526Orientation.signs box10526_5_gram13_run0 0 0 4 7 (-100805217387497) true = box10526_5_gram13_right := by decide +kernel

private def box10526_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram13_left.bind (run row10526Orientation.signs 32 0xb05454a3506254b0b480534060b8a3b7b0a550b4ba9465a354a3a0435062b691b4805340613050b9a3b7b9a7b0a591a4ba9465a354a3a0435062534095baa3b7b9a7ba9465a35062534065a35062a3b7b9a7a197ba9465a3b183a143a3b753b7b9a795a754a775b490a4ba94a694ba74a974b374))).map Grid.toRows)
private def box10526_5_gram14_run0 : Option (Grid 12) := box10526_5_gram14_run0Rows.map Grid.ofRows
private theorem box10526_5_gram14_run0_eq : (box10526_5_gram13_left.bind (run row10526Orientation.signs 32 0xb05454a3506254b0b480534060b8a3b7b0a550b4ba9465a354a3a0435062b691b4805340613050b9a3b7b9a7b0a591a4ba9465a354a3a0435062534095baa3b7b9a7ba9465a35062534065a35062a3b7b9a7a197ba9465a3b183a143a3b753b7b9a795a754a775b490a4ba94a694ba74a974b374)) = box10526_5_gram14_run0 := by decide +kernel

private def box10526_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram14_run0.bind (run row10526Orientation.signs 26 0xb05454a3506254b0b480534060b8a3b7b0a550b4ba9465a354a3a0435062b691b4805340613050b9a3b7b9a7b0a591a4ba9465a3))).map Grid.toRows)
private def box10526_5_gram14_run32 : Option (Grid 12) := box10526_5_gram14_run32Rows.map Grid.ofRows
private theorem box10526_5_gram14_run32_eq : (box10526_5_gram14_run0.bind (run row10526Orientation.signs 26 0xb05454a3506254b0b480534060b8a3b7b0a550b4ba9465a354a3a0435062b691b4805340613050b9a3b7b9a7b0a591a4ba9465a3)) = box10526_5_gram14_run32 := by decide +kernel

private theorem box10526_5_gram14_run : box10526_5_gram13_left.bind (run row10526Orientation.signs 58 0xb05454a3506254b0b480534060b8a3b7b0a550b4ba9465a354a3a0435062b691b4805340613050b9a3b7b9a7b0a591a4ba9465a354a3a0435062534095baa3b7b9a7ba9465a35062534065a35062a3b7b9a7a197ba9465a3b183a143a3b753b7b9a795a754a775b490a4ba94a694ba74a974b374) = box10526_5_gram14_run32 :=
  run_from_eq row10526Orientation.signs 32 26 0xb05454a3506254b0b480534060b8a3b7b0a550b4ba9465a354a3a0435062b691b4805340613050b9a3b7b9a7b0a591a4ba9465a354a3a0435062534095baa3b7b9a7ba9465a35062534065a35062a3b7b9a7a197ba9465a3b183a143a3b753b7b9a795a754a775b490a4ba94a694ba74a974b374 box10526_5_gram14_run0_eq (box10526_5_gram14_run32_eq)

def box10526_5_gram14 : Tree 12 := .close 58 0xb05454a3506254b0b480534060b8a3b7b0a550b4ba9465a354a3a0435062b691b4805340613050b9a3b7b9a7b0a591a4ba9465a354a3a0435062534095baa3b7b9a7ba9465a35062534065a35062a3b7b9a7a197ba9465a3b183a143a3b753b7b9a795a754a775b490a4ba94a694ba74a974b374
private theorem box10526_5_gram14_checked : box10526_5_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box10526_5_gram14_run (by decide +kernel)

private def box10526_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram13_right.bind (run row10526Orientation.signs 32 0x726442636472436272b142b07260b2403240b420427672b5b2a5ba946084b0626032b6917691b29172914231729064706170a2609260324021304210b9a74296ba94a69461846084926360327691647061709260326076402130b9a7b2a593a491a490a4ba74a974a374b174a174a074607471437043769132606130))).map Grid.toRows)
private def box10526_5_gram15_run0 : Option (Grid 12) := box10526_5_gram15_run0Rows.map Grid.ofRows
private theorem box10526_5_gram15_run0_eq : (box10526_5_gram13_right.bind (run row10526Orientation.signs 32 0x726442636472436272b142b07260b2403240b420427672b5b2a5ba946084b0626032b6917691b29172914231729064706170a2609260324021304210b9a74296ba94a69461846084926360327691647061709260326076402130b9a7b2a593a491a490a4ba74a974a374b174a174a074607471437043769132606130)) = box10526_5_gram15_run0 := by decide +kernel

private def box10526_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram15_run0.bind (run row10526Orientation.signs 30 0x726442636472436272b142b07260b2403240b420427672b5b2a5ba946084b0626032b6917691b29172914231729064706170a2609260324021304210))).map Grid.toRows)
private def box10526_5_gram15_run32 : Option (Grid 12) := box10526_5_gram15_run32Rows.map Grid.ofRows
private theorem box10526_5_gram15_run32_eq : (box10526_5_gram15_run0.bind (run row10526Orientation.signs 30 0x726442636472436272b142b07260b2403240b420427672b5b2a5ba946084b0626032b6917691b29172914231729064706170a2609260324021304210)) = box10526_5_gram15_run32 := by decide +kernel

private theorem box10526_5_gram15_run : box10526_5_gram13_right.bind (run row10526Orientation.signs 62 0x726442636472436272b142b07260b2403240b420427672b5b2a5ba946084b0626032b6917691b29172914231729064706170a2609260324021304210b9a74296ba94a69461846084926360327691647061709260326076402130b9a7b2a593a491a490a4ba74a974a374b174a174a074607471437043769132606130) = box10526_5_gram15_run32 :=
  run_from_eq row10526Orientation.signs 32 30 0x726442636472436272b142b07260b2403240b420427672b5b2a5ba946084b0626032b6917691b29172914231729064706170a2609260324021304210b9a74296ba94a69461846084926360327691647061709260326076402130b9a7b2a593a491a490a4ba74a974a374b174a174a074607471437043769132606130 box10526_5_gram15_run0_eq (box10526_5_gram15_run32_eq)

def box10526_5_gram15 : Tree 12 := .close 62 0x726442636472436272b142b07260b2403240b420427672b5b2a5ba946084b0626032b6917691b29172914231729064706170a2609260324021304210b9a74296ba94a69461846084926360327691647061709260326076402130b9a7b2a593a491a490a4ba74a974a374b174a174a074607471437043769132606130
private theorem box10526_5_gram15_checked : box10526_5_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box10526_5_gram15_run (by decide +kernel)

def box10526_5_gram13 : Tree 12 := .split 20 0x6032326060323260603232606032326053a8b18360436032a84070b46184b3746483b043a0434031 4 7 (-100805217387497) box10526_5_gram14 box10526_5_gram15
private theorem box10526_5_gram13_checked : box10526_5_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box10526_5_gram13_run box10526_5_gram13_left_eq box10526_5_gram13_right_eq box10526_5_gram14_checked box10526_5_gram15_checked

def box10526_5_gram11 : Tree 12 := .split 14 0xba74ba94b9a7ba94b073a041b9a775b491a4ba94a974a17470838743 3 4 (68935834562411) box10526_5_gram12 box10526_5_gram13
private theorem box10526_5_gram11_checked : box10526_5_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_5_gram11_run box10526_5_gram11_left_eq box10526_5_gram11_right_eq box10526_5_gram12_checked box10526_5_gram13_checked

private def box10526_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram10_right.bind (run row10526Orientation.signs 5 0xba74b073ba94a974b374))).map Grid.toRows)
private def box10526_5_gram16_run0 : Option (Grid 12) := box10526_5_gram16_run0Rows.map Grid.ofRows
private theorem box10526_5_gram16_run0_eq : (box10526_5_gram10_right.bind (run row10526Orientation.signs 5 0xba74b073ba94a974b374)) = box10526_5_gram16_run0 := by decide +kernel

private theorem box10526_5_gram16_run : box10526_5_gram10_right.bind (run row10526Orientation.signs 5 0xba74b073ba94a974b374) = box10526_5_gram16_run0 :=
  box10526_5_gram16_run0_eq

private def box10526_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram16_run0 0 0 3 4 (68935834562411) false).map Grid.toRows)
private def box10526_5_gram16_left : Option (Grid 12) := box10526_5_gram16_leftRows.map Grid.ofRows
private theorem box10526_5_gram16_left_eq : splitChild? row10526Orientation.signs box10526_5_gram16_run0 0 0 3 4 (68935834562411) false = box10526_5_gram16_left := by decide +kernel

private def box10526_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_5_gram16_run0 0 0 3 4 (68935834562411) true).map Grid.toRows)
private def box10526_5_gram16_right : Option (Grid 12) := box10526_5_gram16_rightRows.map Grid.ofRows
private theorem box10526_5_gram16_right_eq : splitChild? row10526Orientation.signs box10526_5_gram16_run0 0 0 3 4 (68935834562411) true = box10526_5_gram16_right := by decide +kernel

private def box10526_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram16_left.bind (run row10526Orientation.signs 5 0x60744083607376437043))).map Grid.toRows)
private def box10526_5_gram17_run0 : Option (Grid 12) := box10526_5_gram17_run0Rows.map Grid.ofRows
private theorem box10526_5_gram17_run0_eq : (box10526_5_gram16_left.bind (run row10526Orientation.signs 5 0x60744083607376437043)) = box10526_5_gram17_run0 := by decide +kernel

private theorem box10526_5_gram17_run : box10526_5_gram16_left.bind (run row10526Orientation.signs 5 0x60744083607376437043) = box10526_5_gram17_run0 :=
  box10526_5_gram17_run0_eq

def box10526_5_gram17 : Tree 12 := .close 5 0x60744083607376437043
private theorem box10526_5_gram17_checked : box10526_5_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box10526_5_gram17_run (by decide +kernel)

private def box10526_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram16_right.bind (run row10526Orientation.signs 29 0xb420b2a5b074a2634263b24342313260213063204296a6946074926360327691647061703260421093a46184a374607464837143b04370434031))).map Grid.toRows)
private def box10526_5_gram18_run0 : Option (Grid 12) := box10526_5_gram18_run0Rows.map Grid.ofRows
private theorem box10526_5_gram18_run0_eq : (box10526_5_gram16_right.bind (run row10526Orientation.signs 29 0xb420b2a5b074a2634263b24342313260213063204296a6946074926360327691647061703260421093a46184a374607464837143b04370434031)) = box10526_5_gram18_run0 := by decide +kernel

private theorem box10526_5_gram18_run : box10526_5_gram16_right.bind (run row10526Orientation.signs 29 0xb420b2a5b074a2634263b24342313260213063204296a6946074926360327691647061703260421093a46184a374607464837143b04370434031) = box10526_5_gram18_run0 :=
  box10526_5_gram18_run0_eq

def box10526_5_gram18 : Tree 12 := .close 29 0xb420b2a5b074a2634263b24342313260213063204296a6946074926360327691647061703260421093a46184a374607464837143b04370434031
private theorem box10526_5_gram18_checked : box10526_5_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box10526_5_gram18_run (by decide +kernel)

def box10526_5_gram16 : Tree 12 := .split 5 0xba74b073ba94a974b374 3 4 (68935834562411) box10526_5_gram17 box10526_5_gram18
private theorem box10526_5_gram16_checked : box10526_5_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_5_gram16_run box10526_5_gram16_left_eq box10526_5_gram16_right_eq box10526_5_gram17_checked box10526_5_gram18_checked

def box10526_5_gram10 : Tree 12 := .split 0 0x0 4 7 (-89116408366095) box10526_5_gram11 box10526_5_gram16
private theorem box10526_5_gram10_checked : box10526_5_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_5_gram10_run box10526_5_gram10_left_eq box10526_5_gram10_right_eq box10526_5_gram11_checked box10526_5_gram16_checked

private def box10526_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram9_right.bind (run row10526Orientation.signs 12 0x7643769164707630613074a9639793a4a974607476437043))).map Grid.toRows)
private def box10526_5_gram19_run0 : Option (Grid 12) := box10526_5_gram19_run0Rows.map Grid.ofRows
private theorem box10526_5_gram19_run0_eq : (box10526_5_gram9_right.bind (run row10526Orientation.signs 12 0x7643769164707630613074a9639793a4a974607476437043)) = box10526_5_gram19_run0 := by decide +kernel

private theorem box10526_5_gram19_run : box10526_5_gram9_right.bind (run row10526Orientation.signs 12 0x7643769164707630613074a9639793a4a974607476437043) = box10526_5_gram19_run0 :=
  box10526_5_gram19_run0_eq

def box10526_5_gram19 : Tree 12 := .close 12 0x7643769164707630613074a9639793a4a974607476437043
private theorem box10526_5_gram19_checked : box10526_5_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_5_gram19_run (by decide +kernel)

def box10526_5_gram9 : Tree 12 := .split 18 0x21307063438032606032769140314380326076b9b384618460846483a183b64381434031 4 7 (-65738790323292) box10526_5_gram10 box10526_5_gram19
private theorem box10526_5_gram9_checked : box10526_5_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_5_gram9_run box10526_5_gram9_left_eq box10526_5_gram9_right_eq box10526_5_gram10_checked box10526_5_gram19_checked

private def box10526_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram8_right.bind (run row10526Orientation.signs 32 0x60846032403164803260643063206084804360323240642043106084423140313240213064204310608464838043603242314031324021304310423140313240213043104210403132604310608442a364934031))).map Grid.toRows)
private def box10526_5_gram20_run0 : Option (Grid 12) := box10526_5_gram20_run0Rows.map Grid.ofRows
private theorem box10526_5_gram20_run0_eq : (box10526_5_gram8_right.bind (run row10526Orientation.signs 32 0x60846032403164803260643063206084804360323240642043106084423140313240213064204310608464838043603242314031324021304310423140313240213043104210403132604310608442a364934031)) = box10526_5_gram20_run0 := by decide +kernel

private def box10526_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_5_gram20_run0.bind (run row10526Orientation.signs 10 0x6084603240316480326064306320608480436032))).map Grid.toRows)
private def box10526_5_gram20_run32 : Option (Grid 12) := box10526_5_gram20_run32Rows.map Grid.ofRows
private theorem box10526_5_gram20_run32_eq : (box10526_5_gram20_run0.bind (run row10526Orientation.signs 10 0x6084603240316480326064306320608480436032)) = box10526_5_gram20_run32 := by decide +kernel

private theorem box10526_5_gram20_run : box10526_5_gram8_right.bind (run row10526Orientation.signs 42 0x60846032403164803260643063206084804360323240642043106084423140313240213064204310608464838043603242314031324021304310423140313240213043104210403132604310608442a364934031) = box10526_5_gram20_run32 :=
  run_from_eq row10526Orientation.signs 32 10 0x60846032403164803260643063206084804360323240642043106084423140313240213064204310608464838043603242314031324021304310423140313240213043104210403132604310608442a364934031 box10526_5_gram20_run0_eq (box10526_5_gram20_run32_eq)

def box10526_5_gram20 : Tree 12 := .close 42 0x60846032403164803260643063206084804360323240642043106084423140313240213064204310608464838043603242314031324021304310423140313240213043104210403132604310608442a364934031
private theorem box10526_5_gram20_checked : box10526_5_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_5_gram20_run (by decide +kernel)

def box10526_5_gram8 : Tree 12 := .split 8 0x43104031438043104031438040314380 3 4 (91899337755125) box10526_5_gram9 box10526_5_gram20
private theorem box10526_5_gram8_checked : box10526_5_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_5_gram8_run box10526_5_gram8_left_eq box10526_5_gram8_right_eq box10526_5_gram9_checked box10526_5_gram20_checked

def box10526_5_gram0 : Tree 12 := .split 2 0x21303260 4 7 (-112494026408898) box10526_5_gram1 box10526_5_gram8
private theorem box10526_5_gram0_checked : box10526_5_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_5_start = true :=
  Tree.checkToFrom_split_eq box10526_5_gram0_run box10526_5_gram0_left_eq box10526_5_gram0_right_eq box10526_5_gram1_checked box10526_5_gram8_checked

def box10526_5 : CoherenceTree 12 := .box box10526_5_gram0

theorem box10526_5_checked : box10526_5.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10526_5_gram0)
    box10526_5_start_eq box10526_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

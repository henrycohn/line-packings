module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27135_2_start : Option (Grid 12) := box27135_2_startRows.map Grid.ofRows
private theorem box27135_2_start_eq : (some (angleStart row27135Pattern row27135Cuts (204526754952379, 204896190859312))) = box27135_2_start := by decide +kernel

private def box27135_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130))).map Grid.toRows)
private def box27135_2_gram0_run0 : Option (Grid 12) := box27135_2_gram0_run0Rows.map Grid.ofRows
private theorem box27135_2_gram0_run0_eq : (box27135_2_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130)) = box27135_2_gram0_run0 := by decide +kernel

private theorem box27135_2_gram0_run : box27135_2_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130) = box27135_2_gram0_run0 :=
  box27135_2_gram0_run0_eq

private def box27135_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram0_run0 0 0 0 9 (-75697251758270) false).map Grid.toRows)
private def box27135_2_gram0_left : Option (Grid 12) := box27135_2_gram0_leftRows.map Grid.ofRows
private theorem box27135_2_gram0_left_eq : splitChild? row27135Orientation.signs box27135_2_gram0_run0 0 0 0 9 (-75697251758270) false = box27135_2_gram0_left := by decide +kernel

private def box27135_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram0_run0 0 0 0 9 (-75697251758270) true).map Grid.toRows)
private def box27135_2_gram0_right : Option (Grid 12) := box27135_2_gram0_rightRows.map Grid.ofRows
private theorem box27135_2_gram0_right_eq : splitChild? row27135Orientation.signs box27135_2_gram0_run0 0 0 0 9 (-75697251758270) true = box27135_2_gram0_right := by decide +kernel

private theorem box27135_2_gram1_run : box27135_2_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_2_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_2_gram0_left

private def box27135_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram0_left 0 0 4 6 (-94421953301956) false).map Grid.toRows)
private def box27135_2_gram1_left : Option (Grid 12) := box27135_2_gram1_leftRows.map Grid.ofRows
private theorem box27135_2_gram1_left_eq : splitChild? row27135Orientation.signs box27135_2_gram0_left 0 0 4 6 (-94421953301956) false = box27135_2_gram1_left := by decide +kernel

private def box27135_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram0_left 0 0 4 6 (-94421953301956) true).map Grid.toRows)
private def box27135_2_gram1_right : Option (Grid 12) := box27135_2_gram1_rightRows.map Grid.ofRows
private theorem box27135_2_gram1_right_eq : splitChild? row27135Orientation.signs box27135_2_gram0_left 0 0 4 6 (-94421953301956) true = box27135_2_gram1_right := by decide +kernel

private def box27135_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram1_left.bind (run row27135Orientation.signs 12 0x642064a942a64296a694607464a992a676a4a69464a9a694))).map Grid.toRows)
private def box27135_2_gram2_run0 : Option (Grid 12) := box27135_2_gram2_run0Rows.map Grid.ofRows
private theorem box27135_2_gram2_run0_eq : (box27135_2_gram1_left.bind (run row27135Orientation.signs 12 0x642064a942a64296a694607464a992a676a4a69464a9a694)) = box27135_2_gram2_run0 := by decide +kernel

private theorem box27135_2_gram2_run : box27135_2_gram1_left.bind (run row27135Orientation.signs 12 0x642064a942a64296a694607464a992a676a4a69464a9a694) = box27135_2_gram2_run0 :=
  box27135_2_gram2_run0_eq

def box27135_2_gram2 : Tree 12 := .close 12 0x642064a942a64296a694607464a992a676a4a69464a9a694
private theorem box27135_2_gram2_checked : box27135_2_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram2_run (by decide +kernel)

private theorem box27135_2_gram3_run : box27135_2_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_2_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_2_gram1_right

private def box27135_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram1_right 0 0 0 9 (-125660385963484) false).map Grid.toRows)
private def box27135_2_gram3_left : Option (Grid 12) := box27135_2_gram3_leftRows.map Grid.ofRows
private theorem box27135_2_gram3_left_eq : splitChild? row27135Orientation.signs box27135_2_gram1_right 0 0 0 9 (-125660385963484) false = box27135_2_gram3_left := by decide +kernel

private def box27135_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram1_right 0 0 0 9 (-125660385963484) true).map Grid.toRows)
private def box27135_2_gram3_right : Option (Grid 12) := box27135_2_gram3_rightRows.map Grid.ofRows
private theorem box27135_2_gram3_right_eq : splitChild? row27135Orientation.signs box27135_2_gram1_right 0 0 0 9 (-125660385963484) true = box27135_2_gram3_right := by decide +kernel

private def box27135_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram3_left.bind (run row27135Orientation.signs 3 0x6094a1939340))).map Grid.toRows)
private def box27135_2_gram4_run0 : Option (Grid 12) := box27135_2_gram4_run0Rows.map Grid.ofRows
private theorem box27135_2_gram4_run0_eq : (box27135_2_gram3_left.bind (run row27135Orientation.signs 3 0x6094a1939340)) = box27135_2_gram4_run0 := by decide +kernel

private theorem box27135_2_gram4_run : box27135_2_gram3_left.bind (run row27135Orientation.signs 3 0x6094a1939340) = box27135_2_gram4_run0 :=
  box27135_2_gram4_run0_eq

private def box27135_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram4_run0 0 0 4 6 (-55087741612921) false).map Grid.toRows)
private def box27135_2_gram4_left : Option (Grid 12) := box27135_2_gram4_leftRows.map Grid.ofRows
private theorem box27135_2_gram4_left_eq : splitChild? row27135Orientation.signs box27135_2_gram4_run0 0 0 4 6 (-55087741612921) false = box27135_2_gram4_left := by decide +kernel

private def box27135_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram4_run0 0 0 4 6 (-55087741612921) true).map Grid.toRows)
private def box27135_2_gram4_right : Option (Grid 12) := box27135_2_gram4_rightRows.map Grid.ofRows
private theorem box27135_2_gram4_right_eq : splitChild? row27135Orientation.signs box27135_2_gram4_run0 0 0 4 6 (-55087741612921) true = box27135_2_gram4_right := by decide +kernel

private def box27135_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram4_left.bind (run row27135Orientation.signs 26 0x50215290219092502130521052b63296639495a365a35391509193409140931091a46394a340a14050a4a094a064906292a6a694))).map Grid.toRows)
private def box27135_2_gram5_run0 : Option (Grid 12) := box27135_2_gram5_run0Rows.map Grid.ofRows
private theorem box27135_2_gram5_run0_eq : (box27135_2_gram4_left.bind (run row27135Orientation.signs 26 0x50215290219092502130521052b63296639495a365a35391509193409140931091a46394a340a14050a4a094a064906292a6a694)) = box27135_2_gram5_run0 := by decide +kernel

private theorem box27135_2_gram5_run : box27135_2_gram4_left.bind (run row27135Orientation.signs 26 0x50215290219092502130521052b63296639495a365a35391509193409140931091a46394a340a14050a4a094a064906292a6a694) = box27135_2_gram5_run0 :=
  box27135_2_gram5_run0_eq

def box27135_2_gram5 : Tree 12 := .close 26 0x50215290219092502130521052b63296639495a365a35391509193409140931091a46394a340a14050a4a094a064906292a6a694
private theorem box27135_2_gram5_checked : box27135_2_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram5_run (by decide +kernel)

private def box27135_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram4_right.bind (run row27135Orientation.signs 6 0x61a4a140a064a69461946094))).map Grid.toRows)
private def box27135_2_gram6_run0 : Option (Grid 12) := box27135_2_gram6_run0Rows.map Grid.ofRows
private theorem box27135_2_gram6_run0_eq : (box27135_2_gram4_right.bind (run row27135Orientation.signs 6 0x61a4a140a064a69461946094)) = box27135_2_gram6_run0 := by decide +kernel

private theorem box27135_2_gram6_run : box27135_2_gram4_right.bind (run row27135Orientation.signs 6 0x61a4a140a064a69461946094) = box27135_2_gram6_run0 :=
  box27135_2_gram6_run0_eq

private def box27135_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram6_run0 0 0 0 9 (-150043116381046) false).map Grid.toRows)
private def box27135_2_gram6_left : Option (Grid 12) := box27135_2_gram6_leftRows.map Grid.ofRows
private theorem box27135_2_gram6_left_eq : splitChild? row27135Orientation.signs box27135_2_gram6_run0 0 0 0 9 (-150043116381046) false = box27135_2_gram6_left := by decide +kernel

private def box27135_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram6_run0 0 0 0 9 (-150043116381046) true).map Grid.toRows)
private def box27135_2_gram6_right : Option (Grid 12) := box27135_2_gram6_rightRows.map Grid.ofRows
private theorem box27135_2_gram6_right_eq : splitChild? row27135Orientation.signs box27135_2_gram6_run0 0 0 0 9 (-150043116381046) true = box27135_2_gram6_right := by decide +kernel

private def box27135_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram6_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_2_gram7_run0 : Option (Grid 12) := box27135_2_gram7_run0Rows.map Grid.ofRows
private theorem box27135_2_gram7_run0_eq : (box27135_2_gram6_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_2_gram7_run0 := by decide +kernel

private theorem box27135_2_gram7_run : box27135_2_gram6_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_2_gram7_run0 :=
  box27135_2_gram7_run0_eq

def box27135_2_gram7 : Tree 12 := .close 1 0x9140
private theorem box27135_2_gram7_checked : box27135_2_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram7_run (by decide +kernel)

private def box27135_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram6_right.bind (run row27135Orientation.signs 1 0x9340))).map Grid.toRows)
private def box27135_2_gram8_run0 : Option (Grid 12) := box27135_2_gram8_run0Rows.map Grid.ofRows
private theorem box27135_2_gram8_run0_eq : (box27135_2_gram6_right.bind (run row27135Orientation.signs 1 0x9340)) = box27135_2_gram8_run0 := by decide +kernel

private theorem box27135_2_gram8_run : box27135_2_gram6_right.bind (run row27135Orientation.signs 1 0x9340) = box27135_2_gram8_run0 :=
  box27135_2_gram8_run0_eq

private def box27135_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram8_run0 0 0 4 6 (-35420635768404) false).map Grid.toRows)
private def box27135_2_gram8_left : Option (Grid 12) := box27135_2_gram8_leftRows.map Grid.ofRows
private theorem box27135_2_gram8_left_eq : splitChild? row27135Orientation.signs box27135_2_gram8_run0 0 0 4 6 (-35420635768404) false = box27135_2_gram8_left := by decide +kernel

private def box27135_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram8_run0 0 0 4 6 (-35420635768404) true).map Grid.toRows)
private def box27135_2_gram8_right : Option (Grid 12) := box27135_2_gram8_rightRows.map Grid.ofRows
private theorem box27135_2_gram8_right_eq : splitChild? row27135Orientation.signs box27135_2_gram8_run0 0 0 4 6 (-35420635768404) true = box27135_2_gram8_right := by decide +kernel

private def box27135_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram8_left.bind (run row27135Orientation.signs 17 0x40323241423142a032a02190a260a340914032104296a0949062216092a661a4a694))).map Grid.toRows)
private def box27135_2_gram9_run0 : Option (Grid 12) := box27135_2_gram9_run0Rows.map Grid.ofRows
private theorem box27135_2_gram9_run0_eq : (box27135_2_gram8_left.bind (run row27135Orientation.signs 17 0x40323241423142a032a02190a260a340914032104296a0949062216092a661a4a694)) = box27135_2_gram9_run0 := by decide +kernel

private theorem box27135_2_gram9_run : box27135_2_gram8_left.bind (run row27135Orientation.signs 17 0x40323241423142a032a02190a260a340914032104296a0949062216092a661a4a694) = box27135_2_gram9_run0 :=
  box27135_2_gram9_run0_eq

def box27135_2_gram9 : Tree 12 := .close 17 0x40323241423142a032a02190a260a340914032104296a0949062216092a661a4a694
private theorem box27135_2_gram9_checked : box27135_2_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram9_run (by decide +kernel)

private def box27135_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram8_right.bind (run row27135Orientation.signs 6 0x932121909260216061406094))).map Grid.toRows)
private def box27135_2_gram10_run0 : Option (Grid 12) := box27135_2_gram10_run0Rows.map Grid.ofRows
private theorem box27135_2_gram10_run0_eq : (box27135_2_gram8_right.bind (run row27135Orientation.signs 6 0x932121909260216061406094)) = box27135_2_gram10_run0 := by decide +kernel

private theorem box27135_2_gram10_run : box27135_2_gram8_right.bind (run row27135Orientation.signs 6 0x932121909260216061406094) = box27135_2_gram10_run0 :=
  box27135_2_gram10_run0_eq

def box27135_2_gram10 : Tree 12 := .close 6 0x932121909260216061406094
private theorem box27135_2_gram10_checked : box27135_2_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27135_2_gram10_run (by decide +kernel)

def box27135_2_gram8 : Tree 12 := .split 1 0x9340 4 6 (-35420635768404) box27135_2_gram9 box27135_2_gram10
private theorem box27135_2_gram8_checked : box27135_2_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram8_run box27135_2_gram8_left_eq box27135_2_gram8_right_eq box27135_2_gram9_checked box27135_2_gram10_checked

def box27135_2_gram6 : Tree 12 := .split 6 0x61a4a140a064a69461946094 0 9 (-150043116381046) box27135_2_gram7 box27135_2_gram8
private theorem box27135_2_gram6_checked : box27135_2_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram6_run box27135_2_gram6_left_eq box27135_2_gram6_right_eq box27135_2_gram7_checked box27135_2_gram8_checked

def box27135_2_gram4 : Tree 12 := .split 3 0x6094a1939340 4 6 (-55087741612921) box27135_2_gram5 box27135_2_gram6
private theorem box27135_2_gram4_checked : box27135_2_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_2_gram4_run box27135_2_gram4_left_eq box27135_2_gram4_right_eq box27135_2_gram5_checked box27135_2_gram6_checked

private def box27135_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094))).map Grid.toRows)
private def box27135_2_gram11_run0 : Option (Grid 12) := box27135_2_gram11_run0Rows.map Grid.ofRows
private theorem box27135_2_gram11_run0_eq : (box27135_2_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094)) = box27135_2_gram11_run0 := by decide +kernel

private theorem box27135_2_gram11_run : box27135_2_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094) = box27135_2_gram11_run0 :=
  box27135_2_gram11_run0_eq

private def box27135_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram11_run0 0 0 4 6 (-55087741612921) false).map Grid.toRows)
private def box27135_2_gram11_left : Option (Grid 12) := box27135_2_gram11_leftRows.map Grid.ofRows
private theorem box27135_2_gram11_left_eq : splitChild? row27135Orientation.signs box27135_2_gram11_run0 0 0 4 6 (-55087741612921) false = box27135_2_gram11_left := by decide +kernel

private def box27135_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram11_run0 0 0 4 6 (-55087741612921) true).map Grid.toRows)
private def box27135_2_gram11_right : Option (Grid 12) := box27135_2_gram11_rightRows.map Grid.ofRows
private theorem box27135_2_gram11_right_eq : splitChild? row27135Orientation.signs box27135_2_gram11_run0 0 0 4 6 (-55087741612921) true = box27135_2_gram11_right := by decide +kernel

private def box27135_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram11_left.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_2_gram12_run0 : Option (Grid 12) := box27135_2_gram12_run0Rows.map Grid.ofRows
private theorem box27135_2_gram12_run0_eq : (box27135_2_gram11_left.bind (run row27135Orientation.signs 1 0xa694)) = box27135_2_gram12_run0 := by decide +kernel

private theorem box27135_2_gram12_run : box27135_2_gram11_left.bind (run row27135Orientation.signs 1 0xa694) = box27135_2_gram12_run0 :=
  box27135_2_gram12_run0_eq

private def box27135_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram12_run0 0 0 0 9 (-100678818860877) false).map Grid.toRows)
private def box27135_2_gram12_left : Option (Grid 12) := box27135_2_gram12_leftRows.map Grid.ofRows
private theorem box27135_2_gram12_left_eq : splitChild? row27135Orientation.signs box27135_2_gram12_run0 0 0 0 9 (-100678818860877) false = box27135_2_gram12_left := by decide +kernel

private def box27135_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram12_run0 0 0 0 9 (-100678818860877) true).map Grid.toRows)
private def box27135_2_gram12_right : Option (Grid 12) := box27135_2_gram12_rightRows.map Grid.ofRows
private theorem box27135_2_gram12_right_eq : splitChild? row27135Orientation.signs box27135_2_gram12_run0 0 0 0 9 (-100678818860877) true = box27135_2_gram12_right := by decide +kernel

private def box27135_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram12_left.bind (run row27135Orientation.signs 32 0x4032324142312190925032502140521052b642a665a3a2312140423021304296a3946394925332509340a1409310521052b665a4a09453915091549093409140))).map Grid.toRows)
private def box27135_2_gram13_run0 : Option (Grid 12) := box27135_2_gram13_run0Rows.map Grid.ofRows
private theorem box27135_2_gram13_run0_eq : (box27135_2_gram12_left.bind (run row27135Orientation.signs 32 0x4032324142312190925032502140521052b642a665a3a2312140423021304296a3946394925332509340a1409310521052b665a4a09453915091549093409140)) = box27135_2_gram13_run0 := by decide +kernel

private theorem box27135_2_gram13_run : box27135_2_gram12_left.bind (run row27135Orientation.signs 32 0x4032324142312190925032502140521052b642a665a3a2312140423021304296a3946394925332509340a1409310521052b665a4a09453915091549093409140) = box27135_2_gram13_run0 :=
  box27135_2_gram13_run0_eq

def box27135_2_gram13 : Tree 12 := .close 32 0x4032324142312190925032502140521052b642a665a3a2312140423021304296a3946394925332509340a1409310521052b665a4a09453915091549093409140
private theorem box27135_2_gram13_checked : box27135_2_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram13_run (by decide +kernel)

private def box27135_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram12_right.bind (run row27135Orientation.signs 13 0x6094607476a2a2313250a140521052b665a460a4a09450919140))).map Grid.toRows)
private def box27135_2_gram14_run0 : Option (Grid 12) := box27135_2_gram14_run0Rows.map Grid.ofRows
private theorem box27135_2_gram14_run0_eq : (box27135_2_gram12_right.bind (run row27135Orientation.signs 13 0x6094607476a2a2313250a140521052b665a460a4a09450919140)) = box27135_2_gram14_run0 := by decide +kernel

private theorem box27135_2_gram14_run : box27135_2_gram12_right.bind (run row27135Orientation.signs 13 0x6094607476a2a2313250a140521052b665a460a4a09450919140) = box27135_2_gram14_run0 :=
  box27135_2_gram14_run0_eq

def box27135_2_gram14 : Tree 12 := .close 13 0x6094607476a2a2313250a140521052b665a460a4a09450919140
private theorem box27135_2_gram14_checked : box27135_2_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27135_2_gram14_run (by decide +kernel)

def box27135_2_gram12 : Tree 12 := .split 1 0xa694 0 9 (-100678818860877) box27135_2_gram13 box27135_2_gram14
private theorem box27135_2_gram12_checked : box27135_2_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box27135_2_gram12_run box27135_2_gram12_left_eq box27135_2_gram12_right_eq box27135_2_gram13_checked box27135_2_gram14_checked

private def box27135_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram11_right.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_2_gram15_run0 : Option (Grid 12) := box27135_2_gram15_run0Rows.map Grid.ofRows
private theorem box27135_2_gram15_run0_eq : (box27135_2_gram11_right.bind (run row27135Orientation.signs 1 0x6094)) = box27135_2_gram15_run0 := by decide +kernel

private theorem box27135_2_gram15_run : box27135_2_gram11_right.bind (run row27135Orientation.signs 1 0x6094) = box27135_2_gram15_run0 :=
  box27135_2_gram15_run0_eq

private def box27135_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram15_run0 0 0 0 9 (-100678818860877) false).map Grid.toRows)
private def box27135_2_gram15_left : Option (Grid 12) := box27135_2_gram15_leftRows.map Grid.ofRows
private theorem box27135_2_gram15_left_eq : splitChild? row27135Orientation.signs box27135_2_gram15_run0 0 0 0 9 (-100678818860877) false = box27135_2_gram15_left := by decide +kernel

private def box27135_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram15_run0 0 0 0 9 (-100678818860877) true).map Grid.toRows)
private def box27135_2_gram15_right : Option (Grid 12) := box27135_2_gram15_rightRows.map Grid.ofRows
private theorem box27135_2_gram15_right_eq : splitChild? row27135Orientation.signs box27135_2_gram15_run0 0 0 0 9 (-100678818860877) true = box27135_2_gram15_right := by decide +kernel

private def box27135_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram15_left.bind (run row27135Orientation.signs 8 0xa3949340931052105391509193409140))).map Grid.toRows)
private def box27135_2_gram16_run0 : Option (Grid 12) := box27135_2_gram16_run0Rows.map Grid.ofRows
private theorem box27135_2_gram16_run0_eq : (box27135_2_gram15_left.bind (run row27135Orientation.signs 8 0xa3949340931052105391509193409140)) = box27135_2_gram16_run0 := by decide +kernel

private theorem box27135_2_gram16_run : box27135_2_gram15_left.bind (run row27135Orientation.signs 8 0xa3949340931052105391509193409140) = box27135_2_gram16_run0 :=
  box27135_2_gram16_run0_eq

private def box27135_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram16_run0 0 0 4 6 (-35420635768404) false).map Grid.toRows)
private def box27135_2_gram16_left : Option (Grid 12) := box27135_2_gram16_leftRows.map Grid.ofRows
private theorem box27135_2_gram16_left_eq : splitChild? row27135Orientation.signs box27135_2_gram16_run0 0 0 4 6 (-35420635768404) false = box27135_2_gram16_left := by decide +kernel

private def box27135_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram16_run0 0 0 4 6 (-35420635768404) true).map Grid.toRows)
private def box27135_2_gram16_right : Option (Grid 12) := box27135_2_gram16_rightRows.map Grid.ofRows
private theorem box27135_2_gram16_right_eq : splitChild? row27135Orientation.signs box27135_2_gram16_run0 0 0 4 6 (-35420635768404) true = box27135_2_gram16_right := by decide +kernel

private def box27135_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram16_left.bind (run row27135Orientation.signs 15 0x5041502154a0529021909250914052b6a09465a3906292a6a69463946094))).map Grid.toRows)
private def box27135_2_gram17_run0 : Option (Grid 12) := box27135_2_gram17_run0Rows.map Grid.ofRows
private theorem box27135_2_gram17_run0_eq : (box27135_2_gram16_left.bind (run row27135Orientation.signs 15 0x5041502154a0529021909250914052b6a09465a3906292a6a69463946094)) = box27135_2_gram17_run0 := by decide +kernel

private theorem box27135_2_gram17_run : box27135_2_gram16_left.bind (run row27135Orientation.signs 15 0x5041502154a0529021909250914052b6a09465a3906292a6a69463946094) = box27135_2_gram17_run0 :=
  box27135_2_gram17_run0_eq

def box27135_2_gram17 : Tree 12 := .close 15 0x5041502154a0529021909250914052b6a09465a3906292a6a69463946094
private theorem box27135_2_gram17_checked : box27135_2_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram17_run (by decide +kernel)

private def box27135_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram16_right.bind (run row27135Orientation.signs 12 0x9062925052a3a2639253325052b665a36340a69463946094))).map Grid.toRows)
private def box27135_2_gram18_run0 : Option (Grid 12) := box27135_2_gram18_run0Rows.map Grid.ofRows
private theorem box27135_2_gram18_run0_eq : (box27135_2_gram16_right.bind (run row27135Orientation.signs 12 0x9062925052a3a2639253325052b665a36340a69463946094)) = box27135_2_gram18_run0 := by decide +kernel

private theorem box27135_2_gram18_run : box27135_2_gram16_right.bind (run row27135Orientation.signs 12 0x9062925052a3a2639253325052b665a36340a69463946094) = box27135_2_gram18_run0 :=
  box27135_2_gram18_run0_eq

def box27135_2_gram18 : Tree 12 := .close 12 0x9062925052a3a2639253325052b665a36340a69463946094
private theorem box27135_2_gram18_checked : box27135_2_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27135_2_gram18_run (by decide +kernel)

def box27135_2_gram16 : Tree 12 := .split 8 0xa3949340931052105391509193409140 4 6 (-35420635768404) box27135_2_gram17 box27135_2_gram18
private theorem box27135_2_gram16_checked : box27135_2_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box27135_2_gram16_run box27135_2_gram16_left_eq box27135_2_gram16_right_eq box27135_2_gram17_checked box27135_2_gram18_checked

private def box27135_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram15_right.bind (run row27135Orientation.signs 12 0x52105091a14095a3534154a070a4a394a094934091409310))).map Grid.toRows)
private def box27135_2_gram19_run0 : Option (Grid 12) := box27135_2_gram19_run0Rows.map Grid.ofRows
private theorem box27135_2_gram19_run0_eq : (box27135_2_gram15_right.bind (run row27135Orientation.signs 12 0x52105091a14095a3534154a070a4a394a094934091409310)) = box27135_2_gram19_run0 := by decide +kernel

private theorem box27135_2_gram19_run : box27135_2_gram15_right.bind (run row27135Orientation.signs 12 0x52105091a14095a3534154a070a4a394a094934091409310) = box27135_2_gram19_run0 :=
  box27135_2_gram19_run0_eq

private def box27135_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram19_run0 0 0 4 6 (-35420635768404) false).map Grid.toRows)
private def box27135_2_gram19_left : Option (Grid 12) := box27135_2_gram19_leftRows.map Grid.ofRows
private theorem box27135_2_gram19_left_eq : splitChild? row27135Orientation.signs box27135_2_gram19_run0 0 0 4 6 (-35420635768404) false = box27135_2_gram19_left := by decide +kernel

private def box27135_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram19_run0 0 0 4 6 (-35420635768404) true).map Grid.toRows)
private def box27135_2_gram19_right : Option (Grid 12) := box27135_2_gram19_rightRows.map Grid.ofRows
private theorem box27135_2_gram19_right_eq : splitChild? row27135Orientation.signs box27135_2_gram19_run0 0 0 4 6 (-35420635768404) true = box27135_2_gram19_right := by decide +kernel

private def box27135_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram19_left.bind (run row27135Orientation.signs 13 0x70646092605276424231529042909250325052b6429665a4a694))).map Grid.toRows)
private def box27135_2_gram20_run0 : Option (Grid 12) := box27135_2_gram20_run0Rows.map Grid.ofRows
private theorem box27135_2_gram20_run0_eq : (box27135_2_gram19_left.bind (run row27135Orientation.signs 13 0x70646092605276424231529042909250325052b6429665a4a694)) = box27135_2_gram20_run0 := by decide +kernel

private theorem box27135_2_gram20_run : box27135_2_gram19_left.bind (run row27135Orientation.signs 13 0x70646092605276424231529042909250325052b6429665a4a694) = box27135_2_gram20_run0 :=
  box27135_2_gram20_run0_eq

def box27135_2_gram20 : Tree 12 := .close 13 0x70646092605276424231529042909250325052b6429665a4a694
private theorem box27135_2_gram20_checked : box27135_2_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram20_run (by decide +kernel)

private def box27135_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram19_right.bind (run row27135Orientation.signs 7 0xa940a072a231325052b670646540))).map Grid.toRows)
private def box27135_2_gram21_run0 : Option (Grid 12) := box27135_2_gram21_run0Rows.map Grid.ofRows
private theorem box27135_2_gram21_run0_eq : (box27135_2_gram19_right.bind (run row27135Orientation.signs 7 0xa940a072a231325052b670646540)) = box27135_2_gram21_run0 := by decide +kernel

private theorem box27135_2_gram21_run : box27135_2_gram19_right.bind (run row27135Orientation.signs 7 0xa940a072a231325052b670646540) = box27135_2_gram21_run0 :=
  box27135_2_gram21_run0_eq

def box27135_2_gram21 : Tree 12 := .close 7 0xa940a072a231325052b670646540
private theorem box27135_2_gram21_checked : box27135_2_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27135_2_gram21_run (by decide +kernel)

def box27135_2_gram19 : Tree 12 := .split 12 0x52105091a14095a3534154a070a4a394a094934091409310 4 6 (-35420635768404) box27135_2_gram20 box27135_2_gram21
private theorem box27135_2_gram19_checked : box27135_2_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram19_run box27135_2_gram19_left_eq box27135_2_gram19_right_eq box27135_2_gram20_checked box27135_2_gram21_checked

def box27135_2_gram15 : Tree 12 := .split 1 0x6094 0 9 (-100678818860877) box27135_2_gram16 box27135_2_gram19
private theorem box27135_2_gram15_checked : box27135_2_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram15_run box27135_2_gram15_left_eq box27135_2_gram15_right_eq box27135_2_gram16_checked box27135_2_gram19_checked

def box27135_2_gram11 : Tree 12 := .split 4 0x504154a050a4a094 4 6 (-55087741612921) box27135_2_gram12 box27135_2_gram15
private theorem box27135_2_gram11_checked : box27135_2_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram11_run box27135_2_gram11_left_eq box27135_2_gram11_right_eq box27135_2_gram12_checked box27135_2_gram15_checked

def box27135_2_gram3 : Tree 12 := .split 0 0x0 0 9 (-125660385963484) box27135_2_gram4 box27135_2_gram11
private theorem box27135_2_gram3_checked : box27135_2_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram3_run box27135_2_gram3_left_eq box27135_2_gram3_right_eq box27135_2_gram4_checked box27135_2_gram11_checked

def box27135_2_gram1 : Tree 12 := .split 0 0x0 4 6 (-94421953301956) box27135_2_gram2 box27135_2_gram3
private theorem box27135_2_gram1_checked : box27135_2_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_2_gram1_run box27135_2_gram1_left_eq box27135_2_gram1_right_eq box27135_2_gram2_checked box27135_2_gram3_checked

private def box27135_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310))).map Grid.toRows)
private def box27135_2_gram22_run0 : Option (Grid 12) := box27135_2_gram22_run0Rows.map Grid.ofRows
private theorem box27135_2_gram22_run0_eq : (box27135_2_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310)) = box27135_2_gram22_run0 := by decide +kernel

private def box27135_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram22_run0.bind (run row27135Orientation.signs 24 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094))).map Grid.toRows)
private def box27135_2_gram22_run32 : Option (Grid 12) := box27135_2_gram22_run32Rows.map Grid.ofRows
private theorem box27135_2_gram22_run32_eq : (box27135_2_gram22_run0.bind (run row27135Orientation.signs 24 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094)) = box27135_2_gram22_run32 := by decide +kernel

private theorem box27135_2_gram22_run : box27135_2_gram0_right.bind (run row27135Orientation.signs 56 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310) = box27135_2_gram22_run32 :=
  run_from_eq row27135Orientation.signs 32 24 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310 box27135_2_gram22_run0_eq (box27135_2_gram22_run32_eq)

private def box27135_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram22_run32 0 0 4 6 (-94421953301956) false).map Grid.toRows)
private def box27135_2_gram22_left : Option (Grid 12) := box27135_2_gram22_leftRows.map Grid.ofRows
private theorem box27135_2_gram22_left_eq : splitChild? row27135Orientation.signs box27135_2_gram22_run32 0 0 4 6 (-94421953301956) false = box27135_2_gram22_left := by decide +kernel

private def box27135_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram22_run32 0 0 4 6 (-94421953301956) true).map Grid.toRows)
private def box27135_2_gram22_right : Option (Grid 12) := box27135_2_gram22_rightRows.map Grid.ofRows
private theorem box27135_2_gram22_right_eq : splitChild? row27135Orientation.signs box27135_2_gram22_run32 0 0 4 6 (-94421953301956) true = box27135_2_gram22_right := by decide +kernel

private def box27135_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram22_left.bind (run row27135Orientation.signs 6 0x60a4a694a0946094a0535341))).map Grid.toRows)
private def box27135_2_gram23_run0 : Option (Grid 12) := box27135_2_gram23_run0Rows.map Grid.ofRows
private theorem box27135_2_gram23_run0_eq : (box27135_2_gram22_left.bind (run row27135Orientation.signs 6 0x60a4a694a0946094a0535341)) = box27135_2_gram23_run0 := by decide +kernel

private theorem box27135_2_gram23_run : box27135_2_gram22_left.bind (run row27135Orientation.signs 6 0x60a4a694a0946094a0535341) = box27135_2_gram23_run0 :=
  box27135_2_gram23_run0_eq

def box27135_2_gram23 : Tree 12 := .close 6 0x60a4a694a0946094a0535341
private theorem box27135_2_gram23_checked : box27135_2_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram23_run (by decide +kernel)

private def box27135_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram22_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a0549090a5a094a0535341504195a05490934090a5a094a0535341504195a05490))).map Grid.toRows)
private def box27135_2_gram24_run0 : Option (Grid 12) := box27135_2_gram24_run0Rows.map Grid.ofRows
private theorem box27135_2_gram24_run0_eq : (box27135_2_gram22_right.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a0549090a5a094a0535341504195a05490934090a5a094a0535341504195a05490)) = box27135_2_gram24_run0 := by decide +kernel

private def box27135_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram24_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a0))).map Grid.toRows)
private def box27135_2_gram24_run32 : Option (Grid 12) := box27135_2_gram24_run32Rows.map Grid.ofRows
private theorem box27135_2_gram24_run32_eq : (box27135_2_gram24_run0.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a0)) = box27135_2_gram24_run32 := by decide +kernel

private def box27135_2_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram24_run32.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394))).map Grid.toRows)
private def box27135_2_gram24_run64 : Option (Grid 12) := box27135_2_gram24_run64Rows.map Grid.ofRows
private theorem box27135_2_gram24_run64_eq : (box27135_2_gram24_run32.bind (run row27135Orientation.signs 32 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394)) = box27135_2_gram24_run64 := by decide +kernel

private def box27135_2_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram24_run64.bind (run row27135Orientation.signs 4 0x90a5a394a094a053))).map Grid.toRows)
private def box27135_2_gram24_run96 : Option (Grid 12) := box27135_2_gram24_run96Rows.map Grid.ofRows
private theorem box27135_2_gram24_run96_eq : (box27135_2_gram24_run64.bind (run row27135Orientation.signs 4 0x90a5a394a094a053)) = box27135_2_gram24_run96 := by decide +kernel

private theorem box27135_2_gram24_run : box27135_2_gram22_right.bind (run row27135Orientation.signs 100 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a0549090a5a094a0535341504195a05490934090a5a094a0535341504195a05490) = box27135_2_gram24_run96 :=
  run_from_eq row27135Orientation.signs 32 68 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a0549090a5a094a0535341504195a05490934090a5a094a0535341504195a05490 box27135_2_gram24_run0_eq (run_from_eq row27135Orientation.signs 32 36 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a0 box27135_2_gram24_run32_eq (run_from_eq row27135Orientation.signs 32 4 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394 box27135_2_gram24_run64_eq (box27135_2_gram24_run96_eq)))

private def box27135_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram24_run96 0 0 4 6 (-55087741612921) false).map Grid.toRows)
private def box27135_2_gram24_left : Option (Grid 12) := box27135_2_gram24_leftRows.map Grid.ofRows
private theorem box27135_2_gram24_left_eq : splitChild? row27135Orientation.signs box27135_2_gram24_run96 0 0 4 6 (-55087741612921) false = box27135_2_gram24_left := by decide +kernel

private def box27135_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_2_gram24_run96 0 0 4 6 (-55087741612921) true).map Grid.toRows)
private def box27135_2_gram24_right : Option (Grid 12) := box27135_2_gram24_rightRows.map Grid.ofRows
private theorem box27135_2_gram24_right_eq : splitChild? row27135Orientation.signs box27135_2_gram24_run96 0 0 4 6 (-55087741612921) true = box27135_2_gram24_right := by decide +kernel

private def box27135_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram24_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694))).map Grid.toRows)
private def box27135_2_gram25_run0 : Option (Grid 12) := box27135_2_gram25_run0Rows.map Grid.ofRows
private theorem box27135_2_gram25_run0_eq : (box27135_2_gram24_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694)) = box27135_2_gram25_run0 := by decide +kernel

private theorem box27135_2_gram25_run : box27135_2_gram24_left.bind (run row27135Orientation.signs 9 0xa072a2313250a140521052b665a470a4a694) = box27135_2_gram25_run0 :=
  box27135_2_gram25_run0_eq

def box27135_2_gram25 : Tree 12 := .close 9 0xa072a2313250a140521052b665a470a4a694
private theorem box27135_2_gram25_checked : box27135_2_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27135_2_gram25_run (by decide +kernel)

private def box27135_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram24_right.bind (run row27135Orientation.signs 32 0xa072a231325052a7a2313250a140521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_2_gram26_run0 : Option (Grid 12) := box27135_2_gram26_run0Rows.map Grid.ofRows
private theorem box27135_2_gram26_run0_eq : (box27135_2_gram24_right.bind (run row27135Orientation.signs 32 0xa072a231325052a7a2313250a140521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_2_gram26_run0 := by decide +kernel

private def box27135_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_2_gram26_run0.bind (run row27135Orientation.signs 13 0xa072a231325052a7a2313250a140521052b65041549075406540))).map Grid.toRows)
private def box27135_2_gram26_run32 : Option (Grid 12) := box27135_2_gram26_run32Rows.map Grid.ofRows
private theorem box27135_2_gram26_run32_eq : (box27135_2_gram26_run0.bind (run row27135Orientation.signs 13 0xa072a231325052a7a2313250a140521052b65041549075406540)) = box27135_2_gram26_run32 := by decide +kernel

private theorem box27135_2_gram26_run : box27135_2_gram24_right.bind (run row27135Orientation.signs 45 0xa072a231325052a7a2313250a140521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_2_gram26_run32 :=
  run_from_eq row27135Orientation.signs 32 13 0xa072a231325052a7a2313250a140521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_2_gram26_run0_eq (box27135_2_gram26_run32_eq)

def box27135_2_gram26 : Tree 12 := .close 45 0xa072a231325052a7a2313250a140521052b6504154907540654090a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340
private theorem box27135_2_gram26_checked : box27135_2_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27135_2_gram26_run (by decide +kernel)

def box27135_2_gram24 : Tree 12 := .split 100 0x90a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a0549090a5a094a0535341504195a05490934090a5a094a0535341504195a05490 4 6 (-55087741612921) box27135_2_gram25 box27135_2_gram26
private theorem box27135_2_gram24_checked : box27135_2_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram24_run box27135_2_gram24_left_eq box27135_2_gram24_right_eq box27135_2_gram25_checked box27135_2_gram26_checked

def box27135_2_gram22 : Tree 12 := .split 56 0x90a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310 4 6 (-94421953301956) box27135_2_gram23 box27135_2_gram24
private theorem box27135_2_gram22_checked : box27135_2_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_2_gram22_run box27135_2_gram22_left_eq box27135_2_gram22_right_eq box27135_2_gram23_checked box27135_2_gram24_checked

def box27135_2_gram0 : Tree 12 := .split 10 0x21303210213032102130321064a9a04390412130 0 9 (-75697251758270) box27135_2_gram1 box27135_2_gram22
private theorem box27135_2_gram0_checked : box27135_2_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_2_start = true :=
  Tree.checkToFrom_split_eq box27135_2_gram0_run box27135_2_gram0_left_eq box27135_2_gram0_right_eq box27135_2_gram1_checked box27135_2_gram22_checked

def box27135_2 : CoherenceTree 12 := .box box27135_2_gram0

theorem box27135_2_checked : box27135_2.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27135_2_gram0)
    box27135_2_start_eq box27135_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

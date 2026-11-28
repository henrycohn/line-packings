module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27135_1_start : Option (Grid 12) := box27135_1_startRows.map Grid.ofRows
private theorem box27135_1_start_eq : (some (angleStart row27135Pattern row27135Cuts (204157319045446, 204526754952379))) = box27135_1_start := by decide +kernel

private def box27135_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210))).map Grid.toRows)
private def box27135_1_gram0_run0 : Option (Grid 12) := box27135_1_gram0_run0Rows.map Grid.ofRows
private theorem box27135_1_gram0_run0_eq : (box27135_1_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210)) = box27135_1_gram0_run0 := by decide +kernel

private theorem box27135_1_gram0_run : box27135_1_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210) = box27135_1_gram0_run0 :=
  box27135_1_gram0_run0_eq

private def box27135_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram0_run0 0 0 0 9 (-76854759373185) false).map Grid.toRows)
private def box27135_1_gram0_left : Option (Grid 12) := box27135_1_gram0_leftRows.map Grid.ofRows
private theorem box27135_1_gram0_left_eq : splitChild? row27135Orientation.signs box27135_1_gram0_run0 0 0 0 9 (-76854759373185) false = box27135_1_gram0_left := by decide +kernel

private def box27135_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram0_run0 0 0 0 9 (-76854759373185) true).map Grid.toRows)
private def box27135_1_gram0_right : Option (Grid 12) := box27135_1_gram0_rightRows.map Grid.ofRows
private theorem box27135_1_gram0_right_eq : splitChild? row27135Orientation.signs box27135_1_gram0_run0 0 0 0 9 (-76854759373185) true = box27135_1_gram0_right := by decide +kernel

private theorem box27135_1_gram1_run : box27135_1_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_1_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_1_gram0_left

private def box27135_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram0_left 0 0 4 6 (-93639293047801) false).map Grid.toRows)
private def box27135_1_gram1_left : Option (Grid 12) := box27135_1_gram1_leftRows.map Grid.ofRows
private theorem box27135_1_gram1_left_eq : splitChild? row27135Orientation.signs box27135_1_gram0_left 0 0 4 6 (-93639293047801) false = box27135_1_gram1_left := by decide +kernel

private def box27135_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram0_left 0 0 4 6 (-93639293047801) true).map Grid.toRows)
private def box27135_1_gram1_right : Option (Grid 12) := box27135_1_gram1_rightRows.map Grid.ofRows
private theorem box27135_1_gram1_right_eq : splitChild? row27135Orientation.signs box27135_1_gram0_left 0 0 4 6 (-93639293047801) true = box27135_1_gram1_right := by decide +kernel

private def box27135_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram1_left.bind (run row27135Orientation.signs 11 0x642042a64296a694607464a992a676a4a69464a9a694))).map Grid.toRows)
private def box27135_1_gram2_run0 : Option (Grid 12) := box27135_1_gram2_run0Rows.map Grid.ofRows
private theorem box27135_1_gram2_run0_eq : (box27135_1_gram1_left.bind (run row27135Orientation.signs 11 0x642042a64296a694607464a992a676a4a69464a9a694)) = box27135_1_gram2_run0 := by decide +kernel

private theorem box27135_1_gram2_run : box27135_1_gram1_left.bind (run row27135Orientation.signs 11 0x642042a64296a694607464a992a676a4a69464a9a694) = box27135_1_gram2_run0 :=
  box27135_1_gram2_run0_eq

def box27135_1_gram2 : Tree 12 := .close 11 0x642042a64296a694607464a992a676a4a69464a9a694
private theorem box27135_1_gram2_checked : box27135_1_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram2_run (by decide +kernel)

private theorem box27135_1_gram3_run : box27135_1_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_1_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_1_gram1_right

private def box27135_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram1_right 0 0 0 9 (-126892336415327) false).map Grid.toRows)
private def box27135_1_gram3_left : Option (Grid 12) := box27135_1_gram3_leftRows.map Grid.ofRows
private theorem box27135_1_gram3_left_eq : splitChild? row27135Orientation.signs box27135_1_gram1_right 0 0 0 9 (-126892336415327) false = box27135_1_gram3_left := by decide +kernel

private def box27135_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram1_right 0 0 0 9 (-126892336415327) true).map Grid.toRows)
private def box27135_1_gram3_right : Option (Grid 12) := box27135_1_gram3_rightRows.map Grid.ofRows
private theorem box27135_1_gram3_right_eq : splitChild? row27135Orientation.signs box27135_1_gram1_right 0 0 0 9 (-126892336415327) true = box27135_1_gram3_right := by decide +kernel

private def box27135_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_1_gram4_run0 : Option (Grid 12) := box27135_1_gram4_run0Rows.map Grid.ofRows
private theorem box27135_1_gram4_run0_eq : (box27135_1_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_1_gram4_run0 := by decide +kernel

private theorem box27135_1_gram4_run : box27135_1_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_1_gram4_run0 :=
  box27135_1_gram4_run0_eq

private def box27135_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram4_run0 0 0 4 6 (-54160013638721) false).map Grid.toRows)
private def box27135_1_gram4_left : Option (Grid 12) := box27135_1_gram4_leftRows.map Grid.ofRows
private theorem box27135_1_gram4_left_eq : splitChild? row27135Orientation.signs box27135_1_gram4_run0 0 0 4 6 (-54160013638721) false = box27135_1_gram4_left := by decide +kernel

private def box27135_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram4_run0 0 0 4 6 (-54160013638721) true).map Grid.toRows)
private def box27135_1_gram4_right : Option (Grid 12) := box27135_1_gram4_rightRows.map Grid.ofRows
private theorem box27135_1_gram4_right_eq : splitChild? row27135Orientation.signs box27135_1_gram4_run0 0 0 4 6 (-54160013638721) true = box27135_1_gram4_right := by decide +kernel

private def box27135_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram4_left.bind (run row27135Orientation.signs 16 0x7062704260424291923121909340914070a9429670a4a094906297a692a6a694))).map Grid.toRows)
private def box27135_1_gram5_run0 : Option (Grid 12) := box27135_1_gram5_run0Rows.map Grid.ofRows
private theorem box27135_1_gram5_run0_eq : (box27135_1_gram4_left.bind (run row27135Orientation.signs 16 0x7062704260424291923121909340914070a9429670a4a094906297a692a6a694)) = box27135_1_gram5_run0 := by decide +kernel

private theorem box27135_1_gram5_run : box27135_1_gram4_left.bind (run row27135Orientation.signs 16 0x7062704260424291923121909340914070a9429670a4a094906297a692a6a694) = box27135_1_gram5_run0 :=
  box27135_1_gram5_run0_eq

def box27135_1_gram5 : Tree 12 := .close 16 0x7062704260424291923121909340914070a9429670a4a094906297a692a6a694
private theorem box27135_1_gram5_checked : box27135_1_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram5_run (by decide +kernel)

private def box27135_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram4_right.bind (run row27135Orientation.signs 30 0x92535391934091a495a3a19390625391934091a4a09495a3925390625391a14061a4a09495a3a19392535391a06495a3539193405210a69461946094))).map Grid.toRows)
private def box27135_1_gram6_run0 : Option (Grid 12) := box27135_1_gram6_run0Rows.map Grid.ofRows
private theorem box27135_1_gram6_run0_eq : (box27135_1_gram4_right.bind (run row27135Orientation.signs 30 0x92535391934091a495a3a19390625391934091a4a09495a3925390625391a14061a4a09495a3a19392535391a06495a3539193405210a69461946094)) = box27135_1_gram6_run0 := by decide +kernel

private theorem box27135_1_gram6_run : box27135_1_gram4_right.bind (run row27135Orientation.signs 30 0x92535391934091a495a3a19390625391934091a4a09495a3925390625391a14061a4a09495a3a19392535391a06495a3539193405210a69461946094) = box27135_1_gram6_run0 :=
  box27135_1_gram6_run0_eq

private def box27135_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram6_run0 0 0 4 6 (-34420373934181) false).map Grid.toRows)
private def box27135_1_gram6_left : Option (Grid 12) := box27135_1_gram6_leftRows.map Grid.ofRows
private theorem box27135_1_gram6_left_eq : splitChild? row27135Orientation.signs box27135_1_gram6_run0 0 0 4 6 (-34420373934181) false = box27135_1_gram6_left := by decide +kernel

private def box27135_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram6_run0 0 0 4 6 (-34420373934181) true).map Grid.toRows)
private def box27135_1_gram6_right : Option (Grid 12) := box27135_1_gram6_rightRows.map Grid.ofRows
private theorem box27135_1_gram6_right_eq : splitChild? row27135Orientation.signs box27135_1_gram6_run0 0 0 4 6 (-34420373934181) true = box27135_1_gram6_right := by decide +kernel

private def box27135_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram6_left.bind (run row27135Orientation.signs 18 0x432142a032a0a2902190a260a340914092a64296a094a26390626340631092a661a4a694))).map Grid.toRows)
private def box27135_1_gram7_run0 : Option (Grid 12) := box27135_1_gram7_run0Rows.map Grid.ofRows
private theorem box27135_1_gram7_run0_eq : (box27135_1_gram6_left.bind (run row27135Orientation.signs 18 0x432142a032a0a2902190a260a340914092a64296a094a26390626340631092a661a4a694)) = box27135_1_gram7_run0 := by decide +kernel

private theorem box27135_1_gram7_run : box27135_1_gram6_left.bind (run row27135Orientation.signs 18 0x432142a032a0a2902190a260a340914092a64296a094a26390626340631092a661a4a694) = box27135_1_gram7_run0 :=
  box27135_1_gram7_run0_eq

def box27135_1_gram7 : Tree 12 := .close 18 0x432142a032a0a2902190a260a340914092a64296a094a26390626340631092a661a4a694
private theorem box27135_1_gram7_checked : box27135_1_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram7_run (by decide +kernel)

private def box27135_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram6_right.bind (run row27135Orientation.signs 11 0x92312190926021609340614091a46094a1939062a140))).map Grid.toRows)
private def box27135_1_gram8_run0 : Option (Grid 12) := box27135_1_gram8_run0Rows.map Grid.ofRows
private theorem box27135_1_gram8_run0_eq : (box27135_1_gram6_right.bind (run row27135Orientation.signs 11 0x92312190926021609340614091a46094a1939062a140)) = box27135_1_gram8_run0 := by decide +kernel

private theorem box27135_1_gram8_run : box27135_1_gram6_right.bind (run row27135Orientation.signs 11 0x92312190926021609340614091a46094a1939062a140) = box27135_1_gram8_run0 :=
  box27135_1_gram8_run0_eq

def box27135_1_gram8 : Tree 12 := .close 11 0x92312190926021609340614091a46094a1939062a140
private theorem box27135_1_gram8_checked : box27135_1_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27135_1_gram8_run (by decide +kernel)

def box27135_1_gram6 : Tree 12 := .split 30 0x92535391934091a495a3a19390625391934091a4a09495a3925390625391a14061a4a09495a3a19392535391a06495a3539193405210a69461946094 4 6 (-34420373934181) box27135_1_gram7 box27135_1_gram8
private theorem box27135_1_gram6_checked : box27135_1_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_1_gram6_run box27135_1_gram6_left_eq box27135_1_gram6_right_eq box27135_1_gram7_checked box27135_1_gram8_checked

def box27135_1_gram4 : Tree 12 := .split 1 0x6094 4 6 (-54160013638721) box27135_1_gram5 box27135_1_gram6
private theorem box27135_1_gram4_checked : box27135_1_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_1_gram4_run box27135_1_gram4_left_eq box27135_1_gram4_right_eq box27135_1_gram5_checked box27135_1_gram6_checked

private def box27135_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094))).map Grid.toRows)
private def box27135_1_gram9_run0 : Option (Grid 12) := box27135_1_gram9_run0Rows.map Grid.ofRows
private theorem box27135_1_gram9_run0_eq : (box27135_1_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094)) = box27135_1_gram9_run0 := by decide +kernel

private theorem box27135_1_gram9_run : box27135_1_gram3_right.bind (run row27135Orientation.signs 4 0x504154a050a4a094) = box27135_1_gram9_run0 :=
  box27135_1_gram9_run0_eq

private def box27135_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram9_run0 0 0 4 6 (-54160013638721) false).map Grid.toRows)
private def box27135_1_gram9_left : Option (Grid 12) := box27135_1_gram9_leftRows.map Grid.ofRows
private theorem box27135_1_gram9_left_eq : splitChild? row27135Orientation.signs box27135_1_gram9_run0 0 0 4 6 (-54160013638721) false = box27135_1_gram9_left := by decide +kernel

private def box27135_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram9_run0 0 0 4 6 (-54160013638721) true).map Grid.toRows)
private def box27135_1_gram9_right : Option (Grid 12) := box27135_1_gram9_rightRows.map Grid.ofRows
private theorem box27135_1_gram9_right_eq : splitChild? row27135Orientation.signs box27135_1_gram9_run0 0 0 4 6 (-54160013638721) true = box27135_1_gram9_right := by decide +kernel

private def box27135_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram9_left.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_1_gram10_run0 : Option (Grid 12) := box27135_1_gram10_run0Rows.map Grid.ofRows
private theorem box27135_1_gram10_run0_eq : (box27135_1_gram9_left.bind (run row27135Orientation.signs 1 0xa694)) = box27135_1_gram10_run0 := by decide +kernel

private theorem box27135_1_gram10_run : box27135_1_gram9_left.bind (run row27135Orientation.signs 1 0xa694) = box27135_1_gram10_run0 :=
  box27135_1_gram10_run0_eq

private def box27135_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram10_run0 0 0 0 9 (-101873547894256) false).map Grid.toRows)
private def box27135_1_gram10_left : Option (Grid 12) := box27135_1_gram10_leftRows.map Grid.ofRows
private theorem box27135_1_gram10_left_eq : splitChild? row27135Orientation.signs box27135_1_gram10_run0 0 0 0 9 (-101873547894256) false = box27135_1_gram10_left := by decide +kernel

private def box27135_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram10_run0 0 0 0 9 (-101873547894256) true).map Grid.toRows)
private def box27135_1_gram10_right : Option (Grid 12) := box27135_1_gram10_rightRows.map Grid.ofRows
private theorem box27135_1_gram10_right_eq : splitChild? row27135Orientation.signs box27135_1_gram10_run0 0 0 0 9 (-101873547894256) true = box27135_1_gram10_right := by decide +kernel

private def box27135_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram10_left.bind (run row27135Orientation.signs 22 0x3142324142312190925021404230213052b6429665a4925332505410521052b665a453915091549093409140))).map Grid.toRows)
private def box27135_1_gram11_run0 : Option (Grid 12) := box27135_1_gram11_run0Rows.map Grid.ofRows
private theorem box27135_1_gram11_run0_eq : (box27135_1_gram10_left.bind (run row27135Orientation.signs 22 0x3142324142312190925021404230213052b6429665a4925332505410521052b665a453915091549093409140)) = box27135_1_gram11_run0 := by decide +kernel

private theorem box27135_1_gram11_run : box27135_1_gram10_left.bind (run row27135Orientation.signs 22 0x3142324142312190925021404230213052b6429665a4925332505410521052b665a453915091549093409140) = box27135_1_gram11_run0 :=
  box27135_1_gram11_run0_eq

def box27135_1_gram11 : Tree 12 := .close 22 0x3142324142312190925021404230213052b6429665a4925332505410521052b665a453915091549093409140
private theorem box27135_1_gram11_checked : box27135_1_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram11_run (by decide +kernel)

private def box27135_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram10_right.bind (run row27135Orientation.signs 13 0x6094607476a2a2313250a140521052b665a460a4a09450415490))).map Grid.toRows)
private def box27135_1_gram12_run0 : Option (Grid 12) := box27135_1_gram12_run0Rows.map Grid.ofRows
private theorem box27135_1_gram12_run0_eq : (box27135_1_gram10_right.bind (run row27135Orientation.signs 13 0x6094607476a2a2313250a140521052b665a460a4a09450415490)) = box27135_1_gram12_run0 := by decide +kernel

private theorem box27135_1_gram12_run : box27135_1_gram10_right.bind (run row27135Orientation.signs 13 0x6094607476a2a2313250a140521052b665a460a4a09450415490) = box27135_1_gram12_run0 :=
  box27135_1_gram12_run0_eq

def box27135_1_gram12 : Tree 12 := .close 13 0x6094607476a2a2313250a140521052b665a460a4a09450415490
private theorem box27135_1_gram12_checked : box27135_1_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_1_gram12_run (by decide +kernel)

def box27135_1_gram10 : Tree 12 := .split 1 0xa694 0 9 (-101873547894256) box27135_1_gram11 box27135_1_gram12
private theorem box27135_1_gram10_checked : box27135_1_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box27135_1_gram10_run box27135_1_gram10_left_eq box27135_1_gram10_right_eq box27135_1_gram11_checked box27135_1_gram12_checked

private def box27135_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram9_right.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_1_gram13_run0 : Option (Grid 12) := box27135_1_gram13_run0Rows.map Grid.ofRows
private theorem box27135_1_gram13_run0_eq : (box27135_1_gram9_right.bind (run row27135Orientation.signs 1 0x6094)) = box27135_1_gram13_run0 := by decide +kernel

private theorem box27135_1_gram13_run : box27135_1_gram9_right.bind (run row27135Orientation.signs 1 0x6094) = box27135_1_gram13_run0 :=
  box27135_1_gram13_run0_eq

private def box27135_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram13_run0 0 0 0 9 (-101873547894256) false).map Grid.toRows)
private def box27135_1_gram13_left : Option (Grid 12) := box27135_1_gram13_leftRows.map Grid.ofRows
private theorem box27135_1_gram13_left_eq : splitChild? row27135Orientation.signs box27135_1_gram13_run0 0 0 0 9 (-101873547894256) false = box27135_1_gram13_left := by decide +kernel

private def box27135_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram13_run0 0 0 0 9 (-101873547894256) true).map Grid.toRows)
private def box27135_1_gram13_right : Option (Grid 12) := box27135_1_gram13_rightRows.map Grid.ofRows
private theorem box27135_1_gram13_right_eq : splitChild? row27135Orientation.signs box27135_1_gram13_run0 0 0 0 9 (-101873547894256) true = box27135_1_gram13_right := by decide +kernel

private def box27135_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram13_left.bind (run row27135Orientation.signs 18 0x5091543195a3539195a3539195a3a394607454a09340931070a4a0946094539193409140))).map Grid.toRows)
private def box27135_1_gram14_run0 : Option (Grid 12) := box27135_1_gram14_run0Rows.map Grid.ofRows
private theorem box27135_1_gram14_run0_eq : (box27135_1_gram13_left.bind (run row27135Orientation.signs 18 0x5091543195a3539195a3539195a3a394607454a09340931070a4a0946094539193409140)) = box27135_1_gram14_run0 := by decide +kernel

private theorem box27135_1_gram14_run : box27135_1_gram13_left.bind (run row27135Orientation.signs 18 0x5091543195a3539195a3539195a3a394607454a09340931070a4a0946094539193409140) = box27135_1_gram14_run0 :=
  box27135_1_gram14_run0_eq

private def box27135_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram14_run0 0 0 4 6 (-34420373934181) false).map Grid.toRows)
private def box27135_1_gram14_left : Option (Grid 12) := box27135_1_gram14_leftRows.map Grid.ofRows
private theorem box27135_1_gram14_left_eq : splitChild? row27135Orientation.signs box27135_1_gram14_run0 0 0 4 6 (-34420373934181) false = box27135_1_gram14_left := by decide +kernel

private def box27135_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram14_run0 0 0 4 6 (-34420373934181) true).map Grid.toRows)
private def box27135_1_gram14_right : Option (Grid 12) := box27135_1_gram14_rightRows.map Grid.ofRows
private theorem box27135_1_gram14_right_eq : splitChild? row27135Orientation.signs box27135_1_gram14_run0 0 0 4 6 (-34420373934181) true = box27135_1_gram14_right := by decide +kernel

private def box27135_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram14_left.bind (run row27135Orientation.signs 12 0x764076206094706490629231325052b665a4a69460945210))).map Grid.toRows)
private def box27135_1_gram15_run0 : Option (Grid 12) := box27135_1_gram15_run0Rows.map Grid.ofRows
private theorem box27135_1_gram15_run0_eq : (box27135_1_gram14_left.bind (run row27135Orientation.signs 12 0x764076206094706490629231325052b665a4a69460945210)) = box27135_1_gram15_run0 := by decide +kernel

private theorem box27135_1_gram15_run : box27135_1_gram14_left.bind (run row27135Orientation.signs 12 0x764076206094706490629231325052b665a4a69460945210) = box27135_1_gram15_run0 :=
  box27135_1_gram15_run0_eq

def box27135_1_gram15 : Tree 12 := .close 12 0x764076206094706490629231325052b665a4a69460945210
private theorem box27135_1_gram15_checked : box27135_1_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram15_run (by decide +kernel)

private def box27135_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram14_right.bind (run row27135Orientation.signs 30 0xa29192a0a29021909250a140914052a7a09452a3a263a0729062923132507540213052b665a352a3a26370623250634052b6a6946394609465405210))).map Grid.toRows)
private def box27135_1_gram16_run0 : Option (Grid 12) := box27135_1_gram16_run0Rows.map Grid.ofRows
private theorem box27135_1_gram16_run0_eq : (box27135_1_gram14_right.bind (run row27135Orientation.signs 30 0xa29192a0a29021909250a140914052a7a09452a3a263a0729062923132507540213052b665a352a3a26370623250634052b6a6946394609465405210)) = box27135_1_gram16_run0 := by decide +kernel

private theorem box27135_1_gram16_run : box27135_1_gram14_right.bind (run row27135Orientation.signs 30 0xa29192a0a29021909250a140914052a7a09452a3a263a0729062923132507540213052b665a352a3a26370623250634052b6a6946394609465405210) = box27135_1_gram16_run0 :=
  box27135_1_gram16_run0_eq

def box27135_1_gram16 : Tree 12 := .close 30 0xa29192a0a29021909250a140914052a7a09452a3a263a0729062923132507540213052b665a352a3a26370623250634052b6a6946394609465405210
private theorem box27135_1_gram16_checked : box27135_1_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27135_1_gram16_run (by decide +kernel)

def box27135_1_gram14 : Tree 12 := .split 18 0x5091543195a3539195a3539195a3a394607454a09340931070a4a0946094539193409140 4 6 (-34420373934181) box27135_1_gram15 box27135_1_gram16
private theorem box27135_1_gram14_checked : box27135_1_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27135_1_gram14_run box27135_1_gram14_left_eq box27135_1_gram14_right_eq box27135_1_gram15_checked box27135_1_gram16_checked

private def box27135_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram13_right.bind (run row27135Orientation.signs 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310))).map Grid.toRows)
private def box27135_1_gram17_run0 : Option (Grid 12) := box27135_1_gram17_run0Rows.map Grid.ofRows
private theorem box27135_1_gram17_run0_eq : (box27135_1_gram13_right.bind (run row27135Orientation.signs 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310)) = box27135_1_gram17_run0 := by decide +kernel

private theorem box27135_1_gram17_run : box27135_1_gram13_right.bind (run row27135Orientation.signs 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310) = box27135_1_gram17_run0 :=
  box27135_1_gram17_run0_eq

private def box27135_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram17_run0 0 0 4 6 (-34420373934181) false).map Grid.toRows)
private def box27135_1_gram17_left : Option (Grid 12) := box27135_1_gram17_leftRows.map Grid.ofRows
private theorem box27135_1_gram17_left_eq : splitChild? row27135Orientation.signs box27135_1_gram17_run0 0 0 4 6 (-34420373934181) false = box27135_1_gram17_left := by decide +kernel

private def box27135_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram17_run0 0 0 4 6 (-34420373934181) true).map Grid.toRows)
private def box27135_1_gram17_right : Option (Grid 12) := box27135_1_gram17_rightRows.map Grid.ofRows
private theorem box27135_1_gram17_right_eq : splitChild? row27135Orientation.signs box27135_1_gram17_run0 0 0 4 6 (-34420373934181) true = box27135_1_gram17_right := by decide +kernel

private def box27135_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram17_left.bind (run row27135Orientation.signs 11 0x90626042423142909250325060a952b6429665a4a694))).map Grid.toRows)
private def box27135_1_gram18_run0 : Option (Grid 12) := box27135_1_gram18_run0Rows.map Grid.ofRows
private theorem box27135_1_gram18_run0_eq : (box27135_1_gram17_left.bind (run row27135Orientation.signs 11 0x90626042423142909250325060a952b6429665a4a694)) = box27135_1_gram18_run0 := by decide +kernel

private theorem box27135_1_gram18_run : box27135_1_gram17_left.bind (run row27135Orientation.signs 11 0x90626042423142909250325060a952b6429665a4a694) = box27135_1_gram18_run0 :=
  box27135_1_gram18_run0_eq

def box27135_1_gram18 : Tree 12 := .close 11 0x90626042423142909250325060a952b6429665a4a694
private theorem box27135_1_gram18_checked : box27135_1_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram18_run (by decide +kernel)

private def box27135_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram17_right.bind (run row27135Orientation.signs 6 0x90a4a072a231325052b66540))).map Grid.toRows)
private def box27135_1_gram19_run0 : Option (Grid 12) := box27135_1_gram19_run0Rows.map Grid.ofRows
private theorem box27135_1_gram19_run0_eq : (box27135_1_gram17_right.bind (run row27135Orientation.signs 6 0x90a4a072a231325052b66540)) = box27135_1_gram19_run0 := by decide +kernel

private theorem box27135_1_gram19_run : box27135_1_gram17_right.bind (run row27135Orientation.signs 6 0x90a4a072a231325052b66540) = box27135_1_gram19_run0 :=
  box27135_1_gram19_run0_eq

def box27135_1_gram19 : Tree 12 := .close 6 0x90a4a072a231325052b66540
private theorem box27135_1_gram19_checked : box27135_1_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27135_1_gram19_run (by decide +kernel)

def box27135_1_gram17 : Tree 12 := .split 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310 4 6 (-34420373934181) box27135_1_gram18 box27135_1_gram19
private theorem box27135_1_gram17_checked : box27135_1_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_1_gram17_run box27135_1_gram17_left_eq box27135_1_gram17_right_eq box27135_1_gram18_checked box27135_1_gram19_checked

def box27135_1_gram13 : Tree 12 := .split 1 0x6094 0 9 (-101873547894256) box27135_1_gram14 box27135_1_gram17
private theorem box27135_1_gram13_checked : box27135_1_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box27135_1_gram13_run box27135_1_gram13_left_eq box27135_1_gram13_right_eq box27135_1_gram14_checked box27135_1_gram17_checked

def box27135_1_gram9 : Tree 12 := .split 4 0x504154a050a4a094 4 6 (-54160013638721) box27135_1_gram10 box27135_1_gram13
private theorem box27135_1_gram9_checked : box27135_1_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_1_gram9_run box27135_1_gram9_left_eq box27135_1_gram9_right_eq box27135_1_gram10_checked box27135_1_gram13_checked

def box27135_1_gram3 : Tree 12 := .split 0 0x0 0 9 (-126892336415327) box27135_1_gram4 box27135_1_gram9
private theorem box27135_1_gram3_checked : box27135_1_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_1_gram3_run box27135_1_gram3_left_eq box27135_1_gram3_right_eq box27135_1_gram4_checked box27135_1_gram9_checked

def box27135_1_gram1 : Tree 12 := .split 0 0x0 4 6 (-93639293047801) box27135_1_gram2 box27135_1_gram3
private theorem box27135_1_gram1_checked : box27135_1_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_1_gram1_run box27135_1_gram1_left_eq box27135_1_gram1_right_eq box27135_1_gram2_checked box27135_1_gram3_checked

private def box27135_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a09450919310))).map Grid.toRows)
private def box27135_1_gram20_run0 : Option (Grid 12) := box27135_1_gram20_run0Rows.map Grid.ofRows
private theorem box27135_1_gram20_run0_eq : (box27135_1_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a09450919310)) = box27135_1_gram20_run0 := by decide +kernel

private def box27135_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram20_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0))).map Grid.toRows)
private def box27135_1_gram20_run32 : Option (Grid 12) := box27135_1_gram20_run32Rows.map Grid.ofRows
private theorem box27135_1_gram20_run32_eq : (box27135_1_gram20_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0)) = box27135_1_gram20_run32 := by decide +kernel

private def box27135_1_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram20_run32.bind (run row27135Orientation.signs 4 0x90a5a094a0535341))).map Grid.toRows)
private def box27135_1_gram20_run64 : Option (Grid 12) := box27135_1_gram20_run64Rows.map Grid.ofRows
private theorem box27135_1_gram20_run64_eq : (box27135_1_gram20_run32.bind (run row27135Orientation.signs 4 0x90a5a094a0535341)) = box27135_1_gram20_run64 := by decide +kernel

private theorem box27135_1_gram20_run : box27135_1_gram0_right.bind (run row27135Orientation.signs 68 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a09450919310) = box27135_1_gram20_run64 :=
  run_from_eq row27135Orientation.signs 32 36 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a09450919310 box27135_1_gram20_run0_eq (run_from_eq row27135Orientation.signs 32 4 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0 box27135_1_gram20_run32_eq (box27135_1_gram20_run64_eq))

private def box27135_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram20_run64 0 0 4 6 (-93639293047801) false).map Grid.toRows)
private def box27135_1_gram20_left : Option (Grid 12) := box27135_1_gram20_leftRows.map Grid.ofRows
private theorem box27135_1_gram20_left_eq : splitChild? row27135Orientation.signs box27135_1_gram20_run64 0 0 4 6 (-93639293047801) false = box27135_1_gram20_left := by decide +kernel

private def box27135_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram20_run64 0 0 4 6 (-93639293047801) true).map Grid.toRows)
private def box27135_1_gram20_right : Option (Grid 12) := box27135_1_gram20_rightRows.map Grid.ofRows
private theorem box27135_1_gram20_right_eq : splitChild? row27135Orientation.signs box27135_1_gram20_run64 0 0 4 6 (-93639293047801) true = box27135_1_gram20_right := by decide +kernel

private def box27135_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram20_left.bind (run row27135Orientation.signs 3 0x309663946094))).map Grid.toRows)
private def box27135_1_gram21_run0 : Option (Grid 12) := box27135_1_gram21_run0Rows.map Grid.ofRows
private theorem box27135_1_gram21_run0_eq : (box27135_1_gram20_left.bind (run row27135Orientation.signs 3 0x309663946094)) = box27135_1_gram21_run0 := by decide +kernel

private theorem box27135_1_gram21_run : box27135_1_gram20_left.bind (run row27135Orientation.signs 3 0x309663946094) = box27135_1_gram21_run0 :=
  box27135_1_gram21_run0_eq

def box27135_1_gram21 : Tree 12 := .close 3 0x309663946094
private theorem box27135_1_gram21_checked : box27135_1_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram21_run (by decide +kernel)

private def box27135_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram20_right.bind (run row27135Orientation.signs 32 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_1_gram22_run0 : Option (Grid 12) := box27135_1_gram22_run0Rows.map Grid.ofRows
private theorem box27135_1_gram22_run0_eq : (box27135_1_gram20_right.bind (run row27135Orientation.signs 32 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_1_gram22_run0 := by decide +kernel

private def box27135_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram22_run0.bind (run row27135Orientation.signs 32 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053))).map Grid.toRows)
private def box27135_1_gram22_run32 : Option (Grid 12) := box27135_1_gram22_run32Rows.map Grid.ofRows
private theorem box27135_1_gram22_run32_eq : (box27135_1_gram22_run0.bind (run row27135Orientation.signs 32 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053)) = box27135_1_gram22_run32 := by decide +kernel

private def box27135_1_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram22_run32.bind (run row27135Orientation.signs 32 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490))).map Grid.toRows)
private def box27135_1_gram22_run64 : Option (Grid 12) := box27135_1_gram22_run64Rows.map Grid.ofRows
private theorem box27135_1_gram22_run64_eq : (box27135_1_gram22_run32.bind (run row27135Orientation.signs 32 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490)) = box27135_1_gram22_run64 := by decide +kernel

private def box27135_1_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram22_run64.bind (run row27135Orientation.signs 8 0x90a5a0946072504195a0549090a570a4))).map Grid.toRows)
private def box27135_1_gram22_run96 : Option (Grid 12) := box27135_1_gram22_run96Rows.map Grid.ofRows
private theorem box27135_1_gram22_run96_eq : (box27135_1_gram22_run64.bind (run row27135Orientation.signs 8 0x90a5a0946072504195a0549090a570a4)) = box27135_1_gram22_run96 := by decide +kernel

private theorem box27135_1_gram22_run : box27135_1_gram20_right.bind (run row27135Orientation.signs 104 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_1_gram22_run96 :=
  run_from_eq row27135Orientation.signs 32 72 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_1_gram22_run0_eq (run_from_eq row27135Orientation.signs 32 40 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053 box27135_1_gram22_run32_eq (run_from_eq row27135Orientation.signs 32 8 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490 box27135_1_gram22_run64_eq (box27135_1_gram22_run96_eq)))

private def box27135_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram22_run96 0 0 4 6 (-54160013638721) false).map Grid.toRows)
private def box27135_1_gram22_left : Option (Grid 12) := box27135_1_gram22_leftRows.map Grid.ofRows
private theorem box27135_1_gram22_left_eq : splitChild? row27135Orientation.signs box27135_1_gram22_run96 0 0 4 6 (-54160013638721) false = box27135_1_gram22_left := by decide +kernel

private def box27135_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_1_gram22_run96 0 0 4 6 (-54160013638721) true).map Grid.toRows)
private def box27135_1_gram22_right : Option (Grid 12) := box27135_1_gram22_rightRows.map Grid.ofRows
private theorem box27135_1_gram22_right_eq : splitChild? row27135Orientation.signs box27135_1_gram22_run96 0 0 4 6 (-54160013638721) true = box27135_1_gram22_right := by decide +kernel

private def box27135_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram22_left.bind (run row27135Orientation.signs 8 0xa072a2313250a140521052b665a4a694))).map Grid.toRows)
private def box27135_1_gram23_run0 : Option (Grid 12) := box27135_1_gram23_run0Rows.map Grid.ofRows
private theorem box27135_1_gram23_run0_eq : (box27135_1_gram22_left.bind (run row27135Orientation.signs 8 0xa072a2313250a140521052b665a4a694)) = box27135_1_gram23_run0 := by decide +kernel

private theorem box27135_1_gram23_run : box27135_1_gram22_left.bind (run row27135Orientation.signs 8 0xa072a2313250a140521052b665a4a694) = box27135_1_gram23_run0 :=
  box27135_1_gram23_run0_eq

def box27135_1_gram23 : Tree 12 := .close 8 0xa072a2313250a140521052b665a4a694
private theorem box27135_1_gram23_checked : box27135_1_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_1_gram23_run (by decide +kernel)

private def box27135_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_1_gram22_right.bind (run row27135Orientation.signs 14 0xa072a2313250213052a7a2313250a140521052b65041549075406540))).map Grid.toRows)
private def box27135_1_gram24_run0 : Option (Grid 12) := box27135_1_gram24_run0Rows.map Grid.ofRows
private theorem box27135_1_gram24_run0_eq : (box27135_1_gram22_right.bind (run row27135Orientation.signs 14 0xa072a2313250213052a7a2313250a140521052b65041549075406540)) = box27135_1_gram24_run0 := by decide +kernel

private theorem box27135_1_gram24_run : box27135_1_gram22_right.bind (run row27135Orientation.signs 14 0xa072a2313250213052a7a2313250a140521052b65041549075406540) = box27135_1_gram24_run0 :=
  box27135_1_gram24_run0_eq

def box27135_1_gram24 : Tree 12 := .close 14 0xa072a2313250213052a7a2313250a140521052b65041549075406540
private theorem box27135_1_gram24_checked : box27135_1_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box27135_1_gram24_run (by decide +kernel)

def box27135_1_gram22 : Tree 12 := .split 104 0x90a5a0946072504195a0549090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 4 6 (-54160013638721) box27135_1_gram23 box27135_1_gram24
private theorem box27135_1_gram22_checked : box27135_1_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27135_1_gram22_run box27135_1_gram22_left_eq box27135_1_gram22_right_eq box27135_1_gram23_checked box27135_1_gram24_checked

def box27135_1_gram20 : Tree 12 := .split 68 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a0945041549090a5a09450919310 4 6 (-93639293047801) box27135_1_gram21 box27135_1_gram22
private theorem box27135_1_gram20_checked : box27135_1_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_1_gram20_run box27135_1_gram20_left_eq box27135_1_gram20_right_eq box27135_1_gram21_checked box27135_1_gram22_checked

def box27135_1_gram0 : Tree 12 := .split 11 0x21303210213032102130321064a9a043904121303210 0 9 (-76854759373185) box27135_1_gram1 box27135_1_gram20
private theorem box27135_1_gram0_checked : box27135_1_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_1_start = true :=
  Tree.checkToFrom_split_eq box27135_1_gram0_run box27135_1_gram0_left_eq box27135_1_gram0_right_eq box27135_1_gram1_checked box27135_1_gram20_checked

def box27135_1 : CoherenceTree 12 := .box box27135_1_gram0

theorem box27135_1_checked : box27135_1.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27135_1_gram0)
    box27135_1_start_eq box27135_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

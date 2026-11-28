module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram1_right.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130329681949321))).map Grid.toRows)
private def box5674_10_gram65_run0 : Option (Grid 12) := box5674_10_gram65_run0Rows.map Grid.ofRows
private theorem box5674_10_gram65_run0_eq : (box5674_10_gram1_right.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130329681949321)) = box5674_10_gram65_run0 := by decide +kernel

private def box5674_10_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_run0.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969162932121303210329693212130321032969162932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329693212130))).map Grid.toRows)
private def box5674_10_gram65_run8 : Option (Grid 12) := box5674_10_gram65_run8Rows.map Grid.ofRows
private theorem box5674_10_gram65_run8_eq : (box5674_10_gram65_run0.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969162932121303210329693212130321032969162932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329693212130)) = box5674_10_gram65_run8 := by decide +kernel

private def box5674_10_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_run8.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296932121303210329693212130321032969162932121303210329693212130))).map Grid.toRows)
private def box5674_10_gram65_run16 : Option (Grid 12) := box5674_10_gram65_run16Rows.map Grid.ofRows
private theorem box5674_10_gram65_run16_eq : (box5674_10_gram65_run8.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296932121303210329693212130321032969162932121303210329693212130)) = box5674_10_gram65_run16 := by decide +kernel

private def box5674_10_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_run16.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210))).map Grid.toRows)
private def box5674_10_gram65_run24 : Option (Grid 12) := box5674_10_gram65_run24Rows.map Grid.ofRows
private theorem box5674_10_gram65_run24_eq : (box5674_10_gram65_run16.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210)) = box5674_10_gram65_run24 := by decide +kernel

private def box5674_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_run24.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969162932121303210329693212130321032969162932121303210))).map Grid.toRows)
private def box5674_10_gram65_run32 : Option (Grid 12) := box5674_10_gram65_run32Rows.map Grid.ofRows
private theorem box5674_10_gram65_run32_eq : (box5674_10_gram65_run24.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969162932121303210329693212130321032969162932121303210)) = box5674_10_gram65_run32 := by decide +kernel

private def box5674_10_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_run32.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_10_gram65_run40 : Option (Grid 12) := box5674_10_gram65_run40Rows.map Grid.ofRows
private theorem box5674_10_gram65_run40_eq : (box5674_10_gram65_run32.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329691629321213032103296)) = box5674_10_gram65_run40 := by decide +kernel

private def box5674_10_gram65_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_run40.bind (run row5674Orientation.signs 5 0x3296b293936291629321))).map Grid.toRows)
private def box5674_10_gram65_run48 : Option (Grid 12) := box5674_10_gram65_run48Rows.map Grid.ofRows
private theorem box5674_10_gram65_run48_eq : (box5674_10_gram65_run40.bind (run row5674Orientation.signs 5 0x3296b293936291629321)) = box5674_10_gram65_run48 := by decide +kernel

private theorem box5674_10_gram65_run : box5674_10_gram1_right.bind (run row5674Orientation.signs 53 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130329681949321) = box5674_10_gram65_run48 :=
  run_from_eq row5674Orientation.signs 8 45 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130329681949321 box5674_10_gram65_run0_eq (run_from_eq row5674Orientation.signs 8 37 0x3296b2939362916293212130321032969162932121303210329693212130321032969162932121303210329693212130321032969321213032103296916293212130321032969321213032103296932121303210329693212130 box5674_10_gram65_run8_eq (run_from_eq row5674Orientation.signs 8 29 0x3296b29393629162932121303210329691629321213032103296932121303210329691629321213032103296932121303210329693212130321032969162932121303210329693212130 box5674_10_gram65_run16_eq (run_from_eq row5674Orientation.signs 8 21 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210 box5674_10_gram65_run24_eq (run_from_eq row5674Orientation.signs 8 13 0x3296b2939362916293212130321032969162932121303210329693212130321032969162932121303210 box5674_10_gram65_run32_eq (run_from_eq row5674Orientation.signs 8 5 0x3296b29393629162932121303210329691629321213032103296 box5674_10_gram65_run40_eq (box5674_10_gram65_run48_eq))))))

private def box5674_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram65_run48 0 0 7 9 (-161990188302143) false).map Grid.toRows)
private def box5674_10_gram65_left : Option (Grid 12) := box5674_10_gram65_leftRows.map Grid.ofRows
private theorem box5674_10_gram65_left_eq : splitChild? row5674Orientation.signs box5674_10_gram65_run48 0 0 7 9 (-161990188302143) false = box5674_10_gram65_left := by decide +kernel

private def box5674_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram65_run48 0 0 7 9 (-161990188302143) true).map Grid.toRows)
private def box5674_10_gram65_right : Option (Grid 12) := box5674_10_gram65_rightRows.map Grid.ofRows
private theorem box5674_10_gram65_right_eq : splitChild? row5674Orientation.signs box5674_10_gram65_run48 0 0 7 9 (-161990188302143) true = box5674_10_gram65_right := by decide +kernel

private def box5674_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_left.bind (run row5674Orientation.signs 8 0x321021b63296b184b293932121303210b4978197329671b3b162b9329261932121303210))).map Grid.toRows)
private def box5674_10_gram66_run0 : Option (Grid 12) := box5674_10_gram66_run0Rows.map Grid.ofRows
private theorem box5674_10_gram66_run0_eq : (box5674_10_gram65_left.bind (run row5674Orientation.signs 8 0x321021b63296b184b293932121303210b4978197329671b3b162b9329261932121303210)) = box5674_10_gram66_run0 := by decide +kernel

private def box5674_10_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram66_run0.bind (run row5674Orientation.signs 8 0x321021b63296b184b293932121303210b4978197))).map Grid.toRows)
private def box5674_10_gram66_run8 : Option (Grid 12) := box5674_10_gram66_run8Rows.map Grid.ofRows
private theorem box5674_10_gram66_run8_eq : (box5674_10_gram66_run0.bind (run row5674Orientation.signs 8 0x321021b63296b184b293932121303210b4978197)) = box5674_10_gram66_run8 := by decide +kernel

private def box5674_10_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram66_run8.bind (run row5674Orientation.signs 2 0x321021b6))).map Grid.toRows)
private def box5674_10_gram66_run16 : Option (Grid 12) := box5674_10_gram66_run16Rows.map Grid.ofRows
private theorem box5674_10_gram66_run16_eq : (box5674_10_gram66_run8.bind (run row5674Orientation.signs 2 0x321021b6)) = box5674_10_gram66_run16 := by decide +kernel

private theorem box5674_10_gram66_run : box5674_10_gram65_left.bind (run row5674Orientation.signs 18 0x321021b63296b184b293932121303210b4978197329671b3b162b9329261932121303210) = box5674_10_gram66_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x321021b63296b184b293932121303210b4978197329671b3b162b9329261932121303210 box5674_10_gram66_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x321021b63296b184b293932121303210b4978197 box5674_10_gram66_run8_eq (box5674_10_gram66_run16_eq))

def box5674_10_gram66 : Tree 12 := .close 18 0x321021b63296b184b293932121303210b4978197329671b3b162b9329261932121303210
private theorem box5674_10_gram66_checked : box5674_10_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram66_run (by decide +kernel)

private def box5674_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram65_right.bind (run row5674Orientation.signs 2 0x53a7a397))).map Grid.toRows)
private def box5674_10_gram67_run0 : Option (Grid 12) := box5674_10_gram67_run0Rows.map Grid.ofRows
private theorem box5674_10_gram67_run0_eq : (box5674_10_gram65_right.bind (run row5674Orientation.signs 2 0x53a7a397)) = box5674_10_gram67_run0 := by decide +kernel

private theorem box5674_10_gram67_run : box5674_10_gram65_right.bind (run row5674Orientation.signs 2 0x53a7a397) = box5674_10_gram67_run0 :=
  box5674_10_gram67_run0_eq

private def box5674_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram67_run0 0 0 3 9 (-96877717937097) false).map Grid.toRows)
private def box5674_10_gram67_left : Option (Grid 12) := box5674_10_gram67_leftRows.map Grid.ofRows
private theorem box5674_10_gram67_left_eq : splitChild? row5674Orientation.signs box5674_10_gram67_run0 0 0 3 9 (-96877717937097) false = box5674_10_gram67_left := by decide +kernel

private def box5674_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram67_run0 0 0 3 9 (-96877717937097) true).map Grid.toRows)
private def box5674_10_gram67_right : Option (Grid 12) := box5674_10_gram67_rightRows.map Grid.ofRows
private theorem box5674_10_gram67_right_eq : splitChild? row5674Orientation.signs box5674_10_gram67_run0 0 0 3 9 (-96877717937097) true = box5674_10_gram67_right := by decide +kernel

private def box5674_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram67_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram68_run0 : Option (Grid 12) := box5674_10_gram68_run0Rows.map Grid.ofRows
private theorem box5674_10_gram68_run0_eq : (box5674_10_gram67_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram68_run0 := by decide +kernel

private theorem box5674_10_gram68_run : box5674_10_gram67_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram68_run0 :=
  box5674_10_gram68_run0_eq

def box5674_10_gram68 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram68_checked : box5674_10_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram68_run (by decide +kernel)

private def box5674_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram67_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3a2b3ba939263b932))).map Grid.toRows)
private def box5674_10_gram69_run0 : Option (Grid 12) := box5674_10_gram69_run0Rows.map Grid.ofRows
private theorem box5674_10_gram69_run0_eq : (box5674_10_gram67_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3a2b3ba939263b932)) = box5674_10_gram69_run0 := by decide +kernel

private def box5674_10_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram69_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_10_gram69_run8 : Option (Grid 12) := box5674_10_gram69_run8Rows.map Grid.ofRows
private theorem box5674_10_gram69_run8_eq : (box5674_10_gram69_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_10_gram69_run8 := by decide +kernel

private theorem box5674_10_gram69_run : box5674_10_gram67_right.bind (run row5674Orientation.signs 9 0xba32a3973296a29595b3a2b3ba939263b932) = box5674_10_gram69_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba32a3973296a29595b3a2b3ba939263b932 box5674_10_gram69_run0_eq (box5674_10_gram69_run8_eq)

def box5674_10_gram69 : Tree 12 := .close 9 0xba32a3973296a29595b3a2b3ba939263b932
private theorem box5674_10_gram69_checked : box5674_10_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram69_run (by decide +kernel)

def box5674_10_gram67 : Tree 12 := .split 2 0x53a7a397 3 9 (-96877717937097) box5674_10_gram68 box5674_10_gram69
private theorem box5674_10_gram67_checked : box5674_10_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram67_run box5674_10_gram67_left_eq box5674_10_gram67_right_eq box5674_10_gram68_checked box5674_10_gram69_checked

def box5674_10_gram65 : Tree 12 := .split 53 0x3296b293936291629321213032103296916293212130321032969321213032103296916293212130321032969321213032103296932121303210329691629321213032103296932121303210329693212130321032969321213032103296916293212130329681949321 7 9 (-161990188302143) box5674_10_gram66 box5674_10_gram67
theorem box5674_10_gram65_checked : box5674_10_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram65_run box5674_10_gram65_left_eq box5674_10_gram65_right_eq box5674_10_gram66_checked box5674_10_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box02.Bounds

/-! # Gram checks for row 27702 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093))).map Grid.toRows)
private def box27702_2_gram31_run0 : Option (Grid 12) := box27702_2_gram31_run0Rows.map Grid.ofRows
private theorem box27702_2_gram31_run0_eq : (box27702_2_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093)) = box27702_2_gram31_run0 := by decide +kernel

private theorem box27702_2_gram31_run : box27702_2_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093) = box27702_2_gram31_run0 :=
  box27702_2_gram31_run0_eq

private def box27702_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram31_run0 0 0 1 11 (60403547907083) false).map Grid.toRows)
private def box27702_2_gram31_left : Option (Grid 12) := box27702_2_gram31_leftRows.map Grid.ofRows
private theorem box27702_2_gram31_left_eq : splitChild? row27702Orientation.signs box27702_2_gram31_run0 0 0 1 11 (60403547907083) false = box27702_2_gram31_left := by decide +kernel

private def box27702_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram31_run0 0 0 1 11 (60403547907083) true).map Grid.toRows)
private def box27702_2_gram31_right : Option (Grid 12) := box27702_2_gram31_rightRows.map Grid.ofRows
private theorem box27702_2_gram31_right_eq : splitChild? row27702Orientation.signs box27702_2_gram31_run0 0 0 1 11 (60403547907083) true = box27702_2_gram31_right := by decide +kernel

private theorem box27702_2_gram32_run : box27702_2_gram31_left.bind (run row27702Orientation.signs 0 0x0) = box27702_2_gram31_left :=
  run_from_zero row27702Orientation.signs 0 box27702_2_gram31_left

private def box27702_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram31_left 0 0 3 11 (-82913654785435) false).map Grid.toRows)
private def box27702_2_gram32_left : Option (Grid 12) := box27702_2_gram32_leftRows.map Grid.ofRows
private theorem box27702_2_gram32_left_eq : splitChild? row27702Orientation.signs box27702_2_gram31_left 0 0 3 11 (-82913654785435) false = box27702_2_gram32_left := by decide +kernel

private def box27702_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram31_left 0 0 3 11 (-82913654785435) true).map Grid.toRows)
private def box27702_2_gram32_right : Option (Grid 12) := box27702_2_gram32_rightRows.map Grid.ofRows
private theorem box27702_2_gram32_right_eq : splitChild? row27702Orientation.signs box27702_2_gram31_left 0 0 3 11 (-82913654785435) true = box27702_2_gram32_right := by decide +kernel

private def box27702_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram32_left.bind (run row27702Orientation.signs 3 0x63b9b04343b1))).map Grid.toRows)
private def box27702_2_gram33_run0 : Option (Grid 12) := box27702_2_gram33_run0Rows.map Grid.ofRows
private theorem box27702_2_gram33_run0_eq : (box27702_2_gram32_left.bind (run row27702Orientation.signs 3 0x63b9b04343b1)) = box27702_2_gram33_run0 := by decide +kernel

private theorem box27702_2_gram33_run : box27702_2_gram32_left.bind (run row27702Orientation.signs 3 0x63b9b04343b1) = box27702_2_gram33_run0 :=
  box27702_2_gram33_run0_eq

private def box27702_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram33_run0 0 0 1 11 (38078538915484) false).map Grid.toRows)
private def box27702_2_gram33_left : Option (Grid 12) := box27702_2_gram33_leftRows.map Grid.ofRows
private theorem box27702_2_gram33_left_eq : splitChild? row27702Orientation.signs box27702_2_gram33_run0 0 0 1 11 (38078538915484) false = box27702_2_gram33_left := by decide +kernel

private def box27702_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram33_run0 0 0 1 11 (38078538915484) true).map Grid.toRows)
private def box27702_2_gram33_right : Option (Grid 12) := box27702_2_gram33_rightRows.map Grid.ofRows
private theorem box27702_2_gram33_right_eq : splitChild? row27702Orientation.signs box27702_2_gram33_run0 0 0 1 11 (38078538915484) true = box27702_2_gram33_right := by decide +kernel

private def box27702_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram33_left.bind (run row27702Orientation.signs 16 0x321032b992b6b263b2612130b210321032b621b0b210619464b3914343b1b031))).map Grid.toRows)
private def box27702_2_gram34_run0 : Option (Grid 12) := box27702_2_gram34_run0Rows.map Grid.ofRows
private theorem box27702_2_gram34_run0_eq : (box27702_2_gram33_left.bind (run row27702Orientation.signs 16 0x321032b992b6b263b2612130b210321032b621b0b210619464b3914343b1b031)) = box27702_2_gram34_run0 := by decide +kernel

private theorem box27702_2_gram34_run : box27702_2_gram33_left.bind (run row27702Orientation.signs 16 0x321032b992b6b263b2612130b210321032b621b0b210619464b3914343b1b031) = box27702_2_gram34_run0 :=
  box27702_2_gram34_run0_eq

def box27702_2_gram34 : Tree 12 := .close 16 0x321032b992b6b263b2612130b210321032b621b0b210619464b3914343b1b031
private theorem box27702_2_gram34_checked : box27702_2_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram34_run (by decide +kernel)

private def box27702_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram33_right.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_2_gram35_run0 : Option (Grid 12) := box27702_2_gram35_run0Rows.map Grid.ofRows
private theorem box27702_2_gram35_run0_eq : (box27702_2_gram33_right.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_2_gram35_run0 := by decide +kernel

private theorem box27702_2_gram35_run : box27702_2_gram33_right.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_2_gram35_run0 :=
  box27702_2_gram35_run0_eq

private def box27702_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram35_run0 0 0 3 11 (-103244077464415) false).map Grid.toRows)
private def box27702_2_gram35_left : Option (Grid 12) := box27702_2_gram35_leftRows.map Grid.ofRows
private theorem box27702_2_gram35_left_eq : splitChild? row27702Orientation.signs box27702_2_gram35_run0 0 0 3 11 (-103244077464415) false = box27702_2_gram35_left := by decide +kernel

private def box27702_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram35_run0 0 0 3 11 (-103244077464415) true).map Grid.toRows)
private def box27702_2_gram35_right : Option (Grid 12) := box27702_2_gram35_rightRows.map Grid.ofRows
private theorem box27702_2_gram35_right_eq : splitChild? row27702Orientation.signs box27702_2_gram35_run0 0 0 3 11 (-103244077464415) true = box27702_2_gram35_right := by decide +kernel

private def box27702_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram35_left.bind (run row27702Orientation.signs 32 0x42a7a4b3a253a2b152b142b1b26121303210a1b8ba855263613285b1326152b021b061b38193b263b261619491b361b38593856363b9a3b891b898b365b364b3ba5350b1b031))).map Grid.toRows)
private def box27702_2_gram36_run0 : Option (Grid 12) := box27702_2_gram36_run0Rows.map Grid.ofRows
private theorem box27702_2_gram36_run0_eq : (box27702_2_gram35_left.bind (run row27702Orientation.signs 32 0x42a7a4b3a253a2b152b142b1b26121303210a1b8ba855263613285b1326152b021b061b38193b263b261619491b361b38593856363b9a3b891b898b365b364b3ba5350b1b031)) = box27702_2_gram36_run0 := by decide +kernel

private def box27702_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram36_run0.bind (run row27702Orientation.signs 3 0x42a7a4b3a253))).map Grid.toRows)
private def box27702_2_gram36_run32 : Option (Grid 12) := box27702_2_gram36_run32Rows.map Grid.ofRows
private theorem box27702_2_gram36_run32_eq : (box27702_2_gram36_run0.bind (run row27702Orientation.signs 3 0x42a7a4b3a253)) = box27702_2_gram36_run32 := by decide +kernel

private theorem box27702_2_gram36_run : box27702_2_gram35_left.bind (run row27702Orientation.signs 35 0x42a7a4b3a253a2b152b142b1b26121303210a1b8ba855263613285b1326152b021b061b38193b263b261619491b361b38593856363b9a3b891b898b365b364b3ba5350b1b031) = box27702_2_gram36_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0x42a7a4b3a253a2b152b142b1b26121303210a1b8ba855263613285b1326152b021b061b38193b263b261619491b361b38593856363b9a3b891b898b365b364b3ba5350b1b031 box27702_2_gram36_run0_eq (box27702_2_gram36_run32_eq)

def box27702_2_gram36 : Tree 12 := .close 35 0x42a7a4b3a253a2b152b142b1b26121303210a1b8ba855263613285b1326152b021b061b38193b263b261619491b361b38593856363b9a3b891b898b365b364b3ba5350b1b031
private theorem box27702_2_gram36_checked : box27702_2_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram36_run (by decide +kernel)

private def box27702_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram35_right.bind (run row27702Orientation.signs 8 0xb36232b1b210321021b3b26332b1b031))).map Grid.toRows)
private def box27702_2_gram37_run0 : Option (Grid 12) := box27702_2_gram37_run0Rows.map Grid.ofRows
private theorem box27702_2_gram37_run0_eq : (box27702_2_gram35_right.bind (run row27702Orientation.signs 8 0xb36232b1b210321021b3b26332b1b031)) = box27702_2_gram37_run0 := by decide +kernel

private theorem box27702_2_gram37_run : box27702_2_gram35_right.bind (run row27702Orientation.signs 8 0xb36232b1b210321021b3b26332b1b031) = box27702_2_gram37_run0 :=
  box27702_2_gram37_run0_eq

def box27702_2_gram37 : Tree 12 := .close 8 0xb36232b1b210321021b3b26332b1b031
private theorem box27702_2_gram37_checked : box27702_2_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram37_run (by decide +kernel)

def box27702_2_gram35 : Tree 12 := .split 3 0x321021b0b031 3 11 (-103244077464415) box27702_2_gram36 box27702_2_gram37
private theorem box27702_2_gram35_checked : box27702_2_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram35_run box27702_2_gram35_left_eq box27702_2_gram35_right_eq box27702_2_gram36_checked box27702_2_gram37_checked

def box27702_2_gram33 : Tree 12 := .split 3 0x63b9b04343b1 1 11 (38078538915484) box27702_2_gram34 box27702_2_gram35
private theorem box27702_2_gram33_checked : box27702_2_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram33_run box27702_2_gram33_left_eq box27702_2_gram33_right_eq box27702_2_gram34_checked box27702_2_gram35_checked

private def box27702_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram32_right.bind (run row27702Orientation.signs 19 0x603160212130612063b932b6609464b361b361439043b341b4314031b21043b964b3b04343b1))).map Grid.toRows)
private def box27702_2_gram38_run0 : Option (Grid 12) := box27702_2_gram38_run0Rows.map Grid.ofRows
private theorem box27702_2_gram38_run0_eq : (box27702_2_gram32_right.bind (run row27702Orientation.signs 19 0x603160212130612063b932b6609464b361b361439043b341b4314031b21043b964b3b04343b1)) = box27702_2_gram38_run0 := by decide +kernel

private theorem box27702_2_gram38_run : box27702_2_gram32_right.bind (run row27702Orientation.signs 19 0x603160212130612063b932b6609464b361b361439043b341b4314031b21043b964b3b04343b1) = box27702_2_gram38_run0 :=
  box27702_2_gram38_run0_eq

def box27702_2_gram38 : Tree 12 := .close 19 0x603160212130612063b932b6609464b361b361439043b341b4314031b21043b964b3b04343b1
private theorem box27702_2_gram38_checked : box27702_2_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram38_run (by decide +kernel)

def box27702_2_gram32 : Tree 12 := .split 0 0x0 3 11 (-82913654785435) box27702_2_gram33 box27702_2_gram38
private theorem box27702_2_gram32_checked : box27702_2_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram32_run box27702_2_gram32_left_eq box27702_2_gram32_right_eq box27702_2_gram33_checked box27702_2_gram38_checked

private def box27702_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram31_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_2_gram39_run0 : Option (Grid 12) := box27702_2_gram39_run0Rows.map Grid.ofRows
private theorem box27702_2_gram39_run0_eq : (box27702_2_gram31_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_2_gram39_run0 := by decide +kernel

private theorem box27702_2_gram39_run : box27702_2_gram31_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_2_gram39_run0 :=
  box27702_2_gram39_run0_eq

private def box27702_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram39_run0 0 0 3 11 (-82913654785435) false).map Grid.toRows)
private def box27702_2_gram39_left : Option (Grid 12) := box27702_2_gram39_leftRows.map Grid.ofRows
private theorem box27702_2_gram39_left_eq : splitChild? row27702Orientation.signs box27702_2_gram39_run0 0 0 3 11 (-82913654785435) false = box27702_2_gram39_left := by decide +kernel

private def box27702_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram39_run0 0 0 3 11 (-82913654785435) true).map Grid.toRows)
private def box27702_2_gram39_right : Option (Grid 12) := box27702_2_gram39_rightRows.map Grid.ofRows
private theorem box27702_2_gram39_right_eq : splitChild? row27702Orientation.signs box27702_2_gram39_run0 0 0 3 11 (-82913654785435) true = box27702_2_gram39_right := by decide +kernel

private def box27702_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram39_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_2_gram40_run0 : Option (Grid 12) := box27702_2_gram40_run0Rows.map Grid.ofRows
private theorem box27702_2_gram40_run0_eq : (box27702_2_gram39_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_2_gram40_run0 := by decide +kernel

private theorem box27702_2_gram40_run : box27702_2_gram39_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_2_gram40_run0 :=
  box27702_2_gram40_run0_eq

private def box27702_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram40_run0 0 0 1 11 (82728556898682) false).map Grid.toRows)
private def box27702_2_gram40_left : Option (Grid 12) := box27702_2_gram40_leftRows.map Grid.ofRows
private theorem box27702_2_gram40_left_eq : splitChild? row27702Orientation.signs box27702_2_gram40_run0 0 0 1 11 (82728556898682) false = box27702_2_gram40_left := by decide +kernel

private def box27702_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram40_run0 0 0 1 11 (82728556898682) true).map Grid.toRows)
private def box27702_2_gram40_right : Option (Grid 12) := box27702_2_gram40_rightRows.map Grid.ofRows
private theorem box27702_2_gram40_right_eq : splitChild? row27702Orientation.signs box27702_2_gram40_run0 0 0 1 11 (82728556898682) true = box27702_2_gram40_right := by decide +kernel

private theorem box27702_2_gram41_run : box27702_2_gram40_left.bind (run row27702Orientation.signs 0 0x0) = box27702_2_gram40_left :=
  run_from_zero row27702Orientation.signs 0 box27702_2_gram40_left

private def box27702_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram40_left 0 0 3 11 (-103244077464415) false).map Grid.toRows)
private def box27702_2_gram41_left : Option (Grid 12) := box27702_2_gram41_leftRows.map Grid.ofRows
private theorem box27702_2_gram41_left_eq : splitChild? row27702Orientation.signs box27702_2_gram40_left 0 0 3 11 (-103244077464415) false = box27702_2_gram41_left := by decide +kernel

private def box27702_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram40_left 0 0 3 11 (-103244077464415) true).map Grid.toRows)
private def box27702_2_gram41_right : Option (Grid 12) := box27702_2_gram41_rightRows.map Grid.ofRows
private theorem box27702_2_gram41_right_eq : splitChild? row27702Orientation.signs box27702_2_gram40_left 0 0 3 11 (-103244077464415) true = box27702_2_gram41_right := by decide +kernel

private def box27702_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram41_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_2_gram42_run0 : Option (Grid 12) := box27702_2_gram42_run0Rows.map Grid.ofRows
private theorem box27702_2_gram42_run0_eq : (box27702_2_gram41_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031)) = box27702_2_gram42_run0 := by decide +kernel

private theorem box27702_2_gram42_run : box27702_2_gram41_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031) = box27702_2_gram42_run0 :=
  box27702_2_gram42_run0_eq

private def box27702_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram42_run0 0 0 1 11 (71566052402882) false).map Grid.toRows)
private def box27702_2_gram42_left : Option (Grid 12) := box27702_2_gram42_leftRows.map Grid.ofRows
private theorem box27702_2_gram42_left_eq : splitChild? row27702Orientation.signs box27702_2_gram42_run0 0 0 1 11 (71566052402882) false = box27702_2_gram42_left := by decide +kernel

private def box27702_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram42_run0 0 0 1 11 (71566052402882) true).map Grid.toRows)
private def box27702_2_gram42_right : Option (Grid 12) := box27702_2_gram42_rightRows.map Grid.ofRows
private theorem box27702_2_gram42_right_eq : splitChild? row27702Orientation.signs box27702_2_gram42_run0 0 0 1 11 (71566052402882) true = box27702_2_gram42_right := by decide +kernel

private def box27702_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram42_left.bind (run row27702Orientation.signs 27 0x32a5a274a472a2b152b142b1b26121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031))).map Grid.toRows)
private def box27702_2_gram43_run0 : Option (Grid 12) := box27702_2_gram43_run0Rows.map Grid.ofRows
private theorem box27702_2_gram43_run0_eq : (box27702_2_gram42_left.bind (run row27702Orientation.signs 27 0x32a5a274a472a2b152b142b1b26121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031)) = box27702_2_gram43_run0 := by decide +kernel

private theorem box27702_2_gram43_run : box27702_2_gram42_left.bind (run row27702Orientation.signs 27 0x32a5a274a472a2b152b142b1b26121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031) = box27702_2_gram43_run0 :=
  box27702_2_gram43_run0_eq

def box27702_2_gram43 : Tree 12 := .close 27 0x32a5a274a472a2b152b142b1b26121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031
private theorem box27702_2_gram43_checked : box27702_2_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram43_run (by decide +kernel)

private def box27702_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram42_right.bind (run row27702Orientation.signs 3 0x534154b143b1))).map Grid.toRows)
private def box27702_2_gram44_run0 : Option (Grid 12) := box27702_2_gram44_run0Rows.map Grid.ofRows
private theorem box27702_2_gram44_run0_eq : (box27702_2_gram42_right.bind (run row27702Orientation.signs 3 0x534154b143b1)) = box27702_2_gram44_run0 := by decide +kernel

private theorem box27702_2_gram44_run : box27702_2_gram42_right.bind (run row27702Orientation.signs 3 0x534154b143b1) = box27702_2_gram44_run0 :=
  box27702_2_gram44_run0_eq

private def box27702_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram44_run0 0 0 3 11 (-113409288803905) false).map Grid.toRows)
private def box27702_2_gram44_left : Option (Grid 12) := box27702_2_gram44_leftRows.map Grid.ofRows
private theorem box27702_2_gram44_left_eq : splitChild? row27702Orientation.signs box27702_2_gram44_run0 0 0 3 11 (-113409288803905) false = box27702_2_gram44_left := by decide +kernel

private def box27702_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram44_run0 0 0 3 11 (-113409288803905) true).map Grid.toRows)
private def box27702_2_gram44_right : Option (Grid 12) := box27702_2_gram44_rightRows.map Grid.ofRows
private theorem box27702_2_gram44_right_eq : splitChild? row27702Orientation.signs box27702_2_gram44_run0 0 0 3 11 (-113409288803905) true = box27702_2_gram44_right := by decide +kernel

private def box27702_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram44_left.bind (run row27702Orientation.signs 32 0x32a552a4a274a253a47254b1a2b142b021b0b4905290a4b842a792b6a2b39083b26350b1b26121b0b4903210a4b8b06284b1b2615261b490216061b380b384938193b08390836083ba538091914086b963b9a3b852b6a1b561b598b365b391b3ba53b031))).map Grid.toRows)
private def box27702_2_gram45_run0 : Option (Grid 12) := box27702_2_gram45_run0Rows.map Grid.ofRows
private theorem box27702_2_gram45_run0_eq : (box27702_2_gram44_left.bind (run row27702Orientation.signs 32 0x32a552a4a274a253a47254b1a2b142b021b0b4905290a4b842a792b6a2b39083b26350b1b26121b0b4903210a4b8b06284b1b2615261b490216061b380b384938193b08390836083ba538091914086b963b9a3b852b6a1b561b598b365b391b3ba53b031)) = box27702_2_gram45_run0 := by decide +kernel

private def box27702_2_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram45_run0.bind (run row27702Orientation.signs 18 0x32a552a4a274a253a47254b1a2b142b021b0b4905290a4b842a792b6a2b39083b26350b1))).map Grid.toRows)
private def box27702_2_gram45_run32 : Option (Grid 12) := box27702_2_gram45_run32Rows.map Grid.ofRows
private theorem box27702_2_gram45_run32_eq : (box27702_2_gram45_run0.bind (run row27702Orientation.signs 18 0x32a552a4a274a253a47254b1a2b142b021b0b4905290a4b842a792b6a2b39083b26350b1)) = box27702_2_gram45_run32 := by decide +kernel

private theorem box27702_2_gram45_run : box27702_2_gram44_left.bind (run row27702Orientation.signs 50 0x32a552a4a274a253a47254b1a2b142b021b0b4905290a4b842a792b6a2b39083b26350b1b26121b0b4903210a4b8b06284b1b2615261b490216061b380b384938193b08390836083ba538091914086b963b9a3b852b6a1b561b598b365b391b3ba53b031) = box27702_2_gram45_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0x32a552a4a274a253a47254b1a2b142b021b0b4905290a4b842a792b6a2b39083b26350b1b26121b0b4903210a4b8b06284b1b2615261b490216061b380b384938193b08390836083ba538091914086b963b9a3b852b6a1b561b598b365b391b3ba53b031 box27702_2_gram45_run0_eq (box27702_2_gram45_run32_eq)

def box27702_2_gram45 : Tree 12 := .close 50 0x32a552a4a274a253a47254b1a2b142b021b0b4905290a4b842a792b6a2b39083b26350b1b26121b0b4903210a4b8b06284b1b2615261b490216061b380b384938193b08390836083ba538091914086b963b9a3b852b6a1b561b598b365b391b3ba53b031
private theorem box27702_2_gram45_checked : box27702_2_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram45_run (by decide +kernel)

private def box27702_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram44_right.bind (run row27702Orientation.signs 13 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b1b031))).map Grid.toRows)
private def box27702_2_gram46_run0 : Option (Grid 12) := box27702_2_gram46_run0Rows.map Grid.ofRows
private theorem box27702_2_gram46_run0_eq : (box27702_2_gram44_right.bind (run row27702Orientation.signs 13 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b1b031)) = box27702_2_gram46_run0 := by decide +kernel

private theorem box27702_2_gram46_run : box27702_2_gram44_right.bind (run row27702Orientation.signs 13 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b1b031) = box27702_2_gram46_run0 :=
  box27702_2_gram46_run0_eq

def box27702_2_gram46 : Tree 12 := .close 13 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b1b031
private theorem box27702_2_gram46_checked : box27702_2_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram46_run (by decide +kernel)

def box27702_2_gram44 : Tree 12 := .split 3 0x534154b143b1 3 11 (-113409288803905) box27702_2_gram45 box27702_2_gram46
private theorem box27702_2_gram44_checked : box27702_2_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram44_run box27702_2_gram44_left_eq box27702_2_gram44_right_eq box27702_2_gram45_checked box27702_2_gram46_checked

def box27702_2_gram42 : Tree 12 := .split 8 0x61b3549063b9a3b898b3ba5350b1b031 1 11 (71566052402882) box27702_2_gram43 box27702_2_gram44
private theorem box27702_2_gram42_checked : box27702_2_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram42_run box27702_2_gram42_left_eq box27702_2_gram42_right_eq box27702_2_gram43_checked box27702_2_gram44_checked

private def box27702_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram41_right.bind (run row27702Orientation.signs 32 0xa274a4b3a472ba32a2b142b1ba81b261ba21b32121303210a3b8a1b5ba326132a2b1b261326121303210a1b5ba85613285b13261213032108163216361323261321061b3856321b063b961b565b353b143b1b031))).map Grid.toRows)
private def box27702_2_gram47_run0 : Option (Grid 12) := box27702_2_gram47_run0Rows.map Grid.ofRows
private theorem box27702_2_gram47_run0_eq : (box27702_2_gram41_right.bind (run row27702Orientation.signs 32 0xa274a4b3a472ba32a2b142b1ba81b261ba21b32121303210a3b8a1b5ba326132a2b1b261326121303210a1b5ba85613285b13261213032108163216361323261321061b3856321b063b961b565b353b143b1b031)) = box27702_2_gram47_run0 := by decide +kernel

private def box27702_2_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram47_run0.bind (run row27702Orientation.signs 10 0xa274a4b3a472ba32a2b142b1ba81b261ba21b321))).map Grid.toRows)
private def box27702_2_gram47_run32 : Option (Grid 12) := box27702_2_gram47_run32Rows.map Grid.ofRows
private theorem box27702_2_gram47_run32_eq : (box27702_2_gram47_run0.bind (run row27702Orientation.signs 10 0xa274a4b3a472ba32a2b142b1ba81b261ba21b321)) = box27702_2_gram47_run32 := by decide +kernel

private theorem box27702_2_gram47_run : box27702_2_gram41_right.bind (run row27702Orientation.signs 42 0xa274a4b3a472ba32a2b142b1ba81b261ba21b32121303210a3b8a1b5ba326132a2b1b261326121303210a1b5ba85613285b13261213032108163216361323261321061b3856321b063b961b565b353b143b1b031) = box27702_2_gram47_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xa274a4b3a472ba32a2b142b1ba81b261ba21b32121303210a3b8a1b5ba326132a2b1b261326121303210a1b5ba85613285b13261213032108163216361323261321061b3856321b063b961b565b353b143b1b031 box27702_2_gram47_run0_eq (box27702_2_gram47_run32_eq)

def box27702_2_gram47 : Tree 12 := .close 42 0xa274a4b3a472ba32a2b142b1ba81b261ba21b32121303210a3b8a1b5ba326132a2b1b261326121303210a1b5ba85613285b13261213032108163216361323261321061b3856321b063b961b565b353b143b1b031
private theorem box27702_2_gram47_checked : box27702_2_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram47_run (by decide +kernel)

def box27702_2_gram41 : Tree 12 := .split 0 0x0 3 11 (-103244077464415) box27702_2_gram42 box27702_2_gram47
private theorem box27702_2_gram41_checked : box27702_2_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram41_run box27702_2_gram41_left_eq box27702_2_gram41_right_eq box27702_2_gram42_checked box27702_2_gram47_checked

private def box27702_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_2_gram48_run0 : Option (Grid 12) := box27702_2_gram48_run0Rows.map Grid.ofRows
private theorem box27702_2_gram48_run0_eq : (box27702_2_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_2_gram48_run0 := by decide +kernel

private theorem box27702_2_gram48_run : box27702_2_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_2_gram48_run0 :=
  box27702_2_gram48_run0_eq

private def box27702_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram48_run0 0 0 3 11 (-103244077464415) false).map Grid.toRows)
private def box27702_2_gram48_left : Option (Grid 12) := box27702_2_gram48_leftRows.map Grid.ofRows
private theorem box27702_2_gram48_left_eq : splitChild? row27702Orientation.signs box27702_2_gram48_run0 0 0 3 11 (-103244077464415) false = box27702_2_gram48_left := by decide +kernel

private def box27702_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram48_run0 0 0 3 11 (-103244077464415) true).map Grid.toRows)
private def box27702_2_gram48_right : Option (Grid 12) := box27702_2_gram48_rightRows.map Grid.ofRows
private theorem box27702_2_gram48_right_eq : splitChild? row27702Orientation.signs box27702_2_gram48_run0 0 0 3 11 (-103244077464415) true = box27702_2_gram48_right := by decide +kernel

private def box27702_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram48_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b8a1b598b3ba53))).map Grid.toRows)
private def box27702_2_gram49_run0 : Option (Grid 12) := box27702_2_gram49_run0Rows.map Grid.ofRows
private theorem box27702_2_gram49_run0_eq : (box27702_2_gram48_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b8a1b598b3ba53)) = box27702_2_gram49_run0 := by decide +kernel

private theorem box27702_2_gram49_run : box27702_2_gram48_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b8a1b598b3ba53) = box27702_2_gram49_run0 :=
  box27702_2_gram49_run0_eq

private def box27702_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram49_run0 0 0 1 11 (93891061394481) false).map Grid.toRows)
private def box27702_2_gram49_left : Option (Grid 12) := box27702_2_gram49_leftRows.map Grid.ofRows
private theorem box27702_2_gram49_left_eq : splitChild? row27702Orientation.signs box27702_2_gram49_run0 0 0 1 11 (93891061394481) false = box27702_2_gram49_left := by decide +kernel

private def box27702_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram49_run0 0 0 1 11 (93891061394481) true).map Grid.toRows)
private def box27702_2_gram49_right : Option (Grid 12) := box27702_2_gram49_rightRows.map Grid.ofRows
private theorem box27702_2_gram49_right_eq : splitChild? row27702Orientation.signs box27702_2_gram49_run0 0 0 1 11 (93891061394481) true = box27702_2_gram49_right := by decide +kernel

private def box27702_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram49_left.bind (run row27702Orientation.signs 5 0x534152b054b143b1b031))).map Grid.toRows)
private def box27702_2_gram50_run0 : Option (Grid 12) := box27702_2_gram50_run0Rows.map Grid.ofRows
private theorem box27702_2_gram50_run0_eq : (box27702_2_gram49_left.bind (run row27702Orientation.signs 5 0x534152b054b143b1b031)) = box27702_2_gram50_run0 := by decide +kernel

private theorem box27702_2_gram50_run : box27702_2_gram49_left.bind (run row27702Orientation.signs 5 0x534152b054b143b1b031) = box27702_2_gram50_run0 :=
  box27702_2_gram50_run0_eq

private def box27702_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram50_run0 0 0 3 11 (-113409288803905) false).map Grid.toRows)
private def box27702_2_gram50_left : Option (Grid 12) := box27702_2_gram50_leftRows.map Grid.ofRows
private theorem box27702_2_gram50_left_eq : splitChild? row27702Orientation.signs box27702_2_gram50_run0 0 0 3 11 (-113409288803905) false = box27702_2_gram50_left := by decide +kernel

private def box27702_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram50_run0 0 0 3 11 (-113409288803905) true).map Grid.toRows)
private def box27702_2_gram50_right : Option (Grid 12) := box27702_2_gram50_rightRows.map Grid.ofRows
private theorem box27702_2_gram50_right_eq : splitChild? row27702Orientation.signs box27702_2_gram50_run0 0 0 3 11 (-113409288803905) true = box27702_2_gram50_right := by decide +kernel

private def box27702_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram50_left.bind (run row27702Orientation.signs 23 0xa274a472a2b142b0213032b9a4b842a792b6a4b3a2b38493b263ba53325063b9a3b852b698b365b3ba5350b1b031))).map Grid.toRows)
private def box27702_2_gram51_run0 : Option (Grid 12) := box27702_2_gram51_run0Rows.map Grid.ofRows
private theorem box27702_2_gram51_run0_eq : (box27702_2_gram50_left.bind (run row27702Orientation.signs 23 0xa274a472a2b142b0213032b9a4b842a792b6a4b3a2b38493b263ba53325063b9a3b852b698b365b3ba5350b1b031)) = box27702_2_gram51_run0 := by decide +kernel

private theorem box27702_2_gram51_run : box27702_2_gram50_left.bind (run row27702Orientation.signs 23 0xa274a472a2b142b0213032b9a4b842a792b6a4b3a2b38493b263ba53325063b9a3b852b698b365b3ba5350b1b031) = box27702_2_gram51_run0 :=
  box27702_2_gram51_run0_eq

def box27702_2_gram51 : Tree 12 := .close 23 0xa274a472a2b142b0213032b9a4b842a792b6a4b3a2b38493b263ba53325063b9a3b852b698b365b3ba5350b1b031
private theorem box27702_2_gram51_checked : box27702_2_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram51_run (by decide +kernel)

private def box27702_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram50_right.bind (run row27702Orientation.signs 21 0xb42042a7a2b12190a4b892b6b263b2612160618461b3849390836083809186b963b998b364b391b3ba53))).map Grid.toRows)
private def box27702_2_gram52_run0 : Option (Grid 12) := box27702_2_gram52_run0Rows.map Grid.ofRows
private theorem box27702_2_gram52_run0_eq : (box27702_2_gram50_right.bind (run row27702Orientation.signs 21 0xb42042a7a2b12190a4b892b6b263b2612160618461b3849390836083809186b963b998b364b391b3ba53)) = box27702_2_gram52_run0 := by decide +kernel

private theorem box27702_2_gram52_run : box27702_2_gram50_right.bind (run row27702Orientation.signs 21 0xb42042a7a2b12190a4b892b6b263b2612160618461b3849390836083809186b963b998b364b391b3ba53) = box27702_2_gram52_run0 :=
  box27702_2_gram52_run0_eq

def box27702_2_gram52 : Tree 12 := .close 21 0xb42042a7a2b12190a4b892b6b263b2612160618461b3849390836083809186b963b998b364b391b3ba53
private theorem box27702_2_gram52_checked : box27702_2_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram52_run (by decide +kernel)

def box27702_2_gram50 : Tree 12 := .split 5 0x534152b054b143b1b031 3 11 (-113409288803905) box27702_2_gram51 box27702_2_gram52
private theorem box27702_2_gram50_checked : box27702_2_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram50_run box27702_2_gram50_left_eq box27702_2_gram50_right_eq box27702_2_gram51_checked box27702_2_gram52_checked

private def box27702_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram49_right.bind (run row27702Orientation.signs 14 0x908380b4b4909083608380b4534152b0849354b143b150b1b041b031))).map Grid.toRows)
private def box27702_2_gram53_run0 : Option (Grid 12) := box27702_2_gram53_run0Rows.map Grid.ofRows
private theorem box27702_2_gram53_run0_eq : (box27702_2_gram49_right.bind (run row27702Orientation.signs 14 0x908380b4b4909083608380b4534152b0849354b143b150b1b041b031)) = box27702_2_gram53_run0 := by decide +kernel

private theorem box27702_2_gram53_run : box27702_2_gram49_right.bind (run row27702Orientation.signs 14 0x908380b4b4909083608380b4534152b0849354b143b150b1b041b031) = box27702_2_gram53_run0 :=
  box27702_2_gram53_run0_eq

private def box27702_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram53_run0 0 0 3 11 (-113409288803905) false).map Grid.toRows)
private def box27702_2_gram53_left : Option (Grid 12) := box27702_2_gram53_leftRows.map Grid.ofRows
private theorem box27702_2_gram53_left_eq : splitChild? row27702Orientation.signs box27702_2_gram53_run0 0 0 3 11 (-113409288803905) false = box27702_2_gram53_left := by decide +kernel

private def box27702_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram53_run0 0 0 3 11 (-113409288803905) true).map Grid.toRows)
private def box27702_2_gram53_right : Option (Grid 12) := box27702_2_gram53_rightRows.map Grid.ofRows
private theorem box27702_2_gram53_right_eq : splitChild? row27702Orientation.signs box27702_2_gram53_run0 0 0 3 11 (-113409288803905) true = box27702_2_gram53_right := by decide +kernel

private def box27702_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram53_left.bind (run row27702Orientation.signs 3 0xb06360b2b031))).map Grid.toRows)
private def box27702_2_gram54_run0 : Option (Grid 12) := box27702_2_gram54_run0Rows.map Grid.ofRows
private theorem box27702_2_gram54_run0_eq : (box27702_2_gram53_left.bind (run row27702Orientation.signs 3 0xb06360b2b031)) = box27702_2_gram54_run0 := by decide +kernel

private theorem box27702_2_gram54_run : box27702_2_gram53_left.bind (run row27702Orientation.signs 3 0xb06360b2b031) = box27702_2_gram54_run0 :=
  box27702_2_gram54_run0_eq

def box27702_2_gram54 : Tree 12 := .close 3 0xb06360b2b031
private theorem box27702_2_gram54_checked : box27702_2_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram53_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram54_run (by decide +kernel)

private def box27702_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram53_right.bind (run row27702Orientation.signs 32 0xa274a253a472a2b142b032b0b4905290219032b9a4b842a792b652b665b384939083b263a2b1b2612190216063b9a4b8618498b386b364b391b361b380b36083ba5395b0b4909140))).map Grid.toRows)
private def box27702_2_gram55_run0 : Option (Grid 12) := box27702_2_gram55_run0Rows.map Grid.ofRows
private theorem box27702_2_gram55_run0_eq : (box27702_2_gram53_right.bind (run row27702Orientation.signs 32 0xa274a253a472a2b142b032b0b4905290219032b9a4b842a792b652b665b384939083b263a2b1b2612190216063b9a4b8618498b386b364b391b361b380b36083ba5395b0b4909140)) = box27702_2_gram55_run0 := by decide +kernel

private def box27702_2_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram55_run0.bind (run row27702Orientation.signs 4 0xa274a253a472a2b1))).map Grid.toRows)
private def box27702_2_gram55_run32 : Option (Grid 12) := box27702_2_gram55_run32Rows.map Grid.ofRows
private theorem box27702_2_gram55_run32_eq : (box27702_2_gram55_run0.bind (run row27702Orientation.signs 4 0xa274a253a472a2b1)) = box27702_2_gram55_run32 := by decide +kernel

private theorem box27702_2_gram55_run : box27702_2_gram53_right.bind (run row27702Orientation.signs 36 0xa274a253a472a2b142b032b0b4905290219032b9a4b842a792b652b665b384939083b263a2b1b2612190216063b9a4b8618498b386b364b391b361b380b36083ba5395b0b4909140) = box27702_2_gram55_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0xa274a253a472a2b142b032b0b4905290219032b9a4b842a792b652b665b384939083b263a2b1b2612190216063b9a4b8618498b386b364b391b361b380b36083ba5395b0b4909140 box27702_2_gram55_run0_eq (box27702_2_gram55_run32_eq)

def box27702_2_gram55 : Tree 12 := .close 36 0xa274a253a472a2b142b032b0b4905290219032b9a4b842a792b652b665b384939083b263a2b1b2612190216063b9a4b8618498b386b364b391b361b380b36083ba5395b0b4909140
private theorem box27702_2_gram55_checked : box27702_2_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram55_run (by decide +kernel)

def box27702_2_gram53 : Tree 12 := .split 14 0x908380b4b4909083608380b4534152b0849354b143b150b1b041b031 3 11 (-113409288803905) box27702_2_gram54 box27702_2_gram55
private theorem box27702_2_gram53_checked : box27702_2_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram49_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram53_run box27702_2_gram53_left_eq box27702_2_gram53_right_eq box27702_2_gram54_checked box27702_2_gram55_checked

def box27702_2_gram49 : Tree 12 := .split 6 0x86b963b9a3b8a1b598b3ba53 1 11 (93891061394481) box27702_2_gram50 box27702_2_gram53
private theorem box27702_2_gram49_checked : box27702_2_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram49_run box27702_2_gram49_left_eq box27702_2_gram49_right_eq box27702_2_gram50_checked box27702_2_gram53_checked

private def box27702_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram48_right.bind (run row27702Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27702_2_gram56_run0 : Option (Grid 12) := box27702_2_gram56_run0Rows.map Grid.ofRows
private theorem box27702_2_gram56_run0_eq : (box27702_2_gram48_right.bind (run row27702Orientation.signs 2 0x63b998b3)) = box27702_2_gram56_run0 := by decide +kernel

private theorem box27702_2_gram56_run : box27702_2_gram48_right.bind (run row27702Orientation.signs 2 0x63b998b3) = box27702_2_gram56_run0 :=
  box27702_2_gram56_run0_eq

private def box27702_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram56_run0 0 0 1 11 (93891061394481) false).map Grid.toRows)
private def box27702_2_gram56_left : Option (Grid 12) := box27702_2_gram56_leftRows.map Grid.ofRows
private theorem box27702_2_gram56_left_eq : splitChild? row27702Orientation.signs box27702_2_gram56_run0 0 0 1 11 (93891061394481) false = box27702_2_gram56_left := by decide +kernel

private def box27702_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram56_run0 0 0 1 11 (93891061394481) true).map Grid.toRows)
private def box27702_2_gram56_right : Option (Grid 12) := box27702_2_gram56_rightRows.map Grid.ofRows
private theorem box27702_2_gram56_right_eq : splitChild? row27702Orientation.signs box27702_2_gram56_run0 0 0 1 11 (93891061394481) true = box27702_2_gram56_right := by decide +kernel

private def box27702_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram56_left.bind (run row27702Orientation.signs 32 0xb26332612130321061323261213032106132326121b03210a1b5ba85b263613285b1326121b03210b263816321b0321061b38563b263b26121b08230a6b561b565b353b180b1b031))).map Grid.toRows)
private def box27702_2_gram57_run0 : Option (Grid 12) := box27702_2_gram57_run0Rows.map Grid.ofRows
private theorem box27702_2_gram57_run0_eq : (box27702_2_gram56_left.bind (run row27702Orientation.signs 32 0xb26332612130321061323261213032106132326121b03210a1b5ba85b263613285b1326121b03210b263816321b0321061b38563b263b26121b08230a6b561b565b353b180b1b031)) = box27702_2_gram57_run0 := by decide +kernel

private def box27702_2_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram57_run0.bind (run row27702Orientation.signs 4 0xb263326121303210))).map Grid.toRows)
private def box27702_2_gram57_run32 : Option (Grid 12) := box27702_2_gram57_run32Rows.map Grid.ofRows
private theorem box27702_2_gram57_run32_eq : (box27702_2_gram57_run0.bind (run row27702Orientation.signs 4 0xb263326121303210)) = box27702_2_gram57_run32 := by decide +kernel

private theorem box27702_2_gram57_run : box27702_2_gram56_left.bind (run row27702Orientation.signs 36 0xb26332612130321061323261213032106132326121b03210a1b5ba85b263613285b1326121b03210b263816321b0321061b38563b263b26121b08230a6b561b565b353b180b1b031) = box27702_2_gram57_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0xb26332612130321061323261213032106132326121b03210a1b5ba85b263613285b1326121b03210b263816321b0321061b38563b263b26121b08230a6b561b565b353b180b1b031 box27702_2_gram57_run0_eq (box27702_2_gram57_run32_eq)

private def box27702_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram57_run32 0 0 3 11 (-93078866124925) false).map Grid.toRows)
private def box27702_2_gram57_left : Option (Grid 12) := box27702_2_gram57_leftRows.map Grid.ofRows
private theorem box27702_2_gram57_left_eq : splitChild? row27702Orientation.signs box27702_2_gram57_run32 0 0 3 11 (-93078866124925) false = box27702_2_gram57_left := by decide +kernel

private def box27702_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram57_run32 0 0 3 11 (-93078866124925) true).map Grid.toRows)
private def box27702_2_gram57_right : Option (Grid 12) := box27702_2_gram57_rightRows.map Grid.ofRows
private theorem box27702_2_gram57_right_eq : splitChild? row27702Orientation.signs box27702_2_gram57_run32 0 0 3 11 (-93078866124925) true = box27702_2_gram57_right := by decide +kernel

private def box27702_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram57_left.bind (run row27702Orientation.signs 22 0xb42042a7a4b3ba53a47242b1a2818261ba2121b086b9a3b8a1b598b381b3b263ba5353b143b1a2b182b1b031))).map Grid.toRows)
private def box27702_2_gram58_run0 : Option (Grid 12) := box27702_2_gram58_run0Rows.map Grid.ofRows
private theorem box27702_2_gram58_run0_eq : (box27702_2_gram57_left.bind (run row27702Orientation.signs 22 0xb42042a7a4b3ba53a47242b1a2818261ba2121b086b9a3b8a1b598b381b3b263ba5353b143b1a2b182b1b031)) = box27702_2_gram58_run0 := by decide +kernel

private theorem box27702_2_gram58_run : box27702_2_gram57_left.bind (run row27702Orientation.signs 22 0xb42042a7a4b3ba53a47242b1a2818261ba2121b086b9a3b8a1b598b381b3b263ba5353b143b1a2b182b1b031) = box27702_2_gram58_run0 :=
  box27702_2_gram58_run0_eq

def box27702_2_gram58 : Tree 12 := .close 22 0xb42042a7a4b3ba53a47242b1a2818261ba2121b086b9a3b8a1b598b381b3b263ba5353b143b1a2b182b1b031
private theorem box27702_2_gram58_checked : box27702_2_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram58_run (by decide +kernel)

private def box27702_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram57_right.bind (run row27702Orientation.signs 27 0xa653a362a632a681a281826132612130321086b963b9a3b8a1b5ba8598b386b385b365b381b361b3ba32613253b1a2b132b121303210))).map Grid.toRows)
private def box27702_2_gram59_run0 : Option (Grid 12) := box27702_2_gram59_run0Rows.map Grid.ofRows
private theorem box27702_2_gram59_run0_eq : (box27702_2_gram57_right.bind (run row27702Orientation.signs 27 0xa653a362a632a681a281826132612130321086b963b9a3b8a1b5ba8598b386b385b365b381b361b3ba32613253b1a2b132b121303210)) = box27702_2_gram59_run0 := by decide +kernel

private theorem box27702_2_gram59_run : box27702_2_gram57_right.bind (run row27702Orientation.signs 27 0xa653a362a632a681a281826132612130321086b963b9a3b8a1b5ba8598b386b385b365b381b361b3ba32613253b1a2b132b121303210) = box27702_2_gram59_run0 :=
  box27702_2_gram59_run0_eq

def box27702_2_gram59 : Tree 12 := .close 27 0xa653a362a632a681a281826132612130321086b963b9a3b8a1b5ba8598b386b385b365b381b361b3ba32613253b1a2b132b121303210
private theorem box27702_2_gram59_checked : box27702_2_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram57_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram59_run (by decide +kernel)

def box27702_2_gram57 : Tree 12 := .split 36 0xb26332612130321061323261213032106132326121b03210a1b5ba85b263613285b1326121b03210b263816321b0321061b38563b263b26121b08230a6b561b565b353b180b1b031 3 11 (-93078866124925) box27702_2_gram58 box27702_2_gram59
private theorem box27702_2_gram57_checked : box27702_2_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram56_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram57_run box27702_2_gram57_left_eq box27702_2_gram57_right_eq box27702_2_gram58_checked box27702_2_gram59_checked

private def box27702_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram56_right.bind (run row27702Orientation.signs 9 0x5341a3b8a1b5849384b154b143b1ba81b041))).map Grid.toRows)
private def box27702_2_gram60_run0 : Option (Grid 12) := box27702_2_gram60_run0Rows.map Grid.ofRows
private theorem box27702_2_gram60_run0_eq : (box27702_2_gram56_right.bind (run row27702Orientation.signs 9 0x5341a3b8a1b5849384b154b143b1ba81b041)) = box27702_2_gram60_run0 := by decide +kernel

private theorem box27702_2_gram60_run : box27702_2_gram56_right.bind (run row27702Orientation.signs 9 0x5341a3b8a1b5849384b154b143b1ba81b041) = box27702_2_gram60_run0 :=
  box27702_2_gram60_run0_eq

private def box27702_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram60_run0 0 0 3 11 (-93078866124925) false).map Grid.toRows)
private def box27702_2_gram60_left : Option (Grid 12) := box27702_2_gram60_leftRows.map Grid.ofRows
private theorem box27702_2_gram60_left_eq : splitChild? row27702Orientation.signs box27702_2_gram60_run0 0 0 3 11 (-93078866124925) false = box27702_2_gram60_left := by decide +kernel

private def box27702_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram60_run0 0 0 3 11 (-93078866124925) true).map Grid.toRows)
private def box27702_2_gram60_right : Option (Grid 12) := box27702_2_gram60_rightRows.map Grid.ofRows
private theorem box27702_2_gram60_right_eq : splitChild? row27702Orientation.signs box27702_2_gram60_run0 0 0 3 11 (-93078866124925) true = box27702_2_gram60_right := by decide +kernel

private def box27702_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram60_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b121903210a4b892b6ba8590838563b263b261b49021609140618486b365b361b380b38493908360538091403163b998b365b364b391b343b150b1b031))).map Grid.toRows)
private def box27702_2_gram61_run0 : Option (Grid 12) := box27702_2_gram61_run0Rows.map Grid.ofRows
private theorem box27702_2_gram61_run0_eq : (box27702_2_gram60_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b121903210a4b892b6ba8590838563b263b261b49021609140618486b365b361b380b38493908360538091403163b998b365b364b391b343b150b1b031)) = box27702_2_gram61_run0 := by decide +kernel

private def box27702_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram61_run0.bind (run row27702Orientation.signs 2 0xb42042a7))).map Grid.toRows)
private def box27702_2_gram61_run32 : Option (Grid 12) := box27702_2_gram61_run32Rows.map Grid.ofRows
private theorem box27702_2_gram61_run32_eq : (box27702_2_gram61_run0.bind (run row27702Orientation.signs 2 0xb42042a7)) = box27702_2_gram61_run32 := by decide +kernel

private theorem box27702_2_gram61_run : box27702_2_gram60_left.bind (run row27702Orientation.signs 34 0xb42042a7b263a2b121903210a4b892b6ba8590838563b263b261b49021609140618486b365b361b380b38493908360538091403163b998b365b364b391b343b150b1b031) = box27702_2_gram61_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb42042a7b263a2b121903210a4b892b6ba8590838563b263b261b49021609140618486b365b361b380b38493908360538091403163b998b365b364b391b343b150b1b031 box27702_2_gram61_run0_eq (box27702_2_gram61_run32_eq)

def box27702_2_gram61 : Tree 12 := .close 34 0xb42042a7b263a2b121903210a4b892b6ba8590838563b263b261b49021609140618486b365b361b380b38493908360538091403163b998b365b364b391b343b150b1b031
private theorem box27702_2_gram61_checked : box27702_2_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram61_run (by decide +kernel)

private def box27702_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram60_right.bind (run row27702Orientation.signs 24 0xa274a472a2b1a48121b0b240a4b842a78493a2b1ba81b26142b021b0a4b861b598b365b381b361b3b263ba5353b1b031))).map Grid.toRows)
private def box27702_2_gram62_run0 : Option (Grid 12) := box27702_2_gram62_run0Rows.map Grid.ofRows
private theorem box27702_2_gram62_run0_eq : (box27702_2_gram60_right.bind (run row27702Orientation.signs 24 0xa274a472a2b1a48121b0b240a4b842a78493a2b1ba81b26142b021b0a4b861b598b365b381b361b3b263ba5353b1b031)) = box27702_2_gram62_run0 := by decide +kernel

private theorem box27702_2_gram62_run : box27702_2_gram60_right.bind (run row27702Orientation.signs 24 0xa274a472a2b1a48121b0b240a4b842a78493a2b1ba81b26142b021b0a4b861b598b365b381b361b3b263ba5353b1b031) = box27702_2_gram62_run0 :=
  box27702_2_gram62_run0_eq

def box27702_2_gram62 : Tree 12 := .close 24 0xa274a472a2b1a48121b0b240a4b842a78493a2b1ba81b26142b021b0a4b861b598b365b381b361b3b263ba5353b1b031
private theorem box27702_2_gram62_checked : box27702_2_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram62_run (by decide +kernel)

def box27702_2_gram60 : Tree 12 := .split 9 0x5341a3b8a1b5849384b154b143b1ba81b041 3 11 (-93078866124925) box27702_2_gram61 box27702_2_gram62
private theorem box27702_2_gram60_checked : box27702_2_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram60_run box27702_2_gram60_left_eq box27702_2_gram60_right_eq box27702_2_gram61_checked box27702_2_gram62_checked

def box27702_2_gram56 : Tree 12 := .split 2 0x63b998b3 1 11 (93891061394481) box27702_2_gram57 box27702_2_gram60
private theorem box27702_2_gram56_checked : box27702_2_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram56_run box27702_2_gram56_left_eq box27702_2_gram56_right_eq box27702_2_gram57_checked box27702_2_gram60_checked

def box27702_2_gram48 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-103244077464415) box27702_2_gram49 box27702_2_gram56
private theorem box27702_2_gram48_checked : box27702_2_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram48_run box27702_2_gram48_left_eq box27702_2_gram48_right_eq box27702_2_gram49_checked box27702_2_gram56_checked

def box27702_2_gram40 : Tree 12 := .split 2 0xa3b8ba53 1 11 (82728556898682) box27702_2_gram41 box27702_2_gram48
private theorem box27702_2_gram40_checked : box27702_2_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram40_run box27702_2_gram40_left_eq box27702_2_gram40_right_eq box27702_2_gram41_checked box27702_2_gram48_checked

private def box27702_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram39_right.bind (run row27702Orientation.signs 6 0x63b9b38686b963b9b38698b3))).map Grid.toRows)
private def box27702_2_gram63_run0 : Option (Grid 12) := box27702_2_gram63_run0Rows.map Grid.ofRows
private theorem box27702_2_gram63_run0_eq : (box27702_2_gram39_right.bind (run row27702Orientation.signs 6 0x63b9b38686b963b9b38698b3)) = box27702_2_gram63_run0 := by decide +kernel

private theorem box27702_2_gram63_run : box27702_2_gram39_right.bind (run row27702Orientation.signs 6 0x63b9b38686b963b9b38698b3) = box27702_2_gram63_run0 :=
  box27702_2_gram63_run0_eq

private def box27702_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram63_run0 0 0 1 11 (82728556898682) false).map Grid.toRows)
private def box27702_2_gram63_left : Option (Grid 12) := box27702_2_gram63_leftRows.map Grid.ofRows
private theorem box27702_2_gram63_left_eq : splitChild? row27702Orientation.signs box27702_2_gram63_run0 0 0 1 11 (82728556898682) false = box27702_2_gram63_left := by decide +kernel

private def box27702_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram63_run0 0 0 1 11 (82728556898682) true).map Grid.toRows)
private def box27702_2_gram63_right : Option (Grid 12) := box27702_2_gram63_rightRows.map Grid.ofRows
private theorem box27702_2_gram63_right_eq : splitChild? row27702Orientation.signs box27702_2_gram63_run0 0 0 1 11 (82728556898682) true = box27702_2_gram63_right := by decide +kernel

private def box27702_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram63_left.bind (run row27702Orientation.signs 14 0xb1626132b2312130321032b6b2632130321061b832b621b0b210b031))).map Grid.toRows)
private def box27702_2_gram64_run0 : Option (Grid 12) := box27702_2_gram64_run0Rows.map Grid.ofRows
private theorem box27702_2_gram64_run0_eq : (box27702_2_gram63_left.bind (run row27702Orientation.signs 14 0xb1626132b2312130321032b6b2632130321061b832b621b0b210b031)) = box27702_2_gram64_run0 := by decide +kernel

private theorem box27702_2_gram64_run : box27702_2_gram63_left.bind (run row27702Orientation.signs 14 0xb1626132b2312130321032b6b2632130321061b832b621b0b210b031) = box27702_2_gram64_run0 :=
  box27702_2_gram64_run0_eq

def box27702_2_gram64 : Tree 12 := .close 14 0xb1626132b2312130321032b6b2632130321061b832b621b0b210b031
private theorem box27702_2_gram64_checked : box27702_2_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram64_run (by decide +kernel)

private def box27702_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram63_right.bind (run row27702Orientation.signs 13 0x3210526121b0b263321021b0b03161b8a1b561b565b3ba81b041))).map Grid.toRows)
private def box27702_2_gram65_run0 : Option (Grid 12) := box27702_2_gram65_run0Rows.map Grid.ofRows
private theorem box27702_2_gram65_run0_eq : (box27702_2_gram63_right.bind (run row27702Orientation.signs 13 0x3210526121b0b263321021b0b03161b8a1b561b565b3ba81b041)) = box27702_2_gram65_run0 := by decide +kernel

private theorem box27702_2_gram65_run : box27702_2_gram63_right.bind (run row27702Orientation.signs 13 0x3210526121b0b263321021b0b03161b8a1b561b565b3ba81b041) = box27702_2_gram65_run0 :=
  box27702_2_gram65_run0_eq

private def box27702_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram65_run0 0 0 3 11 (-64014320721299) false).map Grid.toRows)
private def box27702_2_gram65_left : Option (Grid 12) := box27702_2_gram65_leftRows.map Grid.ofRows
private theorem box27702_2_gram65_left_eq : splitChild? row27702Orientation.signs box27702_2_gram65_run0 0 0 3 11 (-64014320721299) false = box27702_2_gram65_left := by decide +kernel

private def box27702_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram65_run0 0 0 3 11 (-64014320721299) true).map Grid.toRows)
private def box27702_2_gram65_right : Option (Grid 12) := box27702_2_gram65_rightRows.map Grid.ofRows
private theorem box27702_2_gram65_right_eq : splitChild? row27702Orientation.signs box27702_2_gram65_run0 0 0 3 11 (-64014320721299) true = box27702_2_gram65_right := by decide +kernel

private def box27702_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram65_left.bind (run row27702Orientation.signs 32 0xa274a472a2818261a490a94021303210a9b842a7a1b5ba85856381639053a082a472a0726132803242b1a281536182613261ba2150212130321042a765b3b263526381636132a2b1ba815361326121303210b263816321636132326121b0321086b365b361b3b26321b063b982b698b380b3b26353b150b1b031))).map Grid.toRows)
private def box27702_2_gram66_run0 : Option (Grid 12) := box27702_2_gram66_run0Rows.map Grid.ofRows
private theorem box27702_2_gram66_run0_eq : (box27702_2_gram65_left.bind (run row27702Orientation.signs 32 0xa274a472a2818261a490a94021303210a9b842a7a1b5ba85856381639053a082a472a0726132803242b1a281536182613261ba2150212130321042a765b3b263526381636132a2b1ba815361326121303210b263816321636132326121b0321086b365b361b3b26321b063b982b698b380b3b26353b150b1b031)) = box27702_2_gram66_run0 := by decide +kernel

private def box27702_2_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram66_run0.bind (run row27702Orientation.signs 29 0xa274a472a2818261a490a94021303210a9b842a7a1b5ba85856381639053a082a472a0726132803242b1a281536182613261ba21502121303210))).map Grid.toRows)
private def box27702_2_gram66_run32 : Option (Grid 12) := box27702_2_gram66_run32Rows.map Grid.ofRows
private theorem box27702_2_gram66_run32_eq : (box27702_2_gram66_run0.bind (run row27702Orientation.signs 29 0xa274a472a2818261a490a94021303210a9b842a7a1b5ba85856381639053a082a472a0726132803242b1a281536182613261ba21502121303210)) = box27702_2_gram66_run32 := by decide +kernel

private theorem box27702_2_gram66_run : box27702_2_gram65_left.bind (run row27702Orientation.signs 61 0xa274a472a2818261a490a94021303210a9b842a7a1b5ba85856381639053a082a472a0726132803242b1a281536182613261ba2150212130321042a765b3b263526381636132a2b1ba815361326121303210b263816321636132326121b0321086b365b361b3b26321b063b982b698b380b3b26353b150b1b031) = box27702_2_gram66_run32 :=
  run_from_eq row27702Orientation.signs 32 29 0xa274a472a2818261a490a94021303210a9b842a7a1b5ba85856381639053a082a472a0726132803242b1a281536182613261ba2150212130321042a765b3b263526381636132a2b1ba815361326121303210b263816321636132326121b0321086b365b361b3b26321b063b982b698b380b3b26353b150b1b031 box27702_2_gram66_run0_eq (box27702_2_gram66_run32_eq)

def box27702_2_gram66 : Tree 12 := .close 61 0xa274a472a2818261a490a94021303210a9b842a7a1b5ba85856381639053a082a472a0726132803242b1a281536182613261ba2150212130321042a765b3b263526381636132a2b1ba815361326121303210b263816321636132326121b0321086b365b361b3b26321b063b982b698b380b3b26353b150b1b031
private theorem box27702_2_gram66_checked : box27702_2_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram65_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram66_run (by decide +kernel)

private def box27702_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram65_right.bind (run row27702Orientation.signs 26 0x82a5a29582b39283856352635361826132612130b2105210321086b9a9b863b898b365b382b361b321b3b26353b132b150b1b031))).map Grid.toRows)
private def box27702_2_gram67_run0 : Option (Grid 12) := box27702_2_gram67_run0Rows.map Grid.ofRows
private theorem box27702_2_gram67_run0_eq : (box27702_2_gram65_right.bind (run row27702Orientation.signs 26 0x82a5a29582b39283856352635361826132612130b2105210321086b9a9b863b898b365b382b361b321b3b26353b132b150b1b031)) = box27702_2_gram67_run0 := by decide +kernel

private theorem box27702_2_gram67_run : box27702_2_gram65_right.bind (run row27702Orientation.signs 26 0x82a5a29582b39283856352635361826132612130b2105210321086b9a9b863b898b365b382b361b321b3b26353b132b150b1b031) = box27702_2_gram67_run0 :=
  box27702_2_gram67_run0_eq

def box27702_2_gram67 : Tree 12 := .close 26 0x82a5a29582b39283856352635361826132612130b2105210321086b9a9b863b898b365b382b361b321b3b26353b132b150b1b031
private theorem box27702_2_gram67_checked : box27702_2_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram67_run (by decide +kernel)

def box27702_2_gram65 : Tree 12 := .split 13 0x3210526121b0b263321021b0b03161b8a1b561b565b3ba81b041 3 11 (-64014320721299) box27702_2_gram66 box27702_2_gram67
private theorem box27702_2_gram65_checked : box27702_2_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram65_run box27702_2_gram65_left_eq box27702_2_gram65_right_eq box27702_2_gram66_checked box27702_2_gram67_checked

def box27702_2_gram63 : Tree 12 := .split 6 0x63b9b38686b963b9b38698b3 1 11 (82728556898682) box27702_2_gram64 box27702_2_gram65
private theorem box27702_2_gram63_checked : box27702_2_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram63_run box27702_2_gram63_left_eq box27702_2_gram63_right_eq box27702_2_gram64_checked box27702_2_gram65_checked

def box27702_2_gram39 : Tree 12 := .split 1 0xb041 3 11 (-82913654785435) box27702_2_gram40 box27702_2_gram63
private theorem box27702_2_gram39_checked : box27702_2_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram39_run box27702_2_gram39_left_eq box27702_2_gram39_right_eq box27702_2_gram40_checked box27702_2_gram63_checked

def box27702_2_gram31 : Tree 12 := .split 2 0x43b9b093 1 11 (60403547907083) box27702_2_gram32 box27702_2_gram39
theorem box27702_2_gram31_checked : box27702_2_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram31_run box27702_2_gram31_left_eq box27702_2_gram31_right_eq box27702_2_gram32_checked box27702_2_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

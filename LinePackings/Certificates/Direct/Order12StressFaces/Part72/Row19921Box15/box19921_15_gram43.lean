module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram19_right.bind (run row19921Orientation.signs 6 0xb073a05170b8a1b587b3a5b3))).map Grid.toRows)
private def box19921_15_gram43_run0 : Option (Grid 12) := box19921_15_gram43_run0Rows.map Grid.ofRows
private theorem box19921_15_gram43_run0_eq : (box19921_15_gram19_right.bind (run row19921Orientation.signs 6 0xb073a05170b8a1b587b3a5b3)) = box19921_15_gram43_run0 := by decide +kernel

private theorem box19921_15_gram43_run : box19921_15_gram19_right.bind (run row19921Orientation.signs 6 0xb073a05170b8a1b587b3a5b3) = box19921_15_gram43_run0 :=
  box19921_15_gram43_run0_eq

private def box19921_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram43_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box19921_15_gram43_left : Option (Grid 12) := box19921_15_gram43_leftRows.map Grid.ofRows
private theorem box19921_15_gram43_left_eq : splitChild? row19921Orientation.signs box19921_15_gram43_run0 0 0 1 11 (99318934780389) false = box19921_15_gram43_left := by decide +kernel

private def box19921_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram43_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box19921_15_gram43_right : Option (Grid 12) := box19921_15_gram43_rightRows.map Grid.ofRows
private theorem box19921_15_gram43_right_eq : splitChild? row19921Orientation.signs box19921_15_gram43_run0 0 0 1 11 (99318934780389) true = box19921_15_gram43_right := by decide +kernel

private def box19921_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram43_left.bind (run row19921Orientation.signs 3 0x64b06052b051))).map Grid.toRows)
private def box19921_15_gram44_run0 : Option (Grid 12) := box19921_15_gram44_run0Rows.map Grid.ofRows
private theorem box19921_15_gram44_run0_eq : (box19921_15_gram43_left.bind (run row19921Orientation.signs 3 0x64b06052b051)) = box19921_15_gram44_run0 := by decide +kernel

private theorem box19921_15_gram44_run : box19921_15_gram43_left.bind (run row19921Orientation.signs 3 0x64b06052b051) = box19921_15_gram44_run0 :=
  box19921_15_gram44_run0_eq

private def box19921_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram44_run0 0 0 3 11 (-93976420036605) false).map Grid.toRows)
private def box19921_15_gram44_left : Option (Grid 12) := box19921_15_gram44_leftRows.map Grid.ofRows
private theorem box19921_15_gram44_left_eq : splitChild? row19921Orientation.signs box19921_15_gram44_run0 0 0 3 11 (-93976420036605) false = box19921_15_gram44_left := by decide +kernel

private def box19921_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram44_run0 0 0 3 11 (-93976420036605) true).map Grid.toRows)
private def box19921_15_gram44_right : Option (Grid 12) := box19921_15_gram44_rightRows.map Grid.ofRows
private theorem box19921_15_gram44_right_eq : splitChild? row19921Orientation.signs box19921_15_gram44_run0 0 0 3 11 (-93976420036605) true = box19921_15_gram44_right := by decide +kernel

private def box19921_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram44_left.bind (run row19921Orientation.signs 1 0xb073))).map Grid.toRows)
private def box19921_15_gram45_run0 : Option (Grid 12) := box19921_15_gram45_run0Rows.map Grid.ofRows
private theorem box19921_15_gram45_run0_eq : (box19921_15_gram44_left.bind (run row19921Orientation.signs 1 0xb073)) = box19921_15_gram45_run0 := by decide +kernel

private theorem box19921_15_gram45_run : box19921_15_gram44_left.bind (run row19921Orientation.signs 1 0xb073) = box19921_15_gram45_run0 :=
  box19921_15_gram45_run0_eq

private def box19921_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram45_run0 0 0 1 11 (96648066979359) false).map Grid.toRows)
private def box19921_15_gram45_left : Option (Grid 12) := box19921_15_gram45_leftRows.map Grid.ofRows
private theorem box19921_15_gram45_left_eq : splitChild? row19921Orientation.signs box19921_15_gram45_run0 0 0 1 11 (96648066979359) false = box19921_15_gram45_left := by decide +kernel

private def box19921_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram45_run0 0 0 1 11 (96648066979359) true).map Grid.toRows)
private def box19921_15_gram45_right : Option (Grid 12) := box19921_15_gram45_rightRows.map Grid.ofRows
private theorem box19921_15_gram45_right_eq : splitChild? row19921Orientation.signs box19921_15_gram45_run0 0 0 1 11 (96648066979359) true = box19921_15_gram45_right := by decide +kernel

private def box19921_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram45_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_15_gram46_run0 : Option (Grid 12) := box19921_15_gram46_run0Rows.map Grid.ofRows
private theorem box19921_15_gram46_run0_eq : (box19921_15_gram45_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_15_gram46_run0 := by decide +kernel

private theorem box19921_15_gram46_run : box19921_15_gram45_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_15_gram46_run0 :=
  box19921_15_gram46_run0_eq

def box19921_15_gram46 : Tree 12 := .close 1 0xb031
private theorem box19921_15_gram46_checked : box19921_15_gram46.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram46_run (by decide +kernel)

private def box19921_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram45_right.bind (run row19921Orientation.signs 6 0x60b161a4a1b7a1b5605250b1))).map Grid.toRows)
private def box19921_15_gram47_run0 : Option (Grid 12) := box19921_15_gram47_run0Rows.map Grid.ofRows
private theorem box19921_15_gram47_run0_eq : (box19921_15_gram45_right.bind (run row19921Orientation.signs 6 0x60b161a4a1b7a1b5605250b1)) = box19921_15_gram47_run0 := by decide +kernel

private theorem box19921_15_gram47_run : box19921_15_gram45_right.bind (run row19921Orientation.signs 6 0x60b161a4a1b7a1b5605250b1) = box19921_15_gram47_run0 :=
  box19921_15_gram47_run0_eq

private def box19921_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram47_run0 0 0 3 11 (-96272849233902) false).map Grid.toRows)
private def box19921_15_gram47_left : Option (Grid 12) := box19921_15_gram47_leftRows.map Grid.ofRows
private theorem box19921_15_gram47_left_eq : splitChild? row19921Orientation.signs box19921_15_gram47_run0 0 0 3 11 (-96272849233902) false = box19921_15_gram47_left := by decide +kernel

private def box19921_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram47_run0 0 0 3 11 (-96272849233902) true).map Grid.toRows)
private def box19921_15_gram47_right : Option (Grid 12) := box19921_15_gram47_rightRows.map Grid.ofRows
private theorem box19921_15_gram47_right_eq : splitChild? row19921Orientation.signs box19921_15_gram47_run0 0 0 3 11 (-96272849233902) true = box19921_15_gram47_right := by decide +kernel

private def box19921_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram47_left.bind (run row19921Orientation.signs 19 0x2130632021b5b25360b1321043a721b561a464b1b4a161b0a3b7a1b7a5b371b3b073b25353b1))).map Grid.toRows)
private def box19921_15_gram48_run0 : Option (Grid 12) := box19921_15_gram48_run0Rows.map Grid.ofRows
private theorem box19921_15_gram48_run0_eq : (box19921_15_gram47_left.bind (run row19921Orientation.signs 19 0x2130632021b5b25360b1321043a721b561a464b1b4a161b0a3b7a1b7a5b371b3b073b25353b1)) = box19921_15_gram48_run0 := by decide +kernel

private theorem box19921_15_gram48_run : box19921_15_gram47_left.bind (run row19921Orientation.signs 19 0x2130632021b5b25360b1321043a721b561a464b1b4a161b0a3b7a1b7a5b371b3b073b25353b1) = box19921_15_gram48_run0 :=
  box19921_15_gram48_run0_eq

private def box19921_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram48_run0 0 0 0 11 (293778188208) false).map Grid.toRows)
private def box19921_15_gram48_left : Option (Grid 12) := box19921_15_gram48_leftRows.map Grid.ofRows
private theorem box19921_15_gram48_left_eq : splitChild? row19921Orientation.signs box19921_15_gram48_run0 0 0 0 11 (293778188208) false = box19921_15_gram48_left := by decide +kernel

private def box19921_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram48_run0 0 0 0 11 (293778188208) true).map Grid.toRows)
private def box19921_15_gram48_right : Option (Grid 12) := box19921_15_gram48_rightRows.map Grid.ofRows
private theorem box19921_15_gram48_right_eq : splitChild? row19921Orientation.signs box19921_15_gram48_run0 0 0 0 11 (293778188208) true = box19921_15_gram48_right := by decide +kernel

private def box19921_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram48_left.bind (run row19921Orientation.signs 32 0xa0626042643243b142b132b160b1b4a143a1b251b2314031b421432143b0b6a0b4a063a032a02150a230a13021306320b210321042a6a0b3a263a253603260b150b14231b03163b021303210))).map Grid.toRows)
private def box19921_15_gram49_run0 : Option (Grid 12) := box19921_15_gram49_run0Rows.map Grid.ofRows
private theorem box19921_15_gram49_run0_eq : (box19921_15_gram48_left.bind (run row19921Orientation.signs 32 0xa0626042643243b142b132b160b1b4a143a1b251b2314031b421432143b0b6a0b4a063a032a02150a230a13021306320b210321042a6a0b3a263a253603260b150b14231b03163b021303210)) = box19921_15_gram49_run0 := by decide +kernel

private def box19921_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram49_run0.bind (run row19921Orientation.signs 6 0xa0626042643243b142b132b1))).map Grid.toRows)
private def box19921_15_gram49_run32 : Option (Grid 12) := box19921_15_gram49_run32Rows.map Grid.ofRows
private theorem box19921_15_gram49_run32_eq : (box19921_15_gram49_run0.bind (run row19921Orientation.signs 6 0xa0626042643243b142b132b1)) = box19921_15_gram49_run32 := by decide +kernel

private theorem box19921_15_gram49_run : box19921_15_gram48_left.bind (run row19921Orientation.signs 38 0xa0626042643243b142b132b160b1b4a143a1b251b2314031b421432143b0b6a0b4a063a032a02150a230a13021306320b210321042a6a0b3a263a253603260b150b14231b03163b021303210) = box19921_15_gram49_run32 :=
  run_from_eq row19921Orientation.signs 32 6 0xa0626042643243b142b132b160b1b4a143a1b251b2314031b421432143b0b6a0b4a063a032a02150a230a13021306320b210321042a6a0b3a263a253603260b150b14231b03163b021303210 box19921_15_gram49_run0_eq (box19921_15_gram49_run32_eq)

def box19921_15_gram49 : Tree 12 := .close 38 0xa0626042643243b142b132b160b1b4a143a1b251b2314031b421432143b0b6a0b4a063a032a02150a230a13021306320b210321042a6a0b3a263a253603260b150b14231b03163b021303210
private theorem box19921_15_gram49_checked : box19921_15_gram49.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram49_run (by decide +kernel)

private def box19921_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram48_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031))).map Grid.toRows)
private def box19921_15_gram50_run0 : Option (Grid 12) := box19921_15_gram50_run0Rows.map Grid.ofRows
private theorem box19921_15_gram50_run0_eq : (box19921_15_gram48_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031)) = box19921_15_gram50_run0 := by decide +kernel

private theorem box19921_15_gram50_run : box19921_15_gram48_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031) = box19921_15_gram50_run0 :=
  box19921_15_gram50_run0_eq

def box19921_15_gram50 : Tree 12 := .close 4 0x506260b150b1b031
private theorem box19921_15_gram50_checked : box19921_15_gram50.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram50_run (by decide +kernel)

def box19921_15_gram48 : Tree 12 := .split 19 0x2130632021b5b25360b1321043a721b561a464b1b4a161b0a3b7a1b7a5b371b3b073b25353b1 0 11 (293778188208) box19921_15_gram49 box19921_15_gram50
private theorem box19921_15_gram48_checked : box19921_15_gram48.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram48_run box19921_15_gram48_left_eq box19921_15_gram48_right_eq box19921_15_gram49_checked box19921_15_gram50_checked

private def box19921_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram47_right.bind (run row19921Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19921_15_gram51_run0 : Option (Grid 12) := box19921_15_gram51_run0Rows.map Grid.ofRows
private theorem box19921_15_gram51_run0_eq : (box19921_15_gram47_right.bind (run row19921Orientation.signs 2 0x30b1b031)) = box19921_15_gram51_run0 := by decide +kernel

private theorem box19921_15_gram51_run : box19921_15_gram47_right.bind (run row19921Orientation.signs 2 0x30b1b031) = box19921_15_gram51_run0 :=
  box19921_15_gram51_run0_eq

def box19921_15_gram51 : Tree 12 := .close 2 0x30b1b031
private theorem box19921_15_gram51_checked : box19921_15_gram51.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram51_run (by decide +kernel)

def box19921_15_gram47 : Tree 12 := .split 6 0x60b161a4a1b7a1b5605250b1 3 11 (-96272849233902) box19921_15_gram48 box19921_15_gram51
private theorem box19921_15_gram47_checked : box19921_15_gram47.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram47_run box19921_15_gram47_left_eq box19921_15_gram47_right_eq box19921_15_gram48_checked box19921_15_gram51_checked

def box19921_15_gram45 : Tree 12 := .split 1 0xb073 1 11 (96648066979359) box19921_15_gram46 box19921_15_gram47
private theorem box19921_15_gram45_checked : box19921_15_gram45.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram45_run box19921_15_gram45_left_eq box19921_15_gram45_right_eq box19921_15_gram46_checked box19921_15_gram47_checked

private def box19921_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram44_right.bind (run row19921Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19921_15_gram52_run0 : Option (Grid 12) := box19921_15_gram52_run0Rows.map Grid.ofRows
private theorem box19921_15_gram52_run0_eq : (box19921_15_gram44_right.bind (run row19921Orientation.signs 2 0x30b1b031)) = box19921_15_gram52_run0 := by decide +kernel

private theorem box19921_15_gram52_run : box19921_15_gram44_right.bind (run row19921Orientation.signs 2 0x30b1b031) = box19921_15_gram52_run0 :=
  box19921_15_gram52_run0_eq

def box19921_15_gram52 : Tree 12 := .close 2 0x30b1b031
private theorem box19921_15_gram52_checked : box19921_15_gram52.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram52_run (by decide +kernel)

def box19921_15_gram44 : Tree 12 := .split 3 0x64b06052b051 3 11 (-93976420036605) box19921_15_gram45 box19921_15_gram52
private theorem box19921_15_gram44_checked : box19921_15_gram44.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram44_run box19921_15_gram44_left_eq box19921_15_gram44_right_eq box19921_15_gram45_checked box19921_15_gram52_checked

private def box19921_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram43_right.bind (run row19921Orientation.signs 5 0x64b0a1b7605250b1b051))).map Grid.toRows)
private def box19921_15_gram53_run0 : Option (Grid 12) := box19921_15_gram53_run0Rows.map Grid.ofRows
private theorem box19921_15_gram53_run0_eq : (box19921_15_gram43_right.bind (run row19921Orientation.signs 5 0x64b0a1b7605250b1b051)) = box19921_15_gram53_run0 := by decide +kernel

private theorem box19921_15_gram53_run : box19921_15_gram43_right.bind (run row19921Orientation.signs 5 0x64b0a1b7605250b1b051) = box19921_15_gram53_run0 :=
  box19921_15_gram53_run0_eq

private def box19921_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram53_run0 0 0 3 11 (-93976420036605) false).map Grid.toRows)
private def box19921_15_gram53_left : Option (Grid 12) := box19921_15_gram53_leftRows.map Grid.ofRows
private theorem box19921_15_gram53_left_eq : splitChild? row19921Orientation.signs box19921_15_gram53_run0 0 0 3 11 (-93976420036605) false = box19921_15_gram53_left := by decide +kernel

private def box19921_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram53_run0 0 0 3 11 (-93976420036605) true).map Grid.toRows)
private def box19921_15_gram53_right : Option (Grid 12) := box19921_15_gram53_rightRows.map Grid.ofRows
private theorem box19921_15_gram53_right_eq : splitChild? row19921Orientation.signs box19921_15_gram53_run0 0 0 3 11 (-93976420036605) true = box19921_15_gram53_right := by decide +kernel

private def box19921_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram53_left.bind (run row19921Orientation.signs 5 0x61a4a3b7a1b5a5b3b073))).map Grid.toRows)
private def box19921_15_gram54_run0 : Option (Grid 12) := box19921_15_gram54_run0Rows.map Grid.ofRows
private theorem box19921_15_gram54_run0_eq : (box19921_15_gram53_left.bind (run row19921Orientation.signs 5 0x61a4a3b7a1b5a5b3b073)) = box19921_15_gram54_run0 := by decide +kernel

private theorem box19921_15_gram54_run : box19921_15_gram53_left.bind (run row19921Orientation.signs 5 0x61a4a3b7a1b5a5b3b073) = box19921_15_gram54_run0 :=
  box19921_15_gram54_run0_eq

private def box19921_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram54_run0 0 0 1 11 (101989802581419) false).map Grid.toRows)
private def box19921_15_gram54_left : Option (Grid 12) := box19921_15_gram54_leftRows.map Grid.ofRows
private theorem box19921_15_gram54_left_eq : splitChild? row19921Orientation.signs box19921_15_gram54_run0 0 0 1 11 (101989802581419) false = box19921_15_gram54_left := by decide +kernel

private def box19921_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram54_run0 0 0 1 11 (101989802581419) true).map Grid.toRows)
private def box19921_15_gram54_right : Option (Grid 12) := box19921_15_gram54_rightRows.map Grid.ofRows
private theorem box19921_15_gram54_right_eq : splitChild? row19921Orientation.signs box19921_15_gram54_run0 0 0 1 11 (101989802581419) true = box19921_15_gram54_right := by decide +kernel

private def box19921_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram54_left.bind (run row19921Orientation.signs 31 0x2130321021b5b25364b1b4802130321021b561a48073b25364b161b0b48021303210a1b7a1b521b561a4a5b3a1b371b370b3b253605253b160b150b1b051))).map Grid.toRows)
private def box19921_15_gram55_run0 : Option (Grid 12) := box19921_15_gram55_run0Rows.map Grid.ofRows
private theorem box19921_15_gram55_run0_eq : (box19921_15_gram54_left.bind (run row19921Orientation.signs 31 0x2130321021b5b25364b1b4802130321021b561a48073b25364b161b0b48021303210a1b7a1b521b561a4a5b3a1b371b370b3b253605253b160b150b1b051)) = box19921_15_gram55_run0 := by decide +kernel

private theorem box19921_15_gram55_run : box19921_15_gram54_left.bind (run row19921Orientation.signs 31 0x2130321021b5b25364b1b4802130321021b561a48073b25364b161b0b48021303210a1b7a1b521b561a4a5b3a1b371b370b3b253605253b160b150b1b051) = box19921_15_gram55_run0 :=
  box19921_15_gram55_run0_eq

private def box19921_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram55_run0 0 0 3 11 (-96272849233902) false).map Grid.toRows)
private def box19921_15_gram55_left : Option (Grid 12) := box19921_15_gram55_leftRows.map Grid.ofRows
private theorem box19921_15_gram55_left_eq : splitChild? row19921Orientation.signs box19921_15_gram55_run0 0 0 3 11 (-96272849233902) false = box19921_15_gram55_left := by decide +kernel

private def box19921_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram55_run0 0 0 3 11 (-96272849233902) true).map Grid.toRows)
private def box19921_15_gram55_right : Option (Grid 12) := box19921_15_gram55_rightRows.map Grid.ofRows
private theorem box19921_15_gram55_right_eq : splitChild? row19921Orientation.signs box19921_15_gram55_run0 0 0 3 11 (-96272849233902) true = box19921_15_gram55_right := by decide +kernel

private def box19921_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram55_left.bind (run row19921Orientation.signs 32 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b163b021306320321043a721b561a4a5b3a1b3b25364b160b1b4a121303210a3b721b561a4a1b371b3b073b25353b1))).map Grid.toRows)
private def box19921_15_gram56_run0 : Option (Grid 12) := box19921_15_gram56_run0Rows.map Grid.ofRows
private theorem box19921_15_gram56_run0_eq : (box19921_15_gram55_left.bind (run row19921Orientation.signs 32 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b163b021306320321043a721b561a4a5b3a1b3b25364b160b1b4a121303210a3b721b561a4a1b371b3b073b25353b1)) = box19921_15_gram56_run0 := by decide +kernel

private def box19921_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram56_run0.bind (run row19921Orientation.signs 32 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320))).map Grid.toRows)
private def box19921_15_gram56_run32 : Option (Grid 12) := box19921_15_gram56_run32Rows.map Grid.ofRows
private theorem box19921_15_gram56_run32_eq : (box19921_15_gram56_run0.bind (run row19921Orientation.signs 32 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320)) = box19921_15_gram56_run32 := by decide +kernel

private def box19921_15_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram56_run32.bind (run row19921Orientation.signs 4 0xa243423143212130))).map Grid.toRows)
private def box19921_15_gram56_run64 : Option (Grid 12) := box19921_15_gram56_run64Rows.map Grid.ofRows
private theorem box19921_15_gram56_run64_eq : (box19921_15_gram56_run32.bind (run row19921Orientation.signs 4 0xa243423143212130)) = box19921_15_gram56_run64 := by decide +kernel

private theorem box19921_15_gram56_run : box19921_15_gram55_left.bind (run row19921Orientation.signs 68 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b163b021306320321043a721b561a4a5b3a1b3b25364b160b1b4a121303210a3b721b561a4a1b371b3b073b25353b1) = box19921_15_gram56_run64 :=
  run_from_eq row19921Orientation.signs 32 36 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b163b021306320321043a721b561a4a5b3a1b3b25364b160b1b4a121303210a3b721b561a4a1b371b3b073b25353b1 box19921_15_gram56_run0_eq (run_from_eq row19921Orientation.signs 32 4 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320 box19921_15_gram56_run32_eq (box19921_15_gram56_run64_eq))

def box19921_15_gram56 : Tree 12 := .close 68 0xa243423143212130321042a621a4a263a25343a242312130321042a621a4a25343a242312130321042a6a263a25343a242312130321042a621b5a263b253a25343a2427121306320321042a621b572b3a263b253a253725360b163b021306320321043a721b561a4a5b3a1b3b25364b160b1b4a121303210a3b721b561a4a1b371b3b073b25353b1
private theorem box19921_15_gram56_checked : box19921_15_gram56.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram56_run (by decide +kernel)

private def box19921_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram55_right.bind (run row19921Orientation.signs 32 0x2130321042a621b5a263b25321306320321021b5b253a25360b12130321061a4a8b3605264b150b1b4a1a3b7a1b7a1b521b587b3a5b381b371b3b073b25353b163b0))).map Grid.toRows)
private def box19921_15_gram57_run0 : Option (Grid 12) := box19921_15_gram57_run0Rows.map Grid.ofRows
private theorem box19921_15_gram57_run0_eq : (box19921_15_gram55_right.bind (run row19921Orientation.signs 32 0x2130321042a621b5a263b25321306320321021b5b253a25360b12130321061a4a8b3605264b150b1b4a1a3b7a1b7a1b521b587b3a5b381b371b3b073b25353b163b0)) = box19921_15_gram57_run0 := by decide +kernel

private def box19921_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram57_run0.bind (run row19921Orientation.signs 1 0x2130))).map Grid.toRows)
private def box19921_15_gram57_run32 : Option (Grid 12) := box19921_15_gram57_run32Rows.map Grid.ofRows
private theorem box19921_15_gram57_run32_eq : (box19921_15_gram57_run0.bind (run row19921Orientation.signs 1 0x2130)) = box19921_15_gram57_run32 := by decide +kernel

private theorem box19921_15_gram57_run : box19921_15_gram55_right.bind (run row19921Orientation.signs 33 0x2130321042a621b5a263b25321306320321021b5b253a25360b12130321061a4a8b3605264b150b1b4a1a3b7a1b7a1b521b587b3a5b381b371b3b073b25353b163b0) = box19921_15_gram57_run32 :=
  run_from_eq row19921Orientation.signs 32 1 0x2130321042a621b5a263b25321306320321021b5b253a25360b12130321061a4a8b3605264b150b1b4a1a3b7a1b7a1b521b587b3a5b381b371b3b073b25353b163b0 box19921_15_gram57_run0_eq (box19921_15_gram57_run32_eq)

private def box19921_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram57_run32 0 0 0 11 (2409287765978) false).map Grid.toRows)
private def box19921_15_gram57_left : Option (Grid 12) := box19921_15_gram57_leftRows.map Grid.ofRows
private theorem box19921_15_gram57_left_eq : splitChild? row19921Orientation.signs box19921_15_gram57_run32 0 0 0 11 (2409287765978) false = box19921_15_gram57_left := by decide +kernel

private def box19921_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram57_run32 0 0 0 11 (2409287765978) true).map Grid.toRows)
private def box19921_15_gram57_right : Option (Grid 12) := box19921_15_gram57_rightRows.map Grid.ofRows
private theorem box19921_15_gram57_right_eq : splitChild? row19921Orientation.signs box19921_15_gram57_run32 0 0 0 11 (2409287765978) true = box19921_15_gram57_right := by decide +kernel

private def box19921_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram57_left.bind (run row19921Orientation.signs 30 0xa762764264b142b1b4a17251b2317621b42161b076a072a032a0a1802150a2307230a1307130b210a0b380b370b3b6a38073603260b150b1b03163b0))).map Grid.toRows)
private def box19921_15_gram58_run0 : Option (Grid 12) := box19921_15_gram58_run0Rows.map Grid.ofRows
private theorem box19921_15_gram58_run0_eq : (box19921_15_gram57_left.bind (run row19921Orientation.signs 30 0xa762764264b142b1b4a17251b2317621b42161b076a072a032a0a1802150a2307230a1307130b210a0b380b370b3b6a38073603260b150b1b03163b0)) = box19921_15_gram58_run0 := by decide +kernel

private theorem box19921_15_gram58_run : box19921_15_gram57_left.bind (run row19921Orientation.signs 30 0xa762764264b142b1b4a17251b2317621b42161b076a072a032a0a1802150a2307230a1307130b210a0b380b370b3b6a38073603260b150b1b03163b0) = box19921_15_gram58_run0 :=
  box19921_15_gram58_run0_eq

def box19921_15_gram58 : Tree 12 := .close 30 0xa762764264b142b1b4a17251b2317621b42161b076a072a032a0a1802150a2307230a1307130b210a0b380b370b3b6a38073603260b150b1b03163b0
private theorem box19921_15_gram58_checked : box19921_15_gram58.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram58_run (by decide +kernel)

private def box19921_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram57_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031))).map Grid.toRows)
private def box19921_15_gram59_run0 : Option (Grid 12) := box19921_15_gram59_run0Rows.map Grid.ofRows
private theorem box19921_15_gram59_run0_eq : (box19921_15_gram57_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031)) = box19921_15_gram59_run0 := by decide +kernel

private theorem box19921_15_gram59_run : box19921_15_gram57_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031) = box19921_15_gram59_run0 :=
  box19921_15_gram59_run0_eq

def box19921_15_gram59 : Tree 12 := .close 4 0x506260b150b1b031
private theorem box19921_15_gram59_checked : box19921_15_gram59.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram59_run (by decide +kernel)

def box19921_15_gram57 : Tree 12 := .split 33 0x2130321042a621b5a263b25321306320321021b5b253a25360b12130321061a4a8b3605264b150b1b4a1a3b7a1b7a1b521b587b3a5b381b371b3b073b25353b163b0 0 11 (2409287765978) box19921_15_gram58 box19921_15_gram59
private theorem box19921_15_gram57_checked : box19921_15_gram57.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram57_run box19921_15_gram57_left_eq box19921_15_gram57_right_eq box19921_15_gram58_checked box19921_15_gram59_checked

def box19921_15_gram55 : Tree 12 := .split 31 0x2130321021b5b25364b1b4802130321021b561a48073b25364b161b0b48021303210a1b7a1b521b561a4a5b3a1b371b370b3b253605253b160b150b1b051 3 11 (-96272849233902) box19921_15_gram56 box19921_15_gram57
private theorem box19921_15_gram55_checked : box19921_15_gram55.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram55_run box19921_15_gram55_left_eq box19921_15_gram55_right_eq box19921_15_gram56_checked box19921_15_gram57_checked

private def box19921_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram54_right.bind (run row19921Orientation.signs 28 0x321021306320321021b5b25360b12130321021b561a4b25364b1b4a163b061b02130321021b5a5b3a1b370b3b253605253b160b150b1b051))).map Grid.toRows)
private def box19921_15_gram60_run0 : Option (Grid 12) := box19921_15_gram60_run0Rows.map Grid.ofRows
private theorem box19921_15_gram60_run0_eq : (box19921_15_gram54_right.bind (run row19921Orientation.signs 28 0x321021306320321021b5b25360b12130321021b561a4b25364b1b4a163b061b02130321021b5a5b3a1b370b3b253605253b160b150b1b051)) = box19921_15_gram60_run0 := by decide +kernel

private theorem box19921_15_gram60_run : box19921_15_gram54_right.bind (run row19921Orientation.signs 28 0x321021306320321021b5b25360b12130321021b561a4b25364b1b4a163b061b02130321021b5a5b3a1b370b3b253605253b160b150b1b051) = box19921_15_gram60_run0 :=
  box19921_15_gram60_run0_eq

private def box19921_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram60_run0 0 0 3 11 (-96272849233902) false).map Grid.toRows)
private def box19921_15_gram60_left : Option (Grid 12) := box19921_15_gram60_leftRows.map Grid.ofRows
private theorem box19921_15_gram60_left_eq : splitChild? row19921Orientation.signs box19921_15_gram60_run0 0 0 3 11 (-96272849233902) false = box19921_15_gram60_left := by decide +kernel

private def box19921_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram60_run0 0 0 3 11 (-96272849233902) true).map Grid.toRows)
private def box19921_15_gram60_right : Option (Grid 12) := box19921_15_gram60_rightRows.map Grid.ofRows
private theorem box19921_15_gram60_right_eq : splitChild? row19921Orientation.signs box19921_15_gram60_run0 0 0 3 11 (-96272849233902) true = box19921_15_gram60_right := by decide +kernel

private def box19921_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram60_left.bind (run row19921Orientation.signs 32 0xa04343a2a04242b1b4a1403143212130321043a742a621a4a1b3a0b3a263a25343a263b142b1b4a121303210a3b742a621b561a4a5b3a1b3a263b253a25363b153b1b031))).map Grid.toRows)
private def box19921_15_gram61_run0 : Option (Grid 12) := box19921_15_gram61_run0Rows.map Grid.ofRows
private theorem box19921_15_gram61_run0_eq : (box19921_15_gram60_left.bind (run row19921Orientation.signs 32 0xa04343a2a04242b1b4a1403143212130321043a742a621a4a1b3a0b3a263a25343a263b142b1b4a121303210a3b742a621b561a4a5b3a1b3a263b253a25363b153b1b031)) = box19921_15_gram61_run0 := by decide +kernel

private def box19921_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram61_run0.bind (run row19921Orientation.signs 2 0xa04343a2))).map Grid.toRows)
private def box19921_15_gram61_run32 : Option (Grid 12) := box19921_15_gram61_run32Rows.map Grid.ofRows
private theorem box19921_15_gram61_run32_eq : (box19921_15_gram61_run0.bind (run row19921Orientation.signs 2 0xa04343a2)) = box19921_15_gram61_run32 := by decide +kernel

private theorem box19921_15_gram61_run : box19921_15_gram60_left.bind (run row19921Orientation.signs 34 0xa04343a2a04242b1b4a1403143212130321043a742a621a4a1b3a0b3a263a25343a263b142b1b4a121303210a3b742a621b561a4a5b3a1b3a263b253a25363b153b1b031) = box19921_15_gram61_run32 :=
  run_from_eq row19921Orientation.signs 32 2 0xa04343a2a04242b1b4a1403143212130321043a742a621a4a1b3a0b3a263a25343a263b142b1b4a121303210a3b742a621b561a4a5b3a1b3a263b253a25363b153b1b031 box19921_15_gram61_run0_eq (box19921_15_gram61_run32_eq)

def box19921_15_gram61 : Tree 12 := .close 34 0xa04343a2a04242b1b4a1403143212130321043a742a621a4a1b3a0b3a263a25343a263b142b1b4a121303210a3b742a621b561a4a5b3a1b3a263b253a25363b153b1b031
private theorem box19921_15_gram61_checked : box19921_15_gram61.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram61_run (by decide +kernel)

private def box19921_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram60_right.bind (run row19921Orientation.signs 32 0x42a3a243423143212130321042a621a4a263a25343a243b14231b4212130632042a6a26343a260b142316320321042a621b543a561a4a5b3a1b3a263b253a25354b160b1b4a121303210a3b721b561a4a5b3a1b3b073b25353b1))).map Grid.toRows)
private def box19921_15_gram62_run0 : Option (Grid 12) := box19921_15_gram62_run0Rows.map Grid.ofRows
private theorem box19921_15_gram62_run0_eq : (box19921_15_gram60_right.bind (run row19921Orientation.signs 32 0x42a3a243423143212130321042a621a4a263a25343a243b14231b4212130632042a6a26343a260b142316320321042a621b543a561a4a5b3a1b3a263b253a25354b160b1b4a121303210a3b721b561a4a5b3a1b3b073b25353b1)) = box19921_15_gram62_run0 := by decide +kernel

private def box19921_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram62_run0.bind (run row19921Orientation.signs 13 0x42a3a243423143212130321042a621a4a263a25343a243b14231))).map Grid.toRows)
private def box19921_15_gram62_run32 : Option (Grid 12) := box19921_15_gram62_run32Rows.map Grid.ofRows
private theorem box19921_15_gram62_run32_eq : (box19921_15_gram62_run0.bind (run row19921Orientation.signs 13 0x42a3a243423143212130321042a621a4a263a25343a243b14231)) = box19921_15_gram62_run32 := by decide +kernel

private theorem box19921_15_gram62_run : box19921_15_gram60_right.bind (run row19921Orientation.signs 45 0x42a3a243423143212130321042a621a4a263a25343a243b14231b4212130632042a6a26343a260b142316320321042a621b543a561a4a5b3a1b3a263b253a25354b160b1b4a121303210a3b721b561a4a5b3a1b3b073b25353b1) = box19921_15_gram62_run32 :=
  run_from_eq row19921Orientation.signs 32 13 0x42a3a243423143212130321042a621a4a263a25343a243b14231b4212130632042a6a26343a260b142316320321042a621b543a561a4a5b3a1b3a263b253a25354b160b1b4a121303210a3b721b561a4a5b3a1b3b073b25353b1 box19921_15_gram62_run0_eq (box19921_15_gram62_run32_eq)

def box19921_15_gram62 : Tree 12 := .close 45 0x42a3a243423143212130321042a621a4a263a25343a243b14231b4212130632042a6a26343a260b142316320321042a621b543a561a4a5b3a1b3a263b253a25354b160b1b4a121303210a3b721b561a4a5b3a1b3b073b25353b1
private theorem box19921_15_gram62_checked : box19921_15_gram62.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram62_run (by decide +kernel)

def box19921_15_gram60 : Tree 12 := .split 28 0x321021306320321021b5b25360b12130321021b561a4b25364b1b4a163b061b02130321021b5a5b3a1b370b3b253605253b160b150b1b051 3 11 (-96272849233902) box19921_15_gram61 box19921_15_gram62
private theorem box19921_15_gram60_checked : box19921_15_gram60.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram60_run box19921_15_gram60_left_eq box19921_15_gram60_right_eq box19921_15_gram61_checked box19921_15_gram62_checked

def box19921_15_gram54 : Tree 12 := .split 5 0x61a4a3b7a1b5a5b3b073 1 11 (101989802581419) box19921_15_gram55 box19921_15_gram60
private theorem box19921_15_gram54_checked : box19921_15_gram54.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram54_run box19921_15_gram54_left_eq box19921_15_gram54_right_eq box19921_15_gram55_checked box19921_15_gram60_checked

private def box19921_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram53_right.bind (run row19921Orientation.signs 9 0x2130321061a4a3b7a1b521b5a5b3b073b253))).map Grid.toRows)
private def box19921_15_gram63_run0 : Option (Grid 12) := box19921_15_gram63_run0Rows.map Grid.ofRows
private theorem box19921_15_gram63_run0_eq : (box19921_15_gram53_right.bind (run row19921Orientation.signs 9 0x2130321061a4a3b7a1b521b5a5b3b073b253)) = box19921_15_gram63_run0 := by decide +kernel

private theorem box19921_15_gram63_run : box19921_15_gram53_right.bind (run row19921Orientation.signs 9 0x2130321061a4a3b7a1b521b5a5b3b073b253) = box19921_15_gram63_run0 :=
  box19921_15_gram63_run0_eq

private def box19921_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram63_run0 0 0 1 11 (101989802581419) false).map Grid.toRows)
private def box19921_15_gram63_left : Option (Grid 12) := box19921_15_gram63_leftRows.map Grid.ofRows
private theorem box19921_15_gram63_left_eq : splitChild? row19921Orientation.signs box19921_15_gram63_run0 0 0 1 11 (101989802581419) false = box19921_15_gram63_left := by decide +kernel

private def box19921_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram63_run0 0 0 1 11 (101989802581419) true).map Grid.toRows)
private def box19921_15_gram63_right : Option (Grid 12) := box19921_15_gram63_rightRows.map Grid.ofRows
private theorem box19921_15_gram63_right_eq : splitChild? row19921Orientation.signs box19921_15_gram63_run0 0 0 1 11 (101989802581419) true = box19921_15_gram63_right := by decide +kernel

private def box19921_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram63_left.bind (run row19921Orientation.signs 8 0x50212130321021b5b25353b150b1b031))).map Grid.toRows)
private def box19921_15_gram64_run0 : Option (Grid 12) := box19921_15_gram64_run0Rows.map Grid.ofRows
private theorem box19921_15_gram64_run0_eq : (box19921_15_gram63_left.bind (run row19921Orientation.signs 8 0x50212130321021b5b25353b150b1b031)) = box19921_15_gram64_run0 := by decide +kernel

private theorem box19921_15_gram64_run : box19921_15_gram63_left.bind (run row19921Orientation.signs 8 0x50212130321021b5b25353b150b1b031) = box19921_15_gram64_run0 :=
  box19921_15_gram64_run0_eq

def box19921_15_gram64 : Tree 12 := .close 8 0x50212130321021b5b25353b150b1b031
private theorem box19921_15_gram64_checked : box19921_15_gram64.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram64_run (by decide +kernel)

private def box19921_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram63_right.bind (run row19921Orientation.signs 26 0x64b1632061a461b264b160b1b251b4802130321061a4807364b161b0b48021303210a1b721b570b3b253605253b160b150b1b051))).map Grid.toRows)
private def box19921_15_gram65_run0 : Option (Grid 12) := box19921_15_gram65_run0Rows.map Grid.ofRows
private theorem box19921_15_gram65_run0_eq : (box19921_15_gram63_right.bind (run row19921Orientation.signs 26 0x64b1632061a461b264b160b1b251b4802130321061a4807364b161b0b48021303210a1b721b570b3b253605253b160b150b1b051)) = box19921_15_gram65_run0 := by decide +kernel

private theorem box19921_15_gram65_run : box19921_15_gram63_right.bind (run row19921Orientation.signs 26 0x64b1632061a461b264b160b1b251b4802130321061a4807364b161b0b48021303210a1b721b570b3b253605253b160b150b1b051) = box19921_15_gram65_run0 :=
  box19921_15_gram65_run0_eq

private def box19921_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram65_run0 0 0 3 11 (-91679990839308) false).map Grid.toRows)
private def box19921_15_gram65_left : Option (Grid 12) := box19921_15_gram65_leftRows.map Grid.ofRows
private theorem box19921_15_gram65_left_eq : splitChild? row19921Orientation.signs box19921_15_gram65_run0 0 0 3 11 (-91679990839308) false = box19921_15_gram65_left := by decide +kernel

private def box19921_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram65_run0 0 0 3 11 (-91679990839308) true).map Grid.toRows)
private def box19921_15_gram65_right : Option (Grid 12) := box19921_15_gram65_rightRows.map Grid.ofRows
private theorem box19921_15_gram65_right_eq : splitChild? row19921Orientation.signs box19921_15_gram65_run0 0 0 3 11 (-91679990839308) true = box19921_15_gram65_right := by decide +kernel

private def box19921_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram65_left.bind (run row19921Orientation.signs 32 0x4321213032a421a442a3a24343a2423143212130321043ba42a621b5a263b42121306320321042a6a263b253a25364b160b1b4a1427163b021306320321043a721b561a4a1b3b25364b160b1b4a161b021303210a3b7a1b521b561a4a5b372b3a1b3b073b25353b1))).map Grid.toRows)
private def box19921_15_gram66_run0 : Option (Grid 12) := box19921_15_gram66_run0Rows.map Grid.ofRows
private theorem box19921_15_gram66_run0_eq : (box19921_15_gram65_left.bind (run row19921Orientation.signs 32 0x4321213032a421a442a3a24343a2423143212130321043ba42a621b5a263b42121306320321042a6a263b253a25364b160b1b4a1427163b021306320321043a721b561a4a1b3b25364b160b1b4a161b021303210a3b7a1b521b561a4a5b372b3a1b3b073b25353b1)) = box19921_15_gram66_run0 := by decide +kernel

private def box19921_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram66_run0.bind (run row19921Orientation.signs 20 0x4321213032a421a442a3a24343a2423143212130321043ba42a621b5a263b42121306320321042a6))).map Grid.toRows)
private def box19921_15_gram66_run32 : Option (Grid 12) := box19921_15_gram66_run32Rows.map Grid.ofRows
private theorem box19921_15_gram66_run32_eq : (box19921_15_gram66_run0.bind (run row19921Orientation.signs 20 0x4321213032a421a442a3a24343a2423143212130321043ba42a621b5a263b42121306320321042a6)) = box19921_15_gram66_run32 := by decide +kernel

private theorem box19921_15_gram66_run : box19921_15_gram65_left.bind (run row19921Orientation.signs 52 0x4321213032a421a442a3a24343a2423143212130321043ba42a621b5a263b42121306320321042a6a263b253a25364b160b1b4a1427163b021306320321043a721b561a4a1b3b25364b160b1b4a161b021303210a3b7a1b521b561a4a5b372b3a1b3b073b25353b1) = box19921_15_gram66_run32 :=
  run_from_eq row19921Orientation.signs 32 20 0x4321213032a421a442a3a24343a2423143212130321043ba42a621b5a263b42121306320321042a6a263b253a25364b160b1b4a1427163b021306320321043a721b561a4a1b3b25364b160b1b4a161b021303210a3b7a1b521b561a4a5b372b3a1b3b073b25353b1 box19921_15_gram66_run0_eq (box19921_15_gram66_run32_eq)

def box19921_15_gram66 : Tree 12 := .close 52 0x4321213032a421a442a3a24343a2423143212130321043ba42a621b5a263b42121306320321042a6a263b253a25364b160b1b4a1427163b021306320321043a721b561a4a1b3b25364b160b1b4a161b021303210a3b7a1b521b561a4a5b372b3a1b3b073b25353b1
private theorem box19921_15_gram66_checked : box19921_15_gram66.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram66_run (by decide +kernel)

private def box19921_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram65_right.bind (run row19921Orientation.signs 12 0x312021a661a561a4a5b3a2b3a1b3b253a153653253b163b0))).map Grid.toRows)
private def box19921_15_gram67_run0 : Option (Grid 12) := box19921_15_gram67_run0Rows.map Grid.ofRows
private theorem box19921_15_gram67_run0_eq : (box19921_15_gram65_right.bind (run row19921Orientation.signs 12 0x312021a661a561a4a5b3a2b3a1b3b253a153653253b163b0)) = box19921_15_gram67_run0 := by decide +kernel

private theorem box19921_15_gram67_run : box19921_15_gram65_right.bind (run row19921Orientation.signs 12 0x312021a661a561a4a5b3a2b3a1b3b253a153653253b163b0) = box19921_15_gram67_run0 :=
  box19921_15_gram67_run0_eq

def box19921_15_gram67 : Tree 12 := .close 12 0x312021a661a561a4a5b3a2b3a1b3b253a153653253b163b0
private theorem box19921_15_gram67_checked : box19921_15_gram67.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram67_run (by decide +kernel)

def box19921_15_gram65 : Tree 12 := .split 26 0x64b1632061a461b264b160b1b251b4802130321061a4807364b161b0b48021303210a1b721b570b3b253605253b160b150b1b051 3 11 (-91679990839308) box19921_15_gram66 box19921_15_gram67
private theorem box19921_15_gram65_checked : box19921_15_gram65.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram65_run box19921_15_gram65_left_eq box19921_15_gram65_right_eq box19921_15_gram66_checked box19921_15_gram67_checked

def box19921_15_gram63 : Tree 12 := .split 9 0x2130321061a4a3b7a1b521b5a5b3b073b253 1 11 (101989802581419) box19921_15_gram64 box19921_15_gram65
private theorem box19921_15_gram63_checked : box19921_15_gram63.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram63_run box19921_15_gram63_left_eq box19921_15_gram63_right_eq box19921_15_gram64_checked box19921_15_gram65_checked

def box19921_15_gram53 : Tree 12 := .split 5 0x64b0a1b7605250b1b051 3 11 (-93976420036605) box19921_15_gram54 box19921_15_gram63
private theorem box19921_15_gram53_checked : box19921_15_gram53.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram53_run box19921_15_gram53_left_eq box19921_15_gram53_right_eq box19921_15_gram54_checked box19921_15_gram63_checked

def box19921_15_gram43 : Tree 12 := .split 6 0xb073a05170b8a1b587b3a5b3 1 11 (99318934780389) box19921_15_gram44 box19921_15_gram53
theorem box19921_15_gram43_checked : box19921_15_gram43.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram43_run box19921_15_gram43_left_eq box19921_15_gram43_right_eq box19921_15_gram44_checked box19921_15_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

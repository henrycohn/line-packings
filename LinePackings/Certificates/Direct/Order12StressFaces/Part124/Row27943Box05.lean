module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27943_5_start : Option (Grid 12) := box27943_5_startRows.map Grid.ofRows
private theorem box27943_5_start_eq : (some (angleStart row27943Pattern row27943Cuts (205635062673177, 206004498580110))) = box27943_5_start := by decide +kernel

private def box27943_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_start.bind (run row27943Orientation.signs 13 0xa253321021303210213032102130321021303210213063a9a395))).map Grid.toRows)
private def box27943_5_gram0_run0 : Option (Grid 12) := box27943_5_gram0_run0Rows.map Grid.ofRows
private theorem box27943_5_gram0_run0_eq : (box27943_5_start.bind (run row27943Orientation.signs 13 0xa253321021303210213032102130321021303210213063a9a395)) = box27943_5_gram0_run0 := by decide +kernel

private theorem box27943_5_gram0_run : box27943_5_start.bind (run row27943Orientation.signs 13 0xa253321021303210213032102130321021303210213063a9a395) = box27943_5_gram0_run0 :=
  box27943_5_gram0_run0_eq

private def box27943_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram0_run0 0 0 3 11 (-112494026408898) false).map Grid.toRows)
private def box27943_5_gram0_left : Option (Grid 12) := box27943_5_gram0_leftRows.map Grid.ofRows
private theorem box27943_5_gram0_left_eq : splitChild? row27943Orientation.signs box27943_5_gram0_run0 0 0 3 11 (-112494026408898) false = box27943_5_gram0_left := by decide +kernel

private def box27943_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram0_run0 0 0 3 11 (-112494026408898) true).map Grid.toRows)
private def box27943_5_gram0_right : Option (Grid 12) := box27943_5_gram0_rightRows.map Grid.ofRows
private theorem box27943_5_gram0_right_eq : splitChild? row27943Orientation.signs box27943_5_gram0_run0 0 0 3 11 (-112494026408898) true = box27943_5_gram0_right := by decide +kernel

private def box27943_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3))).map Grid.toRows)
private def box27943_5_gram1_run0 : Option (Grid 12) := box27943_5_gram1_run0Rows.map Grid.ofRows
private theorem box27943_5_gram1_run0_eq : (box27943_5_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3)) = box27943_5_gram1_run0 := by decide +kernel

private theorem box27943_5_gram1_run : box27943_5_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3) = box27943_5_gram1_run0 :=
  box27943_5_gram1_run0_eq

private def box27943_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram1_run0 0 0 1 11 (74646789007447) false).map Grid.toRows)
private def box27943_5_gram1_left : Option (Grid 12) := box27943_5_gram1_leftRows.map Grid.ofRows
private theorem box27943_5_gram1_left_eq : splitChild? row27943Orientation.signs box27943_5_gram1_run0 0 0 1 11 (74646789007447) false = box27943_5_gram1_left := by decide +kernel

private def box27943_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram1_run0 0 0 1 11 (74646789007447) true).map Grid.toRows)
private def box27943_5_gram1_right : Option (Grid 12) := box27943_5_gram1_rightRows.map Grid.ofRows
private theorem box27943_5_gram1_right_eq : splitChild? row27943Orientation.signs box27943_5_gram1_run0 0 0 1 11 (74646789007447) true = box27943_5_gram1_right := by decide +kernel

private theorem box27943_5_gram2_run : box27943_5_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_5_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_5_gram1_left

private def box27943_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram1_left 0 0 3 11 (-159249262494504) false).map Grid.toRows)
private def box27943_5_gram2_left : Option (Grid 12) := box27943_5_gram2_leftRows.map Grid.ofRows
private theorem box27943_5_gram2_left_eq : splitChild? row27943Orientation.signs box27943_5_gram1_left 0 0 3 11 (-159249262494504) false = box27943_5_gram2_left := by decide +kernel

private def box27943_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram1_left 0 0 3 11 (-159249262494504) true).map Grid.toRows)
private def box27943_5_gram2_right : Option (Grid 12) := box27943_5_gram2_rightRows.map Grid.ofRows
private theorem box27943_5_gram2_right_eq : splitChild? row27943Orientation.signs box27943_5_gram1_left 0 0 3 11 (-159249262494504) true = box27943_5_gram2_right := by decide +kernel

private def box27943_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram2_left.bind (run row27943Orientation.signs 3 0x8093918398b3))).map Grid.toRows)
private def box27943_5_gram3_run0 : Option (Grid 12) := box27943_5_gram3_run0Rows.map Grid.ofRows
private theorem box27943_5_gram3_run0_eq : (box27943_5_gram2_left.bind (run row27943Orientation.signs 3 0x8093918398b3)) = box27943_5_gram3_run0 := by decide +kernel

private theorem box27943_5_gram3_run : box27943_5_gram2_left.bind (run row27943Orientation.signs 3 0x8093918398b3) = box27943_5_gram3_run0 :=
  box27943_5_gram3_run0_eq

private def box27943_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram3_run0 0 0 1 11 (46566253535788) false).map Grid.toRows)
private def box27943_5_gram3_left : Option (Grid 12) := box27943_5_gram3_leftRows.map Grid.ofRows
private theorem box27943_5_gram3_left_eq : splitChild? row27943Orientation.signs box27943_5_gram3_run0 0 0 1 11 (46566253535788) false = box27943_5_gram3_left := by decide +kernel

private def box27943_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram3_run0 0 0 1 11 (46566253535788) true).map Grid.toRows)
private def box27943_5_gram3_right : Option (Grid 12) := box27943_5_gram3_rightRows.map Grid.ofRows
private theorem box27943_5_gram3_right_eq : splitChild? row27943Orientation.signs box27943_5_gram3_run0 0 0 1 11 (46566253535788) true = box27943_5_gram3_right := by decide +kernel

private def box27943_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram3_left.bind (run row27943Orientation.signs 4 0x63b161b585b1b031))).map Grid.toRows)
private def box27943_5_gram4_run0 : Option (Grid 12) := box27943_5_gram4_run0Rows.map Grid.ofRows
private theorem box27943_5_gram4_run0_eq : (box27943_5_gram3_left.bind (run row27943Orientation.signs 4 0x63b161b585b1b031)) = box27943_5_gram4_run0 := by decide +kernel

private theorem box27943_5_gram4_run : box27943_5_gram3_left.bind (run row27943Orientation.signs 4 0x63b161b585b1b031) = box27943_5_gram4_run0 :=
  box27943_5_gram4_run0_eq

private def box27943_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram4_run0 0 0 3 11 (-182626880537307) false).map Grid.toRows)
private def box27943_5_gram4_left : Option (Grid 12) := box27943_5_gram4_leftRows.map Grid.ofRows
private theorem box27943_5_gram4_left_eq : splitChild? row27943Orientation.signs box27943_5_gram4_run0 0 0 3 11 (-182626880537307) false = box27943_5_gram4_left := by decide +kernel

private def box27943_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram4_run0 0 0 3 11 (-182626880537307) true).map Grid.toRows)
private def box27943_5_gram4_right : Option (Grid 12) := box27943_5_gram4_rightRows.map Grid.ofRows
private theorem box27943_5_gram4_right_eq : splitChild? row27943Orientation.signs box27943_5_gram4_run0 0 0 3 11 (-182626880537307) true = box27943_5_gram4_right := by decide +kernel

private def box27943_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram4_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_5_gram5_run0 : Option (Grid 12) := box27943_5_gram5_run0Rows.map Grid.ofRows
private theorem box27943_5_gram5_run0_eq : (box27943_5_gram4_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_5_gram5_run0 := by decide +kernel

private theorem box27943_5_gram5_run : box27943_5_gram4_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_5_gram5_run0 :=
  box27943_5_gram5_run0_eq

def box27943_5_gram5 : Tree 12 := .close 1 0xb031
private theorem box27943_5_gram5_checked : box27943_5_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_5_gram5_run (by decide +kernel)

private def box27943_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram4_right.bind (run row27943Orientation.signs 32 0xa53232b152312130321032b9b32192b02130321092a632a692b3b083a25352b180b192812130321032a69283b083a25382b180b12130321063b932a6b0838091968121b063b9968598b391b3b083))).map Grid.toRows)
private def box27943_5_gram6_run0 : Option (Grid 12) := box27943_5_gram6_run0Rows.map Grid.ofRows
private theorem box27943_5_gram6_run0_eq : (box27943_5_gram4_right.bind (run row27943Orientation.signs 32 0xa53232b152312130321032b9b32192b02130321092a632a692b3b083a25352b180b192812130321032a69283b083a25382b180b12130321063b932a6b0838091968121b063b9968598b391b3b083)) = box27943_5_gram6_run0 := by decide +kernel

private def box27943_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram6_run0.bind (run row27943Orientation.signs 7 0xa53232b152312130321032b9b321))).map Grid.toRows)
private def box27943_5_gram6_run32 : Option (Grid 12) := box27943_5_gram6_run32Rows.map Grid.ofRows
private theorem box27943_5_gram6_run32_eq : (box27943_5_gram6_run0.bind (run row27943Orientation.signs 7 0xa53232b152312130321032b9b321)) = box27943_5_gram6_run32 := by decide +kernel

private theorem box27943_5_gram6_run : box27943_5_gram4_right.bind (run row27943Orientation.signs 39 0xa53232b152312130321032b9b32192b02130321092a632a692b3b083a25352b180b192812130321032a69283b083a25382b180b12130321063b932a6b0838091968121b063b9968598b391b3b083) = box27943_5_gram6_run32 :=
  run_from_eq row27943Orientation.signs 32 7 0xa53232b152312130321032b9b32192b02130321092a632a692b3b083a25352b180b192812130321032a69283b083a25382b180b12130321063b932a6b0838091968121b063b9968598b391b3b083 box27943_5_gram6_run0_eq (box27943_5_gram6_run32_eq)

def box27943_5_gram6 : Tree 12 := .close 39 0xa53232b152312130321032b9b32192b02130321092a632a692b3b083a25352b180b192812130321032a69283b083a25382b180b12130321063b932a6b0838091968121b063b9968598b391b3b083
private theorem box27943_5_gram6_checked : box27943_5_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram6_run (by decide +kernel)

def box27943_5_gram4 : Tree 12 := .split 4 0x63b161b585b1b031 3 11 (-182626880537307) box27943_5_gram5 box27943_5_gram6
private theorem box27943_5_gram4_checked : box27943_5_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_5_gram4_run box27943_5_gram4_left_eq box27943_5_gram4_right_eq box27943_5_gram5_checked box27943_5_gram6_checked

private def box27943_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram3_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_5_gram7_run0 : Option (Grid 12) := box27943_5_gram7_run0Rows.map Grid.ofRows
private theorem box27943_5_gram7_run0_eq : (box27943_5_gram3_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_5_gram7_run0 := by decide +kernel

private theorem box27943_5_gram7_run : box27943_5_gram3_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_5_gram7_run0 :=
  box27943_5_gram7_run0_eq

def box27943_5_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_5_gram7_checked : box27943_5_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram7_run (by decide +kernel)

def box27943_5_gram3 : Tree 12 := .split 3 0x8093918398b3 1 11 (46566253535788) box27943_5_gram4 box27943_5_gram7
private theorem box27943_5_gram3_checked : box27943_5_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_5_gram3_run box27943_5_gram3_left_eq box27943_5_gram3_right_eq box27943_5_gram4_checked box27943_5_gram7_checked

private theorem box27943_5_gram8_run : box27943_5_gram2_right.bind (run row27943Orientation.signs 0 0x0) = box27943_5_gram2_right :=
  run_from_zero row27943Orientation.signs 0 box27943_5_gram2_right

private def box27943_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram2_right 0 0 1 11 (46815171622566) false).map Grid.toRows)
private def box27943_5_gram8_left : Option (Grid 12) := box27943_5_gram8_leftRows.map Grid.ofRows
private theorem box27943_5_gram8_left_eq : splitChild? row27943Orientation.signs box27943_5_gram2_right 0 0 1 11 (46815171622566) false = box27943_5_gram8_left := by decide +kernel

private def box27943_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram2_right 0 0 1 11 (46815171622566) true).map Grid.toRows)
private def box27943_5_gram8_right : Option (Grid 12) := box27943_5_gram8_rightRows.map Grid.ofRows
private theorem box27943_5_gram8_right_eq : splitChild? row27943Orientation.signs box27943_5_gram2_right 0 0 1 11 (46815171622566) true = box27943_5_gram8_right := by decide +kernel

private def box27943_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_5_gram9_run0 : Option (Grid 12) := box27943_5_gram9_run0Rows.map Grid.ofRows
private theorem box27943_5_gram9_run0_eq : (box27943_5_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_5_gram9_run0 := by decide +kernel

private theorem box27943_5_gram9_run : box27943_5_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_5_gram9_run0 :=
  box27943_5_gram9_run0_eq

private def box27943_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram9_run0 0 0 3 11 (-135871644451701) false).map Grid.toRows)
private def box27943_5_gram9_left : Option (Grid 12) := box27943_5_gram9_leftRows.map Grid.ofRows
private theorem box27943_5_gram9_left_eq : splitChild? row27943Orientation.signs box27943_5_gram9_run0 0 0 3 11 (-135871644451701) false = box27943_5_gram9_left := by decide +kernel

private def box27943_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram9_run0 0 0 3 11 (-135871644451701) true).map Grid.toRows)
private def box27943_5_gram9_right : Option (Grid 12) := box27943_5_gram9_rightRows.map Grid.ofRows
private theorem box27943_5_gram9_right_eq : splitChild? row27943Orientation.signs box27943_5_gram9_run0 0 0 3 11 (-135871644451701) true = box27943_5_gram9_right := by decide +kernel

private def box27943_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram9_left.bind (run row27943Orientation.signs 32 0x321032b992a552a3a253523153212130321032b992a592b3a2635263a25363212130321032b992a692b3a253928152312130321032b992a69283a25382b152b1213032a6a253321021b0b08363b99685809385b998b391b363b1b031))).map Grid.toRows)
private def box27943_5_gram10_run0 : Option (Grid 12) := box27943_5_gram10_run0Rows.map Grid.ofRows
private theorem box27943_5_gram10_run0_eq : (box27943_5_gram9_left.bind (run row27943Orientation.signs 32 0x321032b992a552a3a253523153212130321032b992a592b3a2635263a25363212130321032b992a692b3a253928152312130321032b992a69283a25382b152b1213032a6a253321021b0b08363b99685809385b998b391b363b1b031)) = box27943_5_gram10_run0 := by decide +kernel

private def box27943_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram10_run0.bind (run row27943Orientation.signs 14 0x321032b992a552a3a253523153212130321032b992a592b3a2635263))).map Grid.toRows)
private def box27943_5_gram10_run32 : Option (Grid 12) := box27943_5_gram10_run32Rows.map Grid.ofRows
private theorem box27943_5_gram10_run32_eq : (box27943_5_gram10_run0.bind (run row27943Orientation.signs 14 0x321032b992a552a3a253523153212130321032b992a592b3a2635263)) = box27943_5_gram10_run32 := by decide +kernel

private theorem box27943_5_gram10_run : box27943_5_gram9_left.bind (run row27943Orientation.signs 46 0x321032b992a552a3a253523153212130321032b992a592b3a2635263a25363212130321032b992a692b3a253928152312130321032b992a69283a25382b152b1213032a6a253321021b0b08363b99685809385b998b391b363b1b031) = box27943_5_gram10_run32 :=
  run_from_eq row27943Orientation.signs 32 14 0x321032b992a552a3a253523153212130321032b992a592b3a2635263a25363212130321032b992a692b3a253928152312130321032b992a69283a25382b152b1213032a6a253321021b0b08363b99685809385b998b391b363b1b031 box27943_5_gram10_run0_eq (box27943_5_gram10_run32_eq)

def box27943_5_gram10 : Tree 12 := .close 46 0x321032b992a552a3a253523153212130321032b992a592b3a2635263a25363212130321032b992a692b3a253928152312130321032b992a69283a25382b152b1213032a6a253321021b0b08363b99685809385b998b391b363b1b031
private theorem box27943_5_gram10_checked : box27943_5_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_5_gram10_run (by decide +kernel)

private def box27943_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram9_right.bind (run row27943Orientation.signs 32 0xa532523153212130321032b992a552a3a263526321306320321032b992a592b3a2635263a25352b1923121306320321091b832b121b060b1b031b083603163b992a6968585938093928385b182b198b381b3))).map Grid.toRows)
private def box27943_5_gram11_run0 : Option (Grid 12) := box27943_5_gram11_run0Rows.map Grid.ofRows
private theorem box27943_5_gram11_run0_eq : (box27943_5_gram9_right.bind (run row27943Orientation.signs 32 0xa532523153212130321032b992a552a3a263526321306320321032b992a592b3a2635263a25352b1923121306320321091b832b121b060b1b031b083603163b992a6968585938093928385b182b198b381b3)) = box27943_5_gram11_run0 := by decide +kernel

private def box27943_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram11_run0.bind (run row27943Orientation.signs 9 0xa532523153212130321032b992a552a3a263))).map Grid.toRows)
private def box27943_5_gram11_run32 : Option (Grid 12) := box27943_5_gram11_run32Rows.map Grid.ofRows
private theorem box27943_5_gram11_run32_eq : (box27943_5_gram11_run0.bind (run row27943Orientation.signs 9 0xa532523153212130321032b992a552a3a263)) = box27943_5_gram11_run32 := by decide +kernel

private theorem box27943_5_gram11_run : box27943_5_gram9_right.bind (run row27943Orientation.signs 41 0xa532523153212130321032b992a552a3a263526321306320321032b992a592b3a2635263a25352b1923121306320321091b832b121b060b1b031b083603163b992a6968585938093928385b182b198b381b3) = box27943_5_gram11_run32 :=
  run_from_eq row27943Orientation.signs 32 9 0xa532523153212130321032b992a552a3a263526321306320321032b992a592b3a2635263a25352b1923121306320321091b832b121b060b1b031b083603163b992a6968585938093928385b182b198b381b3 box27943_5_gram11_run0_eq (box27943_5_gram11_run32_eq)

def box27943_5_gram11 : Tree 12 := .close 41 0xa532523153212130321032b992a552a3a263526321306320321032b992a592b3a2635263a25352b1923121306320321091b832b121b060b1b031b083603163b992a6968585938093928385b182b198b381b3
private theorem box27943_5_gram11_checked : box27943_5_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram11_run (by decide +kernel)

def box27943_5_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-135871644451701) box27943_5_gram10 box27943_5_gram11
private theorem box27943_5_gram9_checked : box27943_5_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_5_gram9_run box27943_5_gram9_left_eq box27943_5_gram9_right_eq box27943_5_gram10_checked box27943_5_gram11_checked

private def box27943_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram8_right.bind (run row27943Orientation.signs 12 0x312032a6a2535261213032a6635163b961b59685985385b1))).map Grid.toRows)
private def box27943_5_gram12_run0 : Option (Grid 12) := box27943_5_gram12_run0Rows.map Grid.ofRows
private theorem box27943_5_gram12_run0_eq : (box27943_5_gram8_right.bind (run row27943Orientation.signs 12 0x312032a6a2535261213032a6635163b961b59685985385b1)) = box27943_5_gram12_run0 := by decide +kernel

private theorem box27943_5_gram12_run : box27943_5_gram8_right.bind (run row27943Orientation.signs 12 0x312032a6a2535261213032a6635163b961b59685985385b1) = box27943_5_gram12_run0 :=
  box27943_5_gram12_run0_eq

def box27943_5_gram12 : Tree 12 := .close 12 0x312032a6a2535261213032a6635163b961b59685985385b1
private theorem box27943_5_gram12_checked : box27943_5_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram12_run (by decide +kernel)

def box27943_5_gram8 : Tree 12 := .split 0 0x0 1 11 (46815171622566) box27943_5_gram9 box27943_5_gram12
private theorem box27943_5_gram8_checked : box27943_5_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_5_gram8_run box27943_5_gram8_left_eq box27943_5_gram8_right_eq box27943_5_gram9_checked box27943_5_gram12_checked

def box27943_5_gram2 : Tree 12 := .split 0 0x0 3 11 (-159249262494504) box27943_5_gram3 box27943_5_gram8
private theorem box27943_5_gram2_checked : box27943_5_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_5_gram2_run box27943_5_gram2_left_eq box27943_5_gram2_right_eq box27943_5_gram3_checked box27943_5_gram8_checked

private def box27943_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram1_right.bind (run row27943Orientation.signs 11 0x63b963b1b36163b961b5b165968363b1b36161b598b1))).map Grid.toRows)
private def box27943_5_gram13_run0 : Option (Grid 12) := box27943_5_gram13_run0Rows.map Grid.ofRows
private theorem box27943_5_gram13_run0_eq : (box27943_5_gram1_right.bind (run row27943Orientation.signs 11 0x63b963b1b36163b961b5b165968363b1b36161b598b1)) = box27943_5_gram13_run0 := by decide +kernel

private theorem box27943_5_gram13_run : box27943_5_gram1_right.bind (run row27943Orientation.signs 11 0x63b963b1b36163b961b5b165968363b1b36161b598b1) = box27943_5_gram13_run0 :=
  box27943_5_gram13_run0_eq

def box27943_5_gram13 : Tree 12 := .close 11 0x63b963b1b36163b961b5b165968363b1b36161b598b1
private theorem box27943_5_gram13_checked : box27943_5_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram13_run (by decide +kernel)

def box27943_5_gram1 : Tree 12 := .split 1 0xb1a3 1 11 (74646789007447) box27943_5_gram2 box27943_5_gram13
private theorem box27943_5_gram1_checked : box27943_5_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_5_gram1_run box27943_5_gram1_left_eq box27943_5_gram1_right_eq box27943_5_gram2_checked box27943_5_gram13_checked

private def box27943_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_5_gram14_run0 : Option (Grid 12) := box27943_5_gram14_run0Rows.map Grid.ofRows
private theorem box27943_5_gram14_run0_eq : (box27943_5_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_5_gram14_run0 := by decide +kernel

private theorem box27943_5_gram14_run : box27943_5_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_5_gram14_run0 :=
  box27943_5_gram14_run0_eq

private def box27943_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram14_run0 0 0 1 11 (78043079191119) false).map Grid.toRows)
private def box27943_5_gram14_left : Option (Grid 12) := box27943_5_gram14_leftRows.map Grid.ofRows
private theorem box27943_5_gram14_left_eq : splitChild? row27943Orientation.signs box27943_5_gram14_run0 0 0 1 11 (78043079191119) false = box27943_5_gram14_left := by decide +kernel

private def box27943_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram14_run0 0 0 1 11 (78043079191119) true).map Grid.toRows)
private def box27943_5_gram14_right : Option (Grid 12) := box27943_5_gram14_rightRows.map Grid.ofRows
private theorem box27943_5_gram14_right_eq : splitChild? row27943Orientation.signs box27943_5_gram14_run0 0 0 1 11 (78043079191119) true = box27943_5_gram14_right := by decide +kernel

private theorem box27943_5_gram15_run : box27943_5_gram14_left.bind (run row27943Orientation.signs 0 0x0) = box27943_5_gram14_left :=
  run_from_zero row27943Orientation.signs 0 box27943_5_gram14_left

private def box27943_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram14_left 0 0 3 11 (-65738790323292) false).map Grid.toRows)
private def box27943_5_gram15_left : Option (Grid 12) := box27943_5_gram15_leftRows.map Grid.ofRows
private theorem box27943_5_gram15_left_eq : splitChild? row27943Orientation.signs box27943_5_gram14_left 0 0 3 11 (-65738790323292) false = box27943_5_gram15_left := by decide +kernel

private def box27943_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram14_left 0 0 3 11 (-65738790323292) true).map Grid.toRows)
private def box27943_5_gram15_right : Option (Grid 12) := box27943_5_gram15_rightRows.map Grid.ofRows
private theorem box27943_5_gram15_right_eq : splitChild? row27943Orientation.signs box27943_5_gram14_left 0 0 3 11 (-65738790323292) true = box27943_5_gram15_right := by decide +kernel

private theorem box27943_5_gram16_run : box27943_5_gram15_left.bind (run row27943Orientation.signs 0 0x0) = box27943_5_gram15_left :=
  run_from_zero row27943Orientation.signs 0 box27943_5_gram15_left

private def box27943_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram15_left 0 0 1 11 (48513316714402) false).map Grid.toRows)
private def box27943_5_gram16_left : Option (Grid 12) := box27943_5_gram16_leftRows.map Grid.ofRows
private theorem box27943_5_gram16_left_eq : splitChild? row27943Orientation.signs box27943_5_gram15_left 0 0 1 11 (48513316714402) false = box27943_5_gram16_left := by decide +kernel

private def box27943_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_5_gram15_left 0 0 1 11 (48513316714402) true).map Grid.toRows)
private def box27943_5_gram16_right : Option (Grid 12) := box27943_5_gram16_rightRows.map Grid.ofRows
private theorem box27943_5_gram16_right_eq : splitChild? row27943Orientation.signs box27943_5_gram15_left 0 0 1 11 (48513316714402) true = box27943_5_gram16_right := by decide +kernel

private def box27943_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram16_left.bind (run row27943Orientation.signs 15 0x32a663b56321213063203210a25352b132b160b121b061b560b2b051b031))).map Grid.toRows)
private def box27943_5_gram17_run0 : Option (Grid 12) := box27943_5_gram17_run0Rows.map Grid.ofRows
private theorem box27943_5_gram17_run0_eq : (box27943_5_gram16_left.bind (run row27943Orientation.signs 15 0x32a663b56321213063203210a25352b132b160b121b061b560b2b051b031)) = box27943_5_gram17_run0 := by decide +kernel

private theorem box27943_5_gram17_run : box27943_5_gram16_left.bind (run row27943Orientation.signs 15 0x32a663b56321213063203210a25352b132b160b121b061b560b2b051b031) = box27943_5_gram17_run0 :=
  box27943_5_gram17_run0_eq

def box27943_5_gram17 : Tree 12 := .close 15 0x32a663b56321213063203210a25352b132b160b121b061b560b2b051b031
private theorem box27943_5_gram17_checked : box27943_5_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27943_5_gram17_run (by decide +kernel)

private def box27943_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram16_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1))).map Grid.toRows)
private def box27943_5_gram18_run0 : Option (Grid 12) := box27943_5_gram18_run0Rows.map Grid.ofRows
private theorem box27943_5_gram18_run0_eq : (box27943_5_gram16_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1)) = box27943_5_gram18_run0 := by decide +kernel

private theorem box27943_5_gram18_run : box27943_5_gram16_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1) = box27943_5_gram18_run0 :=
  box27943_5_gram18_run0_eq

def box27943_5_gram18 : Tree 12 := .close 4 0x81b58593985385b1
private theorem box27943_5_gram18_checked : box27943_5_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram18_run (by decide +kernel)

def box27943_5_gram16 : Tree 12 := .split 0 0x0 1 11 (48513316714402) box27943_5_gram17 box27943_5_gram18
private theorem box27943_5_gram16_checked : box27943_5_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27943_5_gram16_run box27943_5_gram16_left_eq box27943_5_gram16_right_eq box27943_5_gram17_checked box27943_5_gram18_checked

private def box27943_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram15_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1))).map Grid.toRows)
private def box27943_5_gram19_run0 : Option (Grid 12) := box27943_5_gram19_run0Rows.map Grid.ofRows
private theorem box27943_5_gram19_run0_eq : (box27943_5_gram15_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1)) = box27943_5_gram19_run0 := by decide +kernel

private theorem box27943_5_gram19_run : box27943_5_gram15_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1) = box27943_5_gram19_run0 :=
  box27943_5_gram19_run0_eq

def box27943_5_gram19 : Tree 12 := .close 6 0x53212130321052b321b332b1
private theorem box27943_5_gram19_checked : box27943_5_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram19_run (by decide +kernel)

def box27943_5_gram15 : Tree 12 := .split 0 0x0 3 11 (-65738790323292) box27943_5_gram16 box27943_5_gram19
private theorem box27943_5_gram15_checked : box27943_5_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box27943_5_gram15_run box27943_5_gram15_left_eq box27943_5_gram15_right_eq box27943_5_gram16_checked box27943_5_gram19_checked

private def box27943_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_5_gram14_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_5_gram20_run0 : Option (Grid 12) := box27943_5_gram20_run0Rows.map Grid.ofRows
private theorem box27943_5_gram20_run0_eq : (box27943_5_gram14_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_5_gram20_run0 := by decide +kernel

private theorem box27943_5_gram20_run : box27943_5_gram14_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_5_gram20_run0 :=
  box27943_5_gram20_run0_eq

def box27943_5_gram20 : Tree 12 := .close 1 0x81b5
private theorem box27943_5_gram20_checked : box27943_5_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27943_5_gram20_run (by decide +kernel)

def box27943_5_gram14 : Tree 12 := .split 3 0x859398b3b093 1 11 (78043079191119) box27943_5_gram15 box27943_5_gram20
private theorem box27943_5_gram14_checked : box27943_5_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_5_gram14_run box27943_5_gram14_left_eq box27943_5_gram14_right_eq box27943_5_gram15_checked box27943_5_gram20_checked

def box27943_5_gram0 : Tree 12 := .split 13 0xa253321021303210213032102130321021303210213063a9a395 3 11 (-112494026408898) box27943_5_gram1 box27943_5_gram14
private theorem box27943_5_gram0_checked : box27943_5_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_5_start = true :=
  Tree.checkToFrom_split_eq box27943_5_gram0_run box27943_5_gram0_left_eq box27943_5_gram0_right_eq box27943_5_gram1_checked box27943_5_gram14_checked

def box27943_5 : CoherenceTree 12 := .box box27943_5_gram0

theorem box27943_5_checked : box27943_5.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27943_5_gram0)
    box27943_5_start_eq box27943_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

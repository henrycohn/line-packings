module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box22773_2_start : Option (Grid 12) := box22773_2_startRows.map Grid.ofRows
private theorem box22773_2_start_eq : (some (angleStart row22773Pattern row22773Cuts (204896190859312, 205265626766245))) = box22773_2_start := by decide +kernel

private def box22773_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_start.bind (run row22773Orientation.signs 23 0x8430213061203210b1752153b78153718051502121303210ba857385b175a6942153b78185716490439021303210))).map Grid.toRows)
private def box22773_2_gram0_run0 : Option (Grid 12) := box22773_2_gram0_run0Rows.map Grid.ofRows
private theorem box22773_2_gram0_run0_eq : (box22773_2_start.bind (run row22773Orientation.signs 23 0x8430213061203210b1752153b78153718051502121303210ba857385b175a6942153b78185716490439021303210)) = box22773_2_gram0_run0 := by decide +kernel

private theorem box22773_2_gram0_run : box22773_2_start.bind (run row22773Orientation.signs 23 0x8430213061203210b1752153b78153718051502121303210ba857385b175a6942153b78185716490439021303210) = box22773_2_gram0_run0 :=
  box22773_2_gram0_run0_eq

private def box22773_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_2_gram0_run0 0 0 4 8 (-109815907667072) false).map Grid.toRows)
private def box22773_2_gram0_left : Option (Grid 12) := box22773_2_gram0_leftRows.map Grid.ofRows
private theorem box22773_2_gram0_left_eq : splitChild? row22773Orientation.signs box22773_2_gram0_run0 0 0 4 8 (-109815907667072) false = box22773_2_gram0_left := by decide +kernel

private def box22773_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_2_gram0_run0 0 0 4 8 (-109815907667072) true).map Grid.toRows)
private def box22773_2_gram0_right : Option (Grid 12) := box22773_2_gram0_rightRows.map Grid.ofRows
private theorem box22773_2_gram0_right_eq : splitChild? row22773Orientation.signs box22773_2_gram0_run0 0 0 4 8 (-109815907667072) true = box22773_2_gram0_right := by decide +kernel

private def box22773_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_gram0_left.bind (run row22773Orientation.signs 29 0xb152b142b27121303210b4a842b721b571b4b26484b1b4a84287b296b974976492a384b1827121303210b4a876b4215384b13210b4a82153b481))).map Grid.toRows)
private def box22773_2_gram1_run0 : Option (Grid 12) := box22773_2_gram1_run0Rows.map Grid.ofRows
private theorem box22773_2_gram1_run0_eq : (box22773_2_gram0_left.bind (run row22773Orientation.signs 29 0xb152b142b27121303210b4a842b721b571b4b26484b1b4a84287b296b974976492a384b1827121303210b4a876b4215384b13210b4a82153b481)) = box22773_2_gram1_run0 := by decide +kernel

private theorem box22773_2_gram1_run : box22773_2_gram0_left.bind (run row22773Orientation.signs 29 0xb152b142b27121303210b4a842b721b571b4b26484b1b4a84287b296b974976492a384b1827121303210b4a876b4215384b13210b4a82153b481) = box22773_2_gram1_run0 :=
  box22773_2_gram1_run0_eq

def box22773_2_gram1 : Tree 12 := .close 29 0xb152b142b27121303210b4a842b721b571b4b26484b1b4a84287b296b974976492a384b1827121303210b4a876b4215384b13210b4a82153b481
private theorem box22773_2_gram1_checked : box22773_2_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_2_gram1_run (by decide +kernel)

private def box22773_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_gram0_right.bind (run row22773Orientation.signs 22 0xa05192a3a132b251502121303210215343a23210213032102153213032102153213032105487215321303210))).map Grid.toRows)
private def box22773_2_gram2_run0 : Option (Grid 12) := box22773_2_gram2_run0Rows.map Grid.ofRows
private theorem box22773_2_gram2_run0_eq : (box22773_2_gram0_right.bind (run row22773Orientation.signs 22 0xa05192a3a132b251502121303210215343a23210213032102153213032102153213032105487215321303210)) = box22773_2_gram2_run0 := by decide +kernel

private theorem box22773_2_gram2_run : box22773_2_gram0_right.bind (run row22773Orientation.signs 22 0xa05192a3a132b251502121303210215343a23210213032102153213032102153213032105487215321303210) = box22773_2_gram2_run0 :=
  box22773_2_gram2_run0_eq

private def box22773_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_2_gram2_run0 0 0 3 4 (113950581291020) false).map Grid.toRows)
private def box22773_2_gram2_left : Option (Grid 12) := box22773_2_gram2_leftRows.map Grid.ofRows
private theorem box22773_2_gram2_left_eq : splitChild? row22773Orientation.signs box22773_2_gram2_run0 0 0 3 4 (113950581291020) false = box22773_2_gram2_left := by decide +kernel

private def box22773_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_2_gram2_run0 0 0 3 4 (113950581291020) true).map Grid.toRows)
private def box22773_2_gram2_right : Option (Grid 12) := box22773_2_gram2_rightRows.map Grid.ofRows
private theorem box22773_2_gram2_right_eq : splitChild? row22773Orientation.signs box22773_2_gram2_run0 0 0 3 4 (113950581291020) true = box22773_2_gram2_right := by decide +kernel

private def box22773_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_gram2_left.bind (run row22773Orientation.signs 7 0xb052b296b941b4a5b47591435431))).map Grid.toRows)
private def box22773_2_gram3_run0 : Option (Grid 12) := box22773_2_gram3_run0Rows.map Grid.ofRows
private theorem box22773_2_gram3_run0_eq : (box22773_2_gram2_left.bind (run row22773Orientation.signs 7 0xb052b296b941b4a5b47591435431)) = box22773_2_gram3_run0 := by decide +kernel

private theorem box22773_2_gram3_run : box22773_2_gram2_left.bind (run row22773Orientation.signs 7 0xb052b296b941b4a5b47591435431) = box22773_2_gram3_run0 :=
  box22773_2_gram3_run0_eq

private def box22773_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_2_gram3_run0 0 0 3 4 (78475345070558) false).map Grid.toRows)
private def box22773_2_gram3_left : Option (Grid 12) := box22773_2_gram3_leftRows.map Grid.ofRows
private theorem box22773_2_gram3_left_eq : splitChild? row22773Orientation.signs box22773_2_gram3_run0 0 0 3 4 (78475345070558) false = box22773_2_gram3_left := by decide +kernel

private def box22773_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_2_gram3_run0 0 0 3 4 (78475345070558) true).map Grid.toRows)
private def box22773_2_gram3_right : Option (Grid 12) := box22773_2_gram3_rightRows.map Grid.ofRows
private theorem box22773_2_gram3_right_eq : splitChild? row22773Orientation.signs box22773_2_gram3_run0 0 0 3 4 (78475345070558) true = box22773_2_gram3_right := by decide +kernel

private def box22773_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_gram3_left.bind (run row22773Orientation.signs 8 0x40b6b4a5b05454a35043405153415431))).map Grid.toRows)
private def box22773_2_gram4_run0 : Option (Grid 12) := box22773_2_gram4_run0Rows.map Grid.ofRows
private theorem box22773_2_gram4_run0_eq : (box22773_2_gram3_left.bind (run row22773Orientation.signs 8 0x40b6b4a5b05454a35043405153415431)) = box22773_2_gram4_run0 := by decide +kernel

private theorem box22773_2_gram4_run : box22773_2_gram3_left.bind (run row22773Orientation.signs 8 0x40b6b4a5b05454a35043405153415431) = box22773_2_gram4_run0 :=
  box22773_2_gram4_run0_eq

def box22773_2_gram4 : Tree 12 := .close 8 0x40b6b4a5b05454a35043405153415431
private theorem box22773_2_gram4_checked : box22773_2_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box22773_2_gram4_run (by decide +kernel)

private def box22773_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_gram3_right.bind (run row22773Orientation.signs 10 0x312032a992a6a6b521b565b0a640b210b0644031))).map Grid.toRows)
private def box22773_2_gram5_run0 : Option (Grid 12) := box22773_2_gram5_run0Rows.map Grid.ofRows
private theorem box22773_2_gram5_run0_eq : (box22773_2_gram3_right.bind (run row22773Orientation.signs 10 0x312032a992a6a6b521b565b0a640b210b0644031)) = box22773_2_gram5_run0 := by decide +kernel

private theorem box22773_2_gram5_run : box22773_2_gram3_right.bind (run row22773Orientation.signs 10 0x312032a992a6a6b521b565b0a640b210b0644031) = box22773_2_gram5_run0 :=
  box22773_2_gram5_run0_eq

def box22773_2_gram5 : Tree 12 := .close 10 0x312032a992a6a6b521b565b0a640b210b0644031
private theorem box22773_2_gram5_checked : box22773_2_gram5.checkToFrom row22773Orientation.signs (fun _ => false) box22773_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box22773_2_gram5_run (by decide +kernel)

def box22773_2_gram3 : Tree 12 := .split 7 0xb052b296b941b4a5b47591435431 3 4 (78475345070558) box22773_2_gram4 box22773_2_gram5
private theorem box22773_2_gram3_checked : box22773_2_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box22773_2_gram3_run box22773_2_gram3_left_eq box22773_2_gram3_right_eq box22773_2_gram4_checked box22773_2_gram5_checked

private def box22773_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_gram2_right.bind (run row22773Orientation.signs 32 0x764276b142a04290924092a64296a6b5a06465a36193914363a291a261a2a12063a992a6a6b5a06465a2a640a096a6b5a0424031a6906490654042a3a04343a242314031))).map Grid.toRows)
private def box22773_2_gram6_run0 : Option (Grid 12) := box22773_2_gram6_run0Rows.map Grid.ofRows
private theorem box22773_2_gram6_run0_eq : (box22773_2_gram2_right.bind (run row22773Orientation.signs 32 0x764276b142a04290924092a64296a6b5a06465a36193914363a291a261a2a12063a992a6a6b5a06465a2a640a096a6b5a0424031a6906490654042a3a04343a242314031)) = box22773_2_gram6_run0 := by decide +kernel

private def box22773_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_2_gram6_run0.bind (run row22773Orientation.signs 2 0x764276b1))).map Grid.toRows)
private def box22773_2_gram6_run32 : Option (Grid 12) := box22773_2_gram6_run32Rows.map Grid.ofRows
private theorem box22773_2_gram6_run32_eq : (box22773_2_gram6_run0.bind (run row22773Orientation.signs 2 0x764276b1)) = box22773_2_gram6_run32 := by decide +kernel

private theorem box22773_2_gram6_run : box22773_2_gram2_right.bind (run row22773Orientation.signs 34 0x764276b142a04290924092a64296a6b5a06465a36193914363a291a261a2a12063a992a6a6b5a06465a2a640a096a6b5a0424031a6906490654042a3a04343a242314031) = box22773_2_gram6_run32 :=
  run_from_eq row22773Orientation.signs 32 2 0x764276b142a04290924092a64296a6b5a06465a36193914363a291a261a2a12063a992a6a6b5a06465a2a640a096a6b5a0424031a6906490654042a3a04343a242314031 box22773_2_gram6_run0_eq (box22773_2_gram6_run32_eq)

def box22773_2_gram6 : Tree 12 := .close 34 0x764276b142a04290924092a64296a6b5a06465a36193914363a291a261a2a12063a992a6a6b5a06465a2a640a096a6b5a0424031a6906490654042a3a04343a242314031
private theorem box22773_2_gram6_checked : box22773_2_gram6.checkToFrom row22773Orientation.signs (fun _ => false) box22773_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box22773_2_gram6_run (by decide +kernel)

def box22773_2_gram2 : Tree 12 := .split 22 0xa05192a3a132b251502121303210215343a23210213032102153213032102153213032105487215321303210 3 4 (113950581291020) box22773_2_gram3 box22773_2_gram6
private theorem box22773_2_gram2_checked : box22773_2_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_2_gram2_run box22773_2_gram2_left_eq box22773_2_gram2_right_eq box22773_2_gram3_checked box22773_2_gram6_checked

def box22773_2_gram0 : Tree 12 := .split 23 0x8430213061203210b1752153b78153718051502121303210ba857385b175a6942153b78185716490439021303210 4 8 (-109815907667072) box22773_2_gram1 box22773_2_gram2
private theorem box22773_2_gram0_checked : box22773_2_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_2_start = true :=
  Tree.checkToFrom_split_eq box22773_2_gram0_run box22773_2_gram0_left_eq box22773_2_gram0_right_eq box22773_2_gram1_checked box22773_2_gram2_checked

def box22773_2 : CoherenceTree 12 := .box box22773_2_gram0

theorem box22773_2_checked : box22773_2.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box22773_2_gram0)
    box22773_2_start_eq box22773_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

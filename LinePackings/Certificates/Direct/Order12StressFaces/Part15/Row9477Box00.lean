module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9477 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9477_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9477Pattern row9477Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box9477_0_start : Option (Grid 12) := box9477_0_startRows.map Grid.ofRows
private theorem box9477_0_start_eq : (some (angleStart row9477Pattern row9477Cuts (203787883138514, 205265626766245))) = box9477_0_start := by decide +kernel

private theorem box9477_0_gram0_run : box9477_0_start.bind (run row9477Orientation.signs 0 0x0) = box9477_0_start :=
  run_from_zero row9477Orientation.signs 0 box9477_0_start

private def box9477_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_0_start 0 0 4 7 (-111874855692866) false).map Grid.toRows)
private def box9477_0_gram0_left : Option (Grid 12) := box9477_0_gram0_leftRows.map Grid.ofRows
private theorem box9477_0_gram0_left_eq : splitChild? row9477Orientation.signs box9477_0_start 0 0 4 7 (-111874855692866) false = box9477_0_gram0_left := by decide +kernel

private def box9477_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_0_start 0 0 4 7 (-111874855692866) true).map Grid.toRows)
private def box9477_0_gram0_right : Option (Grid 12) := box9477_0_gram0_rightRows.map Grid.ofRows
private theorem box9477_0_gram0_right_eq : splitChild? row9477Orientation.signs box9477_0_start 0 0 4 7 (-111874855692866) true = box9477_0_gram0_right := by decide +kernel

private def box9477_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_0_gram0_left.bind (run row9477Orientation.signs 8 0x40314380403143802140321043714031))).map Grid.toRows)
private def box9477_0_gram1_run0 : Option (Grid 12) := box9477_0_gram1_run0Rows.map Grid.ofRows
private theorem box9477_0_gram1_run0_eq : (box9477_0_gram0_left.bind (run row9477Orientation.signs 8 0x40314380403143802140321043714031)) = box9477_0_gram1_run0 := by decide +kernel

private theorem box9477_0_gram1_run : box9477_0_gram0_left.bind (run row9477Orientation.signs 8 0x40314380403143802140321043714031) = box9477_0_gram1_run0 :=
  box9477_0_gram1_run0_eq

private def box9477_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_0_gram1_run0 0 0 3 4 (87780147205239) false).map Grid.toRows)
private def box9477_0_gram1_left : Option (Grid 12) := box9477_0_gram1_leftRows.map Grid.ofRows
private theorem box9477_0_gram1_left_eq : splitChild? row9477Orientation.signs box9477_0_gram1_run0 0 0 3 4 (87780147205239) false = box9477_0_gram1_left := by decide +kernel

private def box9477_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_0_gram1_run0 0 0 3 4 (87780147205239) true).map Grid.toRows)
private def box9477_0_gram1_right : Option (Grid 12) := box9477_0_gram1_rightRows.map Grid.ofRows
private theorem box9477_0_gram1_right_eq : splitChild? row9477Orientation.signs box9477_0_gram1_run0 0 0 3 4 (87780147205239) true = box9477_0_gram1_right := by decide +kernel

private def box9477_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_0_gram1_left.bind (run row9477Orientation.signs 25 0x421040b821b6b184b062b432b1326032b2612130321021b6b184b243b43243802130321021b6b1844083b2438143b4323240))).map Grid.toRows)
private def box9477_0_gram2_run0 : Option (Grid 12) := box9477_0_gram2_run0Rows.map Grid.ofRows
private theorem box9477_0_gram2_run0_eq : (box9477_0_gram1_left.bind (run row9477Orientation.signs 25 0x421040b821b6b184b062b432b1326032b2612130321021b6b184b243b43243802130321021b6b1844083b2438143b4323240)) = box9477_0_gram2_run0 := by decide +kernel

private theorem box9477_0_gram2_run : box9477_0_gram1_left.bind (run row9477Orientation.signs 25 0x421040b821b6b184b062b432b1326032b2612130321021b6b184b243b43243802130321021b6b1844083b2438143b4323240) = box9477_0_gram2_run0 :=
  box9477_0_gram2_run0_eq

def box9477_0_gram2 : Tree 12 := .close 25 0x421040b821b6b184b062b432b1326032b2612130321021b6b184b243b43243802130321021b6b1844083b2438143b4323240
private theorem box9477_0_gram2_checked : box9477_0_gram2.checkToFrom row9477Orientation.signs (fun _ => false) box9477_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box9477_0_gram2_run (by decide +kernel)

private def box9477_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_0_gram1_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031))).map Grid.toRows)
private def box9477_0_gram3_run0 : Option (Grid 12) := box9477_0_gram3_run0Rows.map Grid.ofRows
private theorem box9477_0_gram3_run0_eq : (box9477_0_gram1_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031)) = box9477_0_gram3_run0 := by decide +kernel

private theorem box9477_0_gram3_run : box9477_0_gram1_right.bind (run row9477Orientation.signs 8 0x312032b6b24321436342324043104031) = box9477_0_gram3_run0 :=
  box9477_0_gram3_run0_eq

def box9477_0_gram3 : Tree 12 := .close 8 0x312032b6b24321436342324043104031
private theorem box9477_0_gram3_checked : box9477_0_gram3.checkToFrom row9477Orientation.signs (fun _ => false) box9477_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box9477_0_gram3_run (by decide +kernel)

def box9477_0_gram1 : Tree 12 := .split 8 0x40314380403143802140321043714031 3 4 (87780147205239) box9477_0_gram2 box9477_0_gram3
private theorem box9477_0_gram1_checked : box9477_0_gram1.checkToFrom row9477Orientation.signs (fun _ => false) box9477_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box9477_0_gram1_run box9477_0_gram1_left_eq box9477_0_gram1_right_eq box9477_0_gram2_checked box9477_0_gram3_checked

private def box9477_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_0_gram0_right.bind (run row9477Orientation.signs 17 0x40314380431032104031438021404310403143804310403143804310403143804031))).map Grid.toRows)
private def box9477_0_gram4_run0 : Option (Grid 12) := box9477_0_gram4_run0Rows.map Grid.ofRows
private theorem box9477_0_gram4_run0_eq : (box9477_0_gram0_right.bind (run row9477Orientation.signs 17 0x40314380431032104031438021404310403143804310403143804310403143804031)) = box9477_0_gram4_run0 := by decide +kernel

private theorem box9477_0_gram4_run : box9477_0_gram0_right.bind (run row9477Orientation.signs 17 0x40314380431032104031438021404310403143804310403143804310403143804031) = box9477_0_gram4_run0 :=
  box9477_0_gram4_run0_eq

private def box9477_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_0_gram4_run0 0 0 3 4 (96851562401484) false).map Grid.toRows)
private def box9477_0_gram4_left : Option (Grid 12) := box9477_0_gram4_leftRows.map Grid.ofRows
private theorem box9477_0_gram4_left_eq : splitChild? row9477Orientation.signs box9477_0_gram4_run0 0 0 3 4 (96851562401484) false = box9477_0_gram4_left := by decide +kernel

private def box9477_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9477Orientation.signs box9477_0_gram4_run0 0 0 3 4 (96851562401484) true).map Grid.toRows)
private def box9477_0_gram4_right : Option (Grid 12) := box9477_0_gram4_rightRows.map Grid.ofRows
private theorem box9477_0_gram4_right_eq : splitChild? row9477Orientation.signs box9477_0_gram4_run0 0 0 3 4 (96851562401484) true = box9477_0_gram4_right := by decide +kernel

private def box9477_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_0_gram4_left.bind (run row9477Orientation.signs 28 0x327672b363b2b26172612130321021b6b1847264b243b43243802130321021b6b184b2438143b4324031438032402130b243403143803240))).map Grid.toRows)
private def box9477_0_gram5_run0 : Option (Grid 12) := box9477_0_gram5_run0Rows.map Grid.ofRows
private theorem box9477_0_gram5_run0_eq : (box9477_0_gram4_left.bind (run row9477Orientation.signs 28 0x327672b363b2b26172612130321021b6b1847264b243b43243802130321021b6b184b2438143b4324031438032402130b243403143803240)) = box9477_0_gram5_run0 := by decide +kernel

private theorem box9477_0_gram5_run : box9477_0_gram4_left.bind (run row9477Orientation.signs 28 0x327672b363b2b26172612130321021b6b1847264b243b43243802130321021b6b184b2438143b4324031438032402130b243403143803240) = box9477_0_gram5_run0 :=
  box9477_0_gram5_run0_eq

def box9477_0_gram5 : Tree 12 := .close 28 0x327672b363b2b26172612130321021b6b1847264b243b43243802130321021b6b184b2438143b4324031438032402130b243403143803240
private theorem box9477_0_gram5_checked : box9477_0_gram5.checkToFrom row9477Orientation.signs (fun _ => false) box9477_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box9477_0_gram5_run (by decide +kernel)

private def box9477_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9477_0_gram4_right.bind (run row9477Orientation.signs 7 0x62b3b263b2436342324043104031))).map Grid.toRows)
private def box9477_0_gram6_run0 : Option (Grid 12) := box9477_0_gram6_run0Rows.map Grid.ofRows
private theorem box9477_0_gram6_run0_eq : (box9477_0_gram4_right.bind (run row9477Orientation.signs 7 0x62b3b263b2436342324043104031)) = box9477_0_gram6_run0 := by decide +kernel

private theorem box9477_0_gram6_run : box9477_0_gram4_right.bind (run row9477Orientation.signs 7 0x62b3b263b2436342324043104031) = box9477_0_gram6_run0 :=
  box9477_0_gram6_run0_eq

def box9477_0_gram6 : Tree 12 := .close 7 0x62b3b263b2436342324043104031
private theorem box9477_0_gram6_checked : box9477_0_gram6.checkToFrom row9477Orientation.signs (fun _ => false) box9477_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box9477_0_gram6_run (by decide +kernel)

def box9477_0_gram4 : Tree 12 := .split 17 0x40314380431032104031438021404310403143804310403143804310403143804031 3 4 (96851562401484) box9477_0_gram5 box9477_0_gram6
private theorem box9477_0_gram4_checked : box9477_0_gram4.checkToFrom row9477Orientation.signs (fun _ => false) box9477_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box9477_0_gram4_run box9477_0_gram4_left_eq box9477_0_gram4_right_eq box9477_0_gram5_checked box9477_0_gram6_checked

def box9477_0_gram0 : Tree 12 := .split 0 0x0 4 7 (-111874855692866) box9477_0_gram1 box9477_0_gram4
private theorem box9477_0_gram0_checked : box9477_0_gram0.checkToFrom row9477Orientation.signs (fun _ => false) box9477_0_start = true :=
  Tree.checkToFrom_split_eq box9477_0_gram0_run box9477_0_gram0_left_eq box9477_0_gram0_right_eq box9477_0_gram1_checked box9477_0_gram4_checked

def box9477_0 : CoherenceTree 12 := .box box9477_0_gram0

theorem box9477_0_checked : box9477_0.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9477Pattern) (s := row9477Orientation.signs) (cuts := row9477Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box9477_0_gram0)
    box9477_0_start_eq box9477_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27784_0_start : Option (Grid 12) := box27784_0_startRows.map Grid.ofRows
private theorem box27784_0_start_eq : (some (angleStart row27784Pattern row27784Cuts (203787883138514, 204157319045446))) = box27784_0_start := by decide +kernel

private def box27784_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_start.bind (run row27784Orientation.signs 8 0x435154a1b27661a571a4a18476b2a187))).map Grid.toRows)
private def box27784_0_gram0_run0 : Option (Grid 12) := box27784_0_gram0_run0Rows.map Grid.ofRows
private theorem box27784_0_gram0_run0_eq : (box27784_0_start.bind (run row27784Orientation.signs 8 0x435154a1b27661a571a4a18476b2a187)) = box27784_0_gram0_run0 := by decide +kernel

private theorem box27784_0_gram0_run : box27784_0_start.bind (run row27784Orientation.signs 8 0x435154a1b27661a571a4a18476b2a187) = box27784_0_gram0_run0 :=
  box27784_0_gram0_run0_eq

private def box27784_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_0_gram0_run0 0 0 3 4 (114245282712072) false).map Grid.toRows)
private def box27784_0_gram0_left : Option (Grid 12) := box27784_0_gram0_leftRows.map Grid.ofRows
private theorem box27784_0_gram0_left_eq : splitChild? row27784Orientation.signs box27784_0_gram0_run0 0 0 3 4 (114245282712072) false = box27784_0_gram0_left := by decide +kernel

private def box27784_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_0_gram0_run0 0 0 3 4 (114245282712072) true).map Grid.toRows)
private def box27784_0_gram0_right : Option (Grid 12) := box27784_0_gram0_rightRows.map Grid.ofRows
private theorem box27784_0_gram0_right_eq : splitChild? row27784Orientation.signs box27784_0_gram0_run0 0 0 3 4 (114245282712072) true = box27784_0_gram0_right := by decide +kernel

private def box27784_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_gram0_left.bind (run row27784Orientation.signs 17 0xb175b481b57180a4b193a043b072a05170515031b375738491435043534154314031))).map Grid.toRows)
private def box27784_0_gram1_run0 : Option (Grid 12) := box27784_0_gram1_run0Rows.map Grid.ofRows
private theorem box27784_0_gram1_run0_eq : (box27784_0_gram0_left.bind (run row27784Orientation.signs 17 0xb175b481b57180a4b193a043b072a05170515031b375738491435043534154314031)) = box27784_0_gram1_run0 := by decide +kernel

private theorem box27784_0_gram1_run : box27784_0_gram0_left.bind (run row27784Orientation.signs 17 0xb175b481b57180a4b193a043b072a05170515031b375738491435043534154314031) = box27784_0_gram1_run0 :=
  box27784_0_gram1_run0_eq

private def box27784_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_0_gram1_run0 0 0 3 4 (80849261375749) false).map Grid.toRows)
private def box27784_0_gram1_left : Option (Grid 12) := box27784_0_gram1_leftRows.map Grid.ofRows
private theorem box27784_0_gram1_left_eq : splitChild? row27784Orientation.signs box27784_0_gram1_run0 0 0 3 4 (80849261375749) false = box27784_0_gram1_left := by decide +kernel

private def box27784_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_0_gram1_run0 0 0 3 4 (80849261375749) true).map Grid.toRows)
private def box27784_0_gram1_right : Option (Grid 12) := box27784_0_gram1_rightRows.map Grid.ofRows
private theorem box27784_0_gram1_right_eq : splitChild? row27784Orientation.signs box27784_0_gram1_run0 0 0 3 4 (80849261375749) true = box27784_0_gram1_right := by decide +kernel

private def box27784_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_gram1_left.bind (run row27784Orientation.signs 6 0x50a4a08454a3408380435431))).map Grid.toRows)
private def box27784_0_gram2_run0 : Option (Grid 12) := box27784_0_gram2_run0Rows.map Grid.ofRows
private theorem box27784_0_gram2_run0_eq : (box27784_0_gram1_left.bind (run row27784Orientation.signs 6 0x50a4a08454a3408380435431)) = box27784_0_gram2_run0 := by decide +kernel

private theorem box27784_0_gram2_run : box27784_0_gram1_left.bind (run row27784Orientation.signs 6 0x50a4a08454a3408380435431) = box27784_0_gram2_run0 :=
  box27784_0_gram2_run0_eq

def box27784_0_gram2 : Tree 12 := .close 6 0x50a4a08454a3408380435431
private theorem box27784_0_gram2_checked : box27784_0_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_0_gram2_run (by decide +kernel)

private def box27784_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_gram1_right.bind (run row27784Orientation.signs 25 0x21b6617575a471a4b184a18454a38193b28182717621b490218082709840813080a470a4a384a084b193b083914380434031))).map Grid.toRows)
private def box27784_0_gram3_run0 : Option (Grid 12) := box27784_0_gram3_run0Rows.map Grid.ofRows
private theorem box27784_0_gram3_run0_eq : (box27784_0_gram1_right.bind (run row27784Orientation.signs 25 0x21b6617575a471a4b184a18454a38193b28182717621b490218082709840813080a470a4a384a084b193b083914380434031)) = box27784_0_gram3_run0 := by decide +kernel

private theorem box27784_0_gram3_run : box27784_0_gram1_right.bind (run row27784Orientation.signs 25 0x21b6617575a471a4b184a18454a38193b28182717621b490218082709840813080a470a4a384a084b193b083914380434031) = box27784_0_gram3_run0 :=
  box27784_0_gram3_run0_eq

def box27784_0_gram3 : Tree 12 := .close 25 0x21b6617575a471a4b184a18454a38193b28182717621b490218082709840813080a470a4a384a084b193b083914380434031
private theorem box27784_0_gram3_checked : box27784_0_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_0_gram3_run (by decide +kernel)

def box27784_0_gram1 : Tree 12 := .split 17 0xb175b481b57180a4b193a043b072a05170515031b375738491435043534154314031 3 4 (80849261375749) box27784_0_gram2 box27784_0_gram3
private theorem box27784_0_gram1_checked : box27784_0_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_0_gram1_run box27784_0_gram1_left_eq box27784_0_gram1_right_eq box27784_0_gram2_checked box27784_0_gram3_checked

private def box27784_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_gram0_right.bind (run row27784Orientation.signs 6 0xb175b573b173b3847384a341))).map Grid.toRows)
private def box27784_0_gram4_run0 : Option (Grid 12) := box27784_0_gram4_run0Rows.map Grid.ofRows
private theorem box27784_0_gram4_run0_eq : (box27784_0_gram0_right.bind (run row27784Orientation.signs 6 0xb175b573b173b3847384a341)) = box27784_0_gram4_run0 := by decide +kernel

private theorem box27784_0_gram4_run : box27784_0_gram0_right.bind (run row27784Orientation.signs 6 0xb175b573b173b3847384a341) = box27784_0_gram4_run0 :=
  box27784_0_gram4_run0_eq

private def box27784_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_0_gram4_run0 0 0 3 4 (147641304048395) false).map Grid.toRows)
private def box27784_0_gram4_left : Option (Grid 12) := box27784_0_gram4_leftRows.map Grid.ofRows
private theorem box27784_0_gram4_left_eq : splitChild? row27784Orientation.signs box27784_0_gram4_run0 0 0 3 4 (147641304048395) false = box27784_0_gram4_left := by decide +kernel

private def box27784_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_0_gram4_run0 0 0 3 4 (147641304048395) true).map Grid.toRows)
private def box27784_0_gram4_right : Option (Grid 12) := box27784_0_gram4_rightRows.map Grid.ofRows
private theorem box27784_0_gram4_right_eq : splitChild? row27784Orientation.signs box27784_0_gram4_run0 0 0 3 4 (147641304048395) true = box27784_0_gram4_right := by decide +kernel

private def box27784_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_gram4_left.bind (run row27784Orientation.signs 32 0x715275322130321021b752b6b18452a3b271b4902130321021b7b265b07252b6b265b571b271213052b652a3b193b57132a0914070a4a084b193b0839143a0438043a0414031))).map Grid.toRows)
private def box27784_0_gram5_run0 : Option (Grid 12) := box27784_0_gram5_run0Rows.map Grid.ofRows
private theorem box27784_0_gram5_run0_eq : (box27784_0_gram4_left.bind (run row27784Orientation.signs 32 0x715275322130321021b752b6b18452a3b271b4902130321021b7b265b07252b6b265b571b271213052b652a3b193b57132a0914070a4a084b193b0839143a0438043a0414031)) = box27784_0_gram5_run0 := by decide +kernel

private def box27784_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_gram5_run0.bind (run row27784Orientation.signs 3 0x715275322130))).map Grid.toRows)
private def box27784_0_gram5_run32 : Option (Grid 12) := box27784_0_gram5_run32Rows.map Grid.ofRows
private theorem box27784_0_gram5_run32_eq : (box27784_0_gram5_run0.bind (run row27784Orientation.signs 3 0x715275322130)) = box27784_0_gram5_run32 := by decide +kernel

private theorem box27784_0_gram5_run : box27784_0_gram4_left.bind (run row27784Orientation.signs 35 0x715275322130321021b752b6b18452a3b271b4902130321021b7b265b07252b6b265b571b271213052b652a3b193b57132a0914070a4a084b193b0839143a0438043a0414031) = box27784_0_gram5_run32 :=
  run_from_eq row27784Orientation.signs 32 3 0x715275322130321021b752b6b18452a3b271b4902130321021b7b265b07252b6b265b571b271213052b652a3b193b57132a0914070a4a084b193b0839143a0438043a0414031 box27784_0_gram5_run0_eq (box27784_0_gram5_run32_eq)

def box27784_0_gram5 : Tree 12 := .close 35 0x715275322130321021b752b6b18452a3b271b4902130321021b7b265b07252b6b265b571b271213052b652a3b193b57132a0914070a4a084b193b0839143a0438043a0414031
private theorem box27784_0_gram5_checked : box27784_0_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27784_0_gram5_run (by decide +kernel)

private def box27784_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_0_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_0_gram6_run0 : Option (Grid 12) := box27784_0_gram6_run0Rows.map Grid.ofRows
private theorem box27784_0_gram6_run0_eq : (box27784_0_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_0_gram6_run0 := by decide +kernel

private theorem box27784_0_gram6_run : box27784_0_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_0_gram6_run0 :=
  box27784_0_gram6_run0_eq

def box27784_0_gram6 : Tree 12 := .close 1 0x8043
private theorem box27784_0_gram6_checked : box27784_0_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_0_gram6_run (by decide +kernel)

def box27784_0_gram4 : Tree 12 := .split 6 0xb175b573b173b3847384a341 3 4 (147641304048395) box27784_0_gram5 box27784_0_gram6
private theorem box27784_0_gram4_checked : box27784_0_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_0_gram4_run box27784_0_gram4_left_eq box27784_0_gram4_right_eq box27784_0_gram5_checked box27784_0_gram6_checked

def box27784_0_gram0 : Tree 12 := .split 8 0x435154a1b27661a571a4a18476b2a187 3 4 (114245282712072) box27784_0_gram1 box27784_0_gram4
private theorem box27784_0_gram0_checked : box27784_0_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_0_start = true :=
  Tree.checkToFrom_split_eq box27784_0_gram0_run box27784_0_gram0_left_eq box27784_0_gram0_right_eq box27784_0_gram1_checked box27784_0_gram4_checked

def box27784_0 : CoherenceTree 12 := .box box27784_0_gram0

theorem box27784_0_checked : box27784_0.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27784_0_gram0)
    box27784_0_start_eq box27784_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

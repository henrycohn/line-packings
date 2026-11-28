module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box27958_2_start : Option (Grid 12) := box27958_2_startRows.map Grid.ofRows
private theorem box27958_2_start_eq : (some (angleStart row27958Pattern row27958Cuts (206004498580110, 206743370393976))) = box27958_2_start := by decide +kernel

private def box27958_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_2_start.bind (run row27958Orientation.signs 7 0x32102150b7859583738185718541))).map Grid.toRows)
private def box27958_2_gram0_run0 : Option (Grid 12) := box27958_2_gram0_run0Rows.map Grid.ofRows
private theorem box27958_2_gram0_run0_eq : (box27958_2_start.bind (run row27958Orientation.signs 7 0x32102150b7859583738185718541)) = box27958_2_gram0_run0 := by decide +kernel

private theorem box27958_2_gram0_run : box27958_2_start.bind (run row27958Orientation.signs 7 0x32102150b7859583738185718541) = box27958_2_gram0_run0 :=
  box27958_2_gram0_run0_eq

private def box27958_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_2_gram0_run0 0 0 3 7 (105361675876796) false).map Grid.toRows)
private def box27958_2_gram0_left : Option (Grid 12) := box27958_2_gram0_leftRows.map Grid.ofRows
private theorem box27958_2_gram0_left_eq : splitChild? row27958Orientation.signs box27958_2_gram0_run0 0 0 3 7 (105361675876796) false = box27958_2_gram0_left := by decide +kernel

private def box27958_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_2_gram0_run0 0 0 3 7 (105361675876796) true).map Grid.toRows)
private def box27958_2_gram0_right : Option (Grid 12) := box27958_2_gram0_rightRows.map Grid.ofRows
private theorem box27958_2_gram0_right_eq : splitChild? row27958Orientation.signs box27958_2_gram0_run0 0 0 3 7 (105361675876796) true = box27958_2_gram0_right := by decide +kernel

private def box27958_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_2_gram0_left.bind (run row27958Orientation.signs 2 0x73b8b753))).map Grid.toRows)
private def box27958_2_gram1_run0 : Option (Grid 12) := box27958_2_gram1_run0Rows.map Grid.ofRows
private theorem box27958_2_gram1_run0_eq : (box27958_2_gram0_left.bind (run row27958Orientation.signs 2 0x73b8b753)) = box27958_2_gram1_run0 := by decide +kernel

private theorem box27958_2_gram1_run : box27958_2_gram0_left.bind (run row27958Orientation.signs 2 0x73b8b753) = box27958_2_gram1_run0 :=
  box27958_2_gram1_run0_eq

private def box27958_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_2_gram1_run0 0 0 3 7 (67810523192157) false).map Grid.toRows)
private def box27958_2_gram1_left : Option (Grid 12) := box27958_2_gram1_leftRows.map Grid.ofRows
private theorem box27958_2_gram1_left_eq : splitChild? row27958Orientation.signs box27958_2_gram1_run0 0 0 3 7 (67810523192157) false = box27958_2_gram1_left := by decide +kernel

private def box27958_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_2_gram1_run0 0 0 3 7 (67810523192157) true).map Grid.toRows)
private def box27958_2_gram1_right : Option (Grid 12) := box27958_2_gram1_rightRows.map Grid.ofRows
private theorem box27958_2_gram1_right_eq : splitChild? row27958Orientation.signs box27958_2_gram1_run0 0 0 3 7 (67810523192157) true = box27958_2_gram1_right := by decide +kernel

private def box27958_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_2_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371))).map Grid.toRows)
private def box27958_2_gram2_run0 : Option (Grid 12) := box27958_2_gram2_run0Rows.map Grid.ofRows
private theorem box27958_2_gram2_run0_eq : (box27958_2_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371)) = box27958_2_gram2_run0 := by decide +kernel

private theorem box27958_2_gram2_run : box27958_2_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371) = box27958_2_gram2_run0 :=
  box27958_2_gram2_run0_eq

def box27958_2_gram2 : Tree 12 := .close 3 0xb783b7535371
private theorem box27958_2_gram2_checked : box27958_2_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_2_gram2_run (by decide +kernel)

private def box27958_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_2_gram1_right.bind (run row27958Orientation.signs 24 0x52a9a2b6ba53b253a253a352927152715341213032a5a395957391734371327095b8437597839283b973827353717031))).map Grid.toRows)
private def box27958_2_gram3_run0 : Option (Grid 12) := box27958_2_gram3_run0Rows.map Grid.ofRows
private theorem box27958_2_gram3_run0_eq : (box27958_2_gram1_right.bind (run row27958Orientation.signs 24 0x52a9a2b6ba53b253a253a352927152715341213032a5a395957391734371327095b8437597839283b973827353717031)) = box27958_2_gram3_run0 := by decide +kernel

private theorem box27958_2_gram3_run : box27958_2_gram1_right.bind (run row27958Orientation.signs 24 0x52a9a2b6ba53b253a253a352927152715341213032a5a395957391734371327095b8437597839283b973827353717031) = box27958_2_gram3_run0 :=
  box27958_2_gram3_run0_eq

def box27958_2_gram3 : Tree 12 := .close 24 0x52a9a2b6ba53b253a253a352927152715341213032a5a395957391734371327095b8437597839283b973827353717031
private theorem box27958_2_gram3_checked : box27958_2_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27958_2_gram3_run (by decide +kernel)

def box27958_2_gram1 : Tree 12 := .split 2 0x73b8b753 3 7 (67810523192157) box27958_2_gram2 box27958_2_gram3
private theorem box27958_2_gram1_checked : box27958_2_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_2_gram1_run box27958_2_gram1_left_eq box27958_2_gram1_right_eq box27958_2_gram2_checked box27958_2_gram3_checked

private def box27958_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_2_gram0_right.bind (run row27958Orientation.signs 32 0xa174a154a793a593a19395739173975395a2a352a742527173215321954021303210a398a2b6a284a89397839283ba53b253a253a352827152714271732153215021948021303210a398a2b6a893ba53b253a2538043a3525271532121303210527142512130321021738073437132717031))).map Grid.toRows)
private def box27958_2_gram4_run0 : Option (Grid 12) := box27958_2_gram4_run0Rows.map Grid.ofRows
private theorem box27958_2_gram4_run0_eq : (box27958_2_gram0_right.bind (run row27958Orientation.signs 32 0xa174a154a793a593a19395739173975395a2a352a742527173215321954021303210a398a2b6a284a89397839283ba53b253a253a352827152714271732153215021948021303210a398a2b6a893ba53b253a2538043a3525271532121303210527142512130321021738073437132717031)) = box27958_2_gram4_run0 := by decide +kernel

private def box27958_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_2_gram4_run0.bind (run row27958Orientation.signs 25 0xa174a154a793a593a19395739173975395a2a352a742527173215321954021303210a398a2b6a284a89397839283ba53b253))).map Grid.toRows)
private def box27958_2_gram4_run32 : Option (Grid 12) := box27958_2_gram4_run32Rows.map Grid.ofRows
private theorem box27958_2_gram4_run32_eq : (box27958_2_gram4_run0.bind (run row27958Orientation.signs 25 0xa174a154a793a593a19395739173975395a2a352a742527173215321954021303210a398a2b6a284a89397839283ba53b253)) = box27958_2_gram4_run32 := by decide +kernel

private theorem box27958_2_gram4_run : box27958_2_gram0_right.bind (run row27958Orientation.signs 57 0xa174a154a793a593a19395739173975395a2a352a742527173215321954021303210a398a2b6a284a89397839283ba53b253a253a352827152714271732153215021948021303210a398a2b6a893ba53b253a2538043a3525271532121303210527142512130321021738073437132717031) = box27958_2_gram4_run32 :=
  run_from_eq row27958Orientation.signs 32 25 0xa174a154a793a593a19395739173975395a2a352a742527173215321954021303210a398a2b6a284a89397839283ba53b253a253a352827152714271732153215021948021303210a398a2b6a893ba53b253a2538043a3525271532121303210527142512130321021738073437132717031 box27958_2_gram4_run0_eq (box27958_2_gram4_run32_eq)

def box27958_2_gram4 : Tree 12 := .close 57 0xa174a154a793a593a19395739173975395a2a352a742527173215321954021303210a398a2b6a284a89397839283ba53b253a253a352827152714271732153215021948021303210a398a2b6a893ba53b253a2538043a3525271532121303210527142512130321021738073437132717031
private theorem box27958_2_gram4_checked : box27958_2_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_2_gram4_run (by decide +kernel)

def box27958_2_gram0 : Tree 12 := .split 7 0x32102150b7859583738185718541 3 7 (105361675876796) box27958_2_gram1 box27958_2_gram4
private theorem box27958_2_gram0_checked : box27958_2_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_2_start = true :=
  Tree.checkToFrom_split_eq box27958_2_gram0_run box27958_2_gram0_left_eq box27958_2_gram0_right_eq box27958_2_gram1_checked box27958_2_gram4_checked

def box27958_2 : CoherenceTree 12 := .box box27958_2_gram0

theorem box27958_2_checked : box27958_2.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box27958_2_gram0)
    box27958_2_start_eq box27958_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

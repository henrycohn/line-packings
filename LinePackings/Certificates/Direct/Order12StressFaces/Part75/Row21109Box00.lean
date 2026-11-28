module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21109_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box21109_0_start : Option (Grid 12) := box21109_0_startRows.map Grid.ofRows
private theorem box21109_0_start_eq : (some (angleStart row21109Pattern row21109Cuts (203787883138514, 205265626766245))) = box21109_0_start := by decide +kernel

private def box21109_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_0_start.bind (run row21109Orientation.signs 32 0x92532153805184302130321073958493b0835083957398532153805121303210508321538051502121303210b3957395738595a32153904332606340213063103210))).map Grid.toRows)
private def box21109_0_gram0_run0 : Option (Grid 12) := box21109_0_gram0_run0Rows.map Grid.ofRows
private theorem box21109_0_gram0_run0_eq : (box21109_0_start.bind (run row21109Orientation.signs 32 0x92532153805184302130321073958493b0835083957398532153805121303210508321538051502121303210b3957395738595a32153904332606340213063103210)) = box21109_0_gram0_run0 := by decide +kernel

private def box21109_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_0_gram0_run0.bind (run row21109Orientation.signs 1 0x9253))).map Grid.toRows)
private def box21109_0_gram0_run32 : Option (Grid 12) := box21109_0_gram0_run32Rows.map Grid.ofRows
private theorem box21109_0_gram0_run32_eq : (box21109_0_gram0_run0.bind (run row21109Orientation.signs 1 0x9253)) = box21109_0_gram0_run32 := by decide +kernel

private theorem box21109_0_gram0_run : box21109_0_start.bind (run row21109Orientation.signs 33 0x92532153805184302130321073958493b0835083957398532153805121303210508321538051502121303210b3957395738595a32153904332606340213063103210) = box21109_0_gram0_run32 :=
  run_from_eq row21109Orientation.signs 32 1 0x92532153805184302130321073958493b0835083957398532153805121303210508321538051502121303210b3957395738595a32153904332606340213063103210 box21109_0_gram0_run0_eq (box21109_0_gram0_run32_eq)

private def box21109_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_0_gram0_run32 0 0 0 7 (115445407882193) false).map Grid.toRows)
private def box21109_0_gram0_left : Option (Grid 12) := box21109_0_gram0_leftRows.map Grid.ofRows
private theorem box21109_0_gram0_left_eq : splitChild? row21109Orientation.signs box21109_0_gram0_run32 0 0 0 7 (115445407882193) false = box21109_0_gram0_left := by decide +kernel

private def box21109_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_0_gram0_run32 0 0 0 7 (115445407882193) true).map Grid.toRows)
private def box21109_0_gram0_right : Option (Grid 12) := box21109_0_gram0_rightRows.map Grid.ofRows
private theorem box21109_0_gram0_right_eq : splitChild? row21109Orientation.signs box21109_0_gram0_run32 0 0 0 7 (115445407882193) true = box21109_0_gram0_right := by decide +kernel

private def box21109_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_0_gram0_left.bind (run row21109Orientation.signs 5 0x10b8b097907270323210))).map Grid.toRows)
private def box21109_0_gram1_run0 : Option (Grid 12) := box21109_0_gram1_run0Rows.map Grid.ofRows
private theorem box21109_0_gram1_run0_eq : (box21109_0_gram0_left.bind (run row21109Orientation.signs 5 0x10b8b097907270323210)) = box21109_0_gram1_run0 := by decide +kernel

private theorem box21109_0_gram1_run : box21109_0_gram0_left.bind (run row21109Orientation.signs 5 0x10b8b097907270323210) = box21109_0_gram1_run0 :=
  box21109_0_gram1_run0_eq

def box21109_0_gram1 : Tree 12 := .close 5 0x10b8b097907270323210
private theorem box21109_0_gram1_checked : box21109_0_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box21109_0_gram1_run (by decide +kernel)

private theorem box21109_0_gram2_run : box21109_0_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_0_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_0_gram0_right

private def box21109_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_0_gram0_right 0 0 1 2 (79040374206087) false).map Grid.toRows)
private def box21109_0_gram2_left : Option (Grid 12) := box21109_0_gram2_leftRows.map Grid.ofRows
private theorem box21109_0_gram2_left_eq : splitChild? row21109Orientation.signs box21109_0_gram0_right 0 0 1 2 (79040374206087) false = box21109_0_gram2_left := by decide +kernel

private def box21109_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_0_gram0_right 0 0 1 2 (79040374206087) true).map Grid.toRows)
private def box21109_0_gram2_right : Option (Grid 12) := box21109_0_gram2_rightRows.map Grid.ofRows
private theorem box21109_0_gram2_right_eq : splitChild? row21109Orientation.signs box21109_0_gram0_right 0 0 1 2 (79040374206087) true = box21109_0_gram2_right := by decide +kernel

private def box21109_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_0_gram2_left.bind (run row21109Orientation.signs 32 0x214042b6b497b297b7a8a7939354735495a37495935495a3a73295324231935495a3927374539354541073a9a732532150219287a253925382532153543232515321))).map Grid.toRows)
private def box21109_0_gram3_run0 : Option (Grid 12) := box21109_0_gram3_run0Rows.map Grid.ofRows
private theorem box21109_0_gram3_run0_eq : (box21109_0_gram2_left.bind (run row21109Orientation.signs 32 0x214042b6b497b297b7a8a7939354735495a37495935495a3a73295324231935495a3927374539354541073a9a732532150219287a253925382532153543232515321)) = box21109_0_gram3_run0 := by decide +kernel

private def box21109_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_0_gram3_run0.bind (run row21109Orientation.signs 1 0x2140))).map Grid.toRows)
private def box21109_0_gram3_run32 : Option (Grid 12) := box21109_0_gram3_run32Rows.map Grid.ofRows
private theorem box21109_0_gram3_run32_eq : (box21109_0_gram3_run0.bind (run row21109Orientation.signs 1 0x2140)) = box21109_0_gram3_run32 := by decide +kernel

private theorem box21109_0_gram3_run : box21109_0_gram2_left.bind (run row21109Orientation.signs 33 0x214042b6b497b297b7a8a7939354735495a37495935495a3a73295324231935495a3927374539354541073a9a732532150219287a253925382532153543232515321) = box21109_0_gram3_run32 :=
  run_from_eq row21109Orientation.signs 32 1 0x214042b6b497b297b7a8a7939354735495a37495935495a3a73295324231935495a3927374539354541073a9a732532150219287a253925382532153543232515321 box21109_0_gram3_run0_eq (box21109_0_gram3_run32_eq)

def box21109_0_gram3 : Tree 12 := .close 33 0x214042b6b497b297b7a8a7939354735495a37495935495a3a73295324231935495a3927374539354541073a9a732532150219287a253925382532153543232515321
private theorem box21109_0_gram3_checked : box21109_0_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box21109_0_gram3_run (by decide +kernel)

private def box21109_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_0_gram2_right.bind (run row21109Orientation.signs 32 0x42b6b296423196402130b497b297b7a874959054a793927374539072b462421073a9b297738592a3b2839273a7327532548132108453a2538253548150212130542042103210))).map Grid.toRows)
private def box21109_0_gram4_run0 : Option (Grid 12) := box21109_0_gram4_run0Rows.map Grid.ofRows
private theorem box21109_0_gram4_run0_eq : (box21109_0_gram2_right.bind (run row21109Orientation.signs 32 0x42b6b296423196402130b497b297b7a874959054a793927374539072b462421073a9b297738592a3b2839273a7327532548132108453a2538253548150212130542042103210)) = box21109_0_gram4_run0 := by decide +kernel

private def box21109_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_0_gram4_run0.bind (run row21109Orientation.signs 3 0x42b6b2964231))).map Grid.toRows)
private def box21109_0_gram4_run32 : Option (Grid 12) := box21109_0_gram4_run32Rows.map Grid.ofRows
private theorem box21109_0_gram4_run32_eq : (box21109_0_gram4_run0.bind (run row21109Orientation.signs 3 0x42b6b2964231)) = box21109_0_gram4_run32 := by decide +kernel

private theorem box21109_0_gram4_run : box21109_0_gram2_right.bind (run row21109Orientation.signs 35 0x42b6b296423196402130b497b297b7a874959054a793927374539072b462421073a9b297738592a3b2839273a7327532548132108453a2538253548150212130542042103210) = box21109_0_gram4_run32 :=
  run_from_eq row21109Orientation.signs 32 3 0x42b6b296423196402130b497b297b7a874959054a793927374539072b462421073a9b297738592a3b2839273a7327532548132108453a2538253548150212130542042103210 box21109_0_gram4_run0_eq (box21109_0_gram4_run32_eq)

def box21109_0_gram4 : Tree 12 := .close 35 0x42b6b296423196402130b497b297b7a874959054a793927374539072b462421073a9b297738592a3b2839273a7327532548132108453a2538253548150212130542042103210
private theorem box21109_0_gram4_checked : box21109_0_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box21109_0_gram4_run (by decide +kernel)

def box21109_0_gram2 : Tree 12 := .split 0 0x0 1 2 (79040374206087) box21109_0_gram3 box21109_0_gram4
private theorem box21109_0_gram2_checked : box21109_0_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_0_gram2_run box21109_0_gram2_left_eq box21109_0_gram2_right_eq box21109_0_gram3_checked box21109_0_gram4_checked

def box21109_0_gram0 : Tree 12 := .split 33 0x92532153805184302130321073958493b0835083957398532153805121303210508321538051502121303210b3957395738595a32153904332606340213063103210 0 7 (115445407882193) box21109_0_gram1 box21109_0_gram2
private theorem box21109_0_gram0_checked : box21109_0_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_0_start = true :=
  Tree.checkToFrom_split_eq box21109_0_gram0_run box21109_0_gram0_left_eq box21109_0_gram0_right_eq box21109_0_gram1_checked box21109_0_gram2_checked

def box21109_0 : CoherenceTree 12 := .box box21109_0_gram0

theorem box21109_0_checked : box21109_0.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box21109_0_gram0)
    box21109_0_start_eq box21109_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

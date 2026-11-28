module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box27956_2_start : Option (Grid 12) := box27956_2_startRows.map Grid.ofRows
private theorem box27956_2_start_eq : (some (angleStart row27956Pattern row27956Cuts (206004498580110, 206743370393976))) = box27956_2_start := by decide +kernel

private def box27956_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_2_start.bind (run row27956Orientation.signs 8 0x32a5a2532130321032a5a39585712150))).map Grid.toRows)
private def box27956_2_gram0_run0 : Option (Grid 12) := box27956_2_gram0_run0Rows.map Grid.ofRows
private theorem box27956_2_gram0_run0_eq : (box27956_2_start.bind (run row27956Orientation.signs 8 0x32a5a2532130321032a5a39585712150)) = box27956_2_gram0_run0 := by decide +kernel

private theorem box27956_2_gram0_run : box27956_2_start.bind (run row27956Orientation.signs 8 0x32a5a2532130321032a5a39585712150) = box27956_2_gram0_run0 :=
  box27956_2_gram0_run0_eq

private def box27956_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_2_gram0_run0 0 0 3 7 (102784226257262) false).map Grid.toRows)
private def box27956_2_gram0_left : Option (Grid 12) := box27956_2_gram0_leftRows.map Grid.ofRows
private theorem box27956_2_gram0_left_eq : splitChild? row27956Orientation.signs box27956_2_gram0_run0 0 0 3 7 (102784226257262) false = box27956_2_gram0_left := by decide +kernel

private def box27956_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_2_gram0_run0 0 0 3 7 (102784226257262) true).map Grid.toRows)
private def box27956_2_gram0_right : Option (Grid 12) := box27956_2_gram0_rightRows.map Grid.ofRows
private theorem box27956_2_gram0_right_eq : splitChild? row27956Orientation.signs box27956_2_gram0_run0 0 0 3 7 (102784226257262) true = box27956_2_gram0_right := by decide +kernel

private def box27956_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_2_gram0_left.bind (run row27956Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box27956_2_gram1_run0 : Option (Grid 12) := box27956_2_gram1_run0Rows.map Grid.ofRows
private theorem box27956_2_gram1_run0_eq : (box27956_2_gram0_left.bind (run row27956Orientation.signs 3 0x321021303210)) = box27956_2_gram1_run0 := by decide +kernel

private theorem box27956_2_gram1_run : box27956_2_gram0_left.bind (run row27956Orientation.signs 3 0x321021303210) = box27956_2_gram1_run0 :=
  box27956_2_gram1_run0_eq

private def box27956_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_2_gram1_run0 0 0 3 7 (61424167171620) false).map Grid.toRows)
private def box27956_2_gram1_left : Option (Grid 12) := box27956_2_gram1_leftRows.map Grid.ofRows
private theorem box27956_2_gram1_left_eq : splitChild? row27956Orientation.signs box27956_2_gram1_run0 0 0 3 7 (61424167171620) false = box27956_2_gram1_left := by decide +kernel

private def box27956_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_2_gram1_run0 0 0 3 7 (61424167171620) true).map Grid.toRows)
private def box27956_2_gram1_right : Option (Grid 12) := box27956_2_gram1_rightRows.map Grid.ofRows
private theorem box27956_2_gram1_right_eq : splitChild? row27956Orientation.signs box27956_2_gram1_run0 0 0 3 7 (61424167171620) true = box27956_2_gram1_right := by decide +kernel

private def box27956_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_2_gram1_left.bind (run row27956Orientation.signs 9 0x32712130321032a5a3952173a25353713271))).map Grid.toRows)
private def box27956_2_gram2_run0 : Option (Grid 12) := box27956_2_gram2_run0Rows.map Grid.ofRows
private theorem box27956_2_gram2_run0_eq : (box27956_2_gram1_left.bind (run row27956Orientation.signs 9 0x32712130321032a5a3952173a25353713271)) = box27956_2_gram2_run0 := by decide +kernel

private theorem box27956_2_gram2_run : box27956_2_gram1_left.bind (run row27956Orientation.signs 9 0x32712130321032a5a3952173a25353713271) = box27956_2_gram2_run0 :=
  box27956_2_gram2_run0_eq

def box27956_2_gram2 : Tree 12 := .close 9 0x32712130321032a5a3952173a25353713271
private theorem box27956_2_gram2_checked : box27956_2_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27956_2_gram2_run (by decide +kernel)

private def box27956_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_2_gram1_right.bind (run row27956Orientation.signs 32 0x8392983282713271213092a532a5a39582a4a574a8939283a753a2539852a352a74282715271427132715341213092a532a5a2539253a3524371527132714251213032a5a3954375a2535371))).map Grid.toRows)
private def box27956_2_gram3_run0 : Option (Grid 12) := box27956_2_gram3_run0Rows.map Grid.ofRows
private theorem box27956_2_gram3_run0_eq : (box27956_2_gram1_right.bind (run row27956Orientation.signs 32 0x8392983282713271213092a532a5a39582a4a574a8939283a753a2539852a352a74282715271427132715341213092a532a5a2539253a3524371527132714251213032a5a3954375a2535371)) = box27956_2_gram3_run0 := by decide +kernel

private def box27956_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_2_gram3_run0.bind (run row27956Orientation.signs 6 0x8392983282713271213092a5))).map Grid.toRows)
private def box27956_2_gram3_run32 : Option (Grid 12) := box27956_2_gram3_run32Rows.map Grid.ofRows
private theorem box27956_2_gram3_run32_eq : (box27956_2_gram3_run0.bind (run row27956Orientation.signs 6 0x8392983282713271213092a5)) = box27956_2_gram3_run32 := by decide +kernel

private theorem box27956_2_gram3_run : box27956_2_gram1_right.bind (run row27956Orientation.signs 38 0x8392983282713271213092a532a5a39582a4a574a8939283a753a2539852a352a74282715271427132715341213092a532a5a2539253a3524371527132714251213032a5a3954375a2535371) = box27956_2_gram3_run32 :=
  run_from_eq row27956Orientation.signs 32 6 0x8392983282713271213092a532a5a39582a4a574a8939283a753a2539852a352a74282715271427132715341213092a532a5a2539253a3524371527132714251213032a5a3954375a2535371 box27956_2_gram3_run0_eq (box27956_2_gram3_run32_eq)

def box27956_2_gram3 : Tree 12 := .close 38 0x8392983282713271213092a532a5a39582a4a574a8939283a753a2539852a352a74282715271427132715341213092a532a5a2539253a3524371527132714251213032a5a3954375a2535371
private theorem box27956_2_gram3_checked : box27956_2_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27956_2_gram3_run (by decide +kernel)

def box27956_2_gram1 : Tree 12 := .split 3 0x321021303210 3 7 (61424167171620) box27956_2_gram2 box27956_2_gram3
private theorem box27956_2_gram1_checked : box27956_2_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_2_gram1_run box27956_2_gram1_left_eq box27956_2_gram1_right_eq box27956_2_gram2_checked box27956_2_gram3_checked

private def box27956_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_2_gram0_right.bind (run row27956Orientation.signs 25 0x3120328782a6a893a852a352a395a295a89392839852a35282715271732153212130321092a5a25392532130321092a53271))).map Grid.toRows)
private def box27956_2_gram4_run0 : Option (Grid 12) := box27956_2_gram4_run0Rows.map Grid.ofRows
private theorem box27956_2_gram4_run0_eq : (box27956_2_gram0_right.bind (run row27956Orientation.signs 25 0x3120328782a6a893a852a352a395a295a89392839852a35282715271732153212130321092a5a25392532130321092a53271)) = box27956_2_gram4_run0 := by decide +kernel

private theorem box27956_2_gram4_run : box27956_2_gram0_right.bind (run row27956Orientation.signs 25 0x3120328782a6a893a852a352a395a295a89392839852a35282715271732153212130321092a5a25392532130321092a53271) = box27956_2_gram4_run0 :=
  box27956_2_gram4_run0_eq

def box27956_2_gram4 : Tree 12 := .close 25 0x3120328782a6a893a852a352a395a295a89392839852a35282715271732153212130321092a5a25392532130321092a53271
private theorem box27956_2_gram4_checked : box27956_2_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_2_gram4_run (by decide +kernel)

def box27956_2_gram0 : Tree 12 := .split 8 0x32a5a2532130321032a5a39585712150 3 7 (102784226257262) box27956_2_gram1 box27956_2_gram4
private theorem box27956_2_gram0_checked : box27956_2_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_2_start = true :=
  Tree.checkToFrom_split_eq box27956_2_gram0_run box27956_2_gram0_left_eq box27956_2_gram0_right_eq box27956_2_gram1_checked box27956_2_gram4_checked

def box27956_2 : CoherenceTree 12 := .box box27956_2_gram0

theorem box27956_2_checked : box27956_2.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box27956_2_gram0)
    box27956_2_start_eq box27956_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

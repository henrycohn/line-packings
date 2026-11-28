module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27956_3_start : Option (Grid 12) := box27956_3_startRows.map Grid.ofRows
private theorem box27956_3_start_eq : (some (angleStart row27956Pattern row27956Cuts (206743370393976, 207112806300908))) = box27956_3_start := by decide +kernel

private def box27956_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_3_start.bind (run row27956Orientation.signs 14 0x2130321032a5a2532130321032a5a25321303210213032a5a3958571))).map Grid.toRows)
private def box27956_3_gram0_run0 : Option (Grid 12) := box27956_3_gram0_run0Rows.map Grid.ofRows
private theorem box27956_3_gram0_run0_eq : (box27956_3_start.bind (run row27956Orientation.signs 14 0x2130321032a5a2532130321032a5a25321303210213032a5a3958571)) = box27956_3_gram0_run0 := by decide +kernel

private theorem box27956_3_gram0_run : box27956_3_start.bind (run row27956Orientation.signs 14 0x2130321032a5a2532130321032a5a25321303210213032a5a3958571) = box27956_3_gram0_run0 :=
  box27956_3_gram0_run0_eq

private def box27956_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_3_gram0_run0 0 0 3 7 (102340453267249) false).map Grid.toRows)
private def box27956_3_gram0_left : Option (Grid 12) := box27956_3_gram0_leftRows.map Grid.ofRows
private theorem box27956_3_gram0_left_eq : splitChild? row27956Orientation.signs box27956_3_gram0_run0 0 0 3 7 (102340453267249) false = box27956_3_gram0_left := by decide +kernel

private def box27956_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_3_gram0_run0 0 0 3 7 (102340453267249) true).map Grid.toRows)
private def box27956_3_gram0_right : Option (Grid 12) := box27956_3_gram0_rightRows.map Grid.ofRows
private theorem box27956_3_gram0_right_eq : splitChild? row27956Orientation.signs box27956_3_gram0_run0 0 0 3 7 (102340453267249) true = box27956_3_gram0_right := by decide +kernel

private def box27956_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_3_gram0_left.bind (run row27956Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box27956_3_gram1_run0 : Option (Grid 12) := box27956_3_gram1_run0Rows.map Grid.ofRows
private theorem box27956_3_gram1_run0_eq : (box27956_3_gram0_left.bind (run row27956Orientation.signs 3 0x321021303210)) = box27956_3_gram1_run0 := by decide +kernel

private theorem box27956_3_gram1_run : box27956_3_gram0_left.bind (run row27956Orientation.signs 3 0x321021303210) = box27956_3_gram1_run0 :=
  box27956_3_gram1_run0_eq

private def box27956_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_3_gram1_run0 0 0 3 7 (62285743832670) false).map Grid.toRows)
private def box27956_3_gram1_left : Option (Grid 12) := box27956_3_gram1_leftRows.map Grid.ofRows
private theorem box27956_3_gram1_left_eq : splitChild? row27956Orientation.signs box27956_3_gram1_run0 0 0 3 7 (62285743832670) false = box27956_3_gram1_left := by decide +kernel

private def box27956_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_3_gram1_run0 0 0 3 7 (62285743832670) true).map Grid.toRows)
private def box27956_3_gram1_right : Option (Grid 12) := box27956_3_gram1_rightRows.map Grid.ofRows
private theorem box27956_3_gram1_right_eq : splitChild? row27956Orientation.signs box27956_3_gram1_run0 0 0 3 7 (62285743832670) true = box27956_3_gram1_right := by decide +kernel

private def box27956_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_3_gram1_left.bind (run row27956Orientation.signs 21 0xa274a754a593a753a543a35253714371527142713271423132702130732032a5a3954375a25353717031))).map Grid.toRows)
private def box27956_3_gram2_run0 : Option (Grid 12) := box27956_3_gram2_run0Rows.map Grid.ofRows
private theorem box27956_3_gram2_run0_eq : (box27956_3_gram1_left.bind (run row27956Orientation.signs 21 0xa274a754a593a753a543a35253714371527142713271423132702130732032a5a3954375a25353717031)) = box27956_3_gram2_run0 := by decide +kernel

private theorem box27956_3_gram2_run : box27956_3_gram1_left.bind (run row27956Orientation.signs 21 0xa274a754a593a753a543a35253714371527142713271423132702130732032a5a3954375a25353717031) = box27956_3_gram2_run0 :=
  box27956_3_gram2_run0_eq

def box27956_3_gram2 : Tree 12 := .close 21 0xa274a754a593a753a543a35253714371527142713271423132702130732032a5a3954375a25353717031
private theorem box27956_3_gram2_checked : box27956_3_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27956_3_gram2_run (by decide +kernel)

private def box27956_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_3_gram1_right.bind (run row27956Orientation.signs 32 0xa274a754a793a5939783a35252714271327173212130972092a532a5a395a5749783a753a253925390539852a352a742827152714271327153412130321092a532a5a25392534371527132714251213032a5a3954375537150717031))).map Grid.toRows)
private def box27956_3_gram3_run0 : Option (Grid 12) := box27956_3_gram3_run0Rows.map Grid.ofRows
private theorem box27956_3_gram3_run0_eq : (box27956_3_gram1_right.bind (run row27956Orientation.signs 32 0xa274a754a793a5939783a35252714271327173212130972092a532a5a395a5749783a753a253925390539852a352a742827152714271327153412130321092a532a5a25392534371527132714251213032a5a3954375537150717031)) = box27956_3_gram3_run0 := by decide +kernel

private def box27956_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_3_gram3_run0.bind (run row27956Orientation.signs 14 0xa274a754a793a5939783a35252714271327173212130972092a532a5))).map Grid.toRows)
private def box27956_3_gram3_run32 : Option (Grid 12) := box27956_3_gram3_run32Rows.map Grid.ofRows
private theorem box27956_3_gram3_run32_eq : (box27956_3_gram3_run0.bind (run row27956Orientation.signs 14 0xa274a754a793a5939783a35252714271327173212130972092a532a5)) = box27956_3_gram3_run32 := by decide +kernel

private theorem box27956_3_gram3_run : box27956_3_gram1_right.bind (run row27956Orientation.signs 46 0xa274a754a793a5939783a35252714271327173212130972092a532a5a395a5749783a753a253925390539852a352a742827152714271327153412130321092a532a5a25392534371527132714251213032a5a3954375537150717031) = box27956_3_gram3_run32 :=
  run_from_eq row27956Orientation.signs 32 14 0xa274a754a793a5939783a35252714271327173212130972092a532a5a395a5749783a753a253925390539852a352a742827152714271327153412130321092a532a5a25392534371527132714251213032a5a3954375537150717031 box27956_3_gram3_run0_eq (box27956_3_gram3_run32_eq)

def box27956_3_gram3 : Tree 12 := .close 46 0xa274a754a793a5939783a35252714271327173212130972092a532a5a395a5749783a753a253925390539852a352a742827152714271327153412130321092a532a5a25392534371527132714251213032a5a3954375537150717031
private theorem box27956_3_gram3_checked : box27956_3_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27956_3_gram3_run (by decide +kernel)

def box27956_3_gram1 : Tree 12 := .split 3 0x321021303210 3 7 (62285743832670) box27956_3_gram2 box27956_3_gram3
private theorem box27956_3_gram1_checked : box27956_3_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_3_gram1_run box27956_3_gram1_left_eq box27956_3_gram1_right_eq box27956_3_gram2_checked box27956_3_gram3_checked

private def box27956_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_3_gram0_right.bind (run row27956Orientation.signs 32 0x3120328782a6a893a852a352827152717321532121303210a8b9a395a29598b39283ba43985282715271435021305310321092a5b384a25392535043b352437132715021))).map Grid.toRows)
private def box27956_3_gram4_run0 : Option (Grid 12) := box27956_3_gram4_run0Rows.map Grid.ofRows
private theorem box27956_3_gram4_run0_eq : (box27956_3_gram0_right.bind (run row27956Orientation.signs 32 0x3120328782a6a893a852a352827152717321532121303210a8b9a395a29598b39283ba43985282715271435021305310321092a5b384a25392535043b352437132715021)) = box27956_3_gram4_run0 := by decide +kernel

private def box27956_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_3_gram4_run0.bind (run row27956Orientation.signs 2 0x31203287))).map Grid.toRows)
private def box27956_3_gram4_run32 : Option (Grid 12) := box27956_3_gram4_run32Rows.map Grid.ofRows
private theorem box27956_3_gram4_run32_eq : (box27956_3_gram4_run0.bind (run row27956Orientation.signs 2 0x31203287)) = box27956_3_gram4_run32 := by decide +kernel

private theorem box27956_3_gram4_run : box27956_3_gram0_right.bind (run row27956Orientation.signs 34 0x3120328782a6a893a852a352827152717321532121303210a8b9a395a29598b39283ba43985282715271435021305310321092a5b384a25392535043b352437132715021) = box27956_3_gram4_run32 :=
  run_from_eq row27956Orientation.signs 32 2 0x3120328782a6a893a852a352827152717321532121303210a8b9a395a29598b39283ba43985282715271435021305310321092a5b384a25392535043b352437132715021 box27956_3_gram4_run0_eq (box27956_3_gram4_run32_eq)

def box27956_3_gram4 : Tree 12 := .close 34 0x3120328782a6a893a852a352827152717321532121303210a8b9a395a29598b39283ba43985282715271435021305310321092a5b384a25392535043b352437132715021
private theorem box27956_3_gram4_checked : box27956_3_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_3_gram4_run (by decide +kernel)

def box27956_3_gram0 : Tree 12 := .split 14 0x2130321032a5a2532130321032a5a25321303210213032a5a3958571 3 7 (102340453267249) box27956_3_gram1 box27956_3_gram4
private theorem box27956_3_gram0_checked : box27956_3_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_3_start = true :=
  Tree.checkToFrom_split_eq box27956_3_gram0_run box27956_3_gram0_left_eq box27956_3_gram0_right_eq box27956_3_gram1_checked box27956_3_gram4_checked

def box27956_3 : CoherenceTree 12 := .box box27956_3_gram0

theorem box27956_3_checked : box27956_3.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27956_3_gram0)
    box27956_3_start_eq box27956_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

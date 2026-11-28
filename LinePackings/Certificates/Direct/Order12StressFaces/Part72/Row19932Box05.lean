module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19932_5_start : Option (Grid 12) := box19932_5_startRows.map Grid.ofRows
private theorem box19932_5_start_eq : (some (angleStart row19932Pattern row19932Cuts (206373934487043, 206743370393976))) = box19932_5_start := by decide +kernel

private def box19932_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_5_start.bind (run row19932Orientation.signs 26 0x21532130321021532130321021532130321021532130321021533210907490412130321063a764979174215365b2325121303210))).map Grid.toRows)
private def box19932_5_gram0_run0 : Option (Grid 12) := box19932_5_gram0_run0Rows.map Grid.ofRows
private theorem box19932_5_gram0_run0_eq : (box19932_5_start.bind (run row19932Orientation.signs 26 0x21532130321021532130321021532130321021532130321021533210907490412130321063a764979174215365b2325121303210)) = box19932_5_gram0_run0 := by decide +kernel

private theorem box19932_5_gram0_run : box19932_5_start.bind (run row19932Orientation.signs 26 0x21532130321021532130321021532130321021532130321021533210907490412130321063a764979174215365b2325121303210) = box19932_5_gram0_run0 :=
  box19932_5_gram0_run0_eq

private def box19932_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_5_gram0_run0 0 0 3 6 (98352620757526) false).map Grid.toRows)
private def box19932_5_gram0_left : Option (Grid 12) := box19932_5_gram0_leftRows.map Grid.ofRows
private theorem box19932_5_gram0_left_eq : splitChild? row19932Orientation.signs box19932_5_gram0_run0 0 0 3 6 (98352620757526) false = box19932_5_gram0_left := by decide +kernel

private def box19932_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_5_gram0_run0 0 0 3 6 (98352620757526) true).map Grid.toRows)
private def box19932_5_gram0_right : Option (Grid 12) := box19932_5_gram0_rightRows.map Grid.ofRows
private theorem box19932_5_gram0_right_eq : splitChild? row19932Orientation.signs box19932_5_gram0_run0 0 0 3 6 (98352620757526) true = box19932_5_gram0_right := by decide +kernel

private def box19932_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_5_gram0_left.bind (run row19932Orientation.signs 21 0x92712130421032102153615260526532603250212130321021532130321086b921303210215321303210))).map Grid.toRows)
private def box19932_5_gram1_run0 : Option (Grid 12) := box19932_5_gram1_run0Rows.map Grid.ofRows
private theorem box19932_5_gram1_run0_eq : (box19932_5_gram0_left.bind (run row19932Orientation.signs 21 0x92712130421032102153615260526532603250212130321021532130321086b921303210215321303210)) = box19932_5_gram1_run0 := by decide +kernel

private theorem box19932_5_gram1_run : box19932_5_gram0_left.bind (run row19932Orientation.signs 21 0x92712130421032102153615260526532603250212130321021532130321086b921303210215321303210) = box19932_5_gram1_run0 :=
  box19932_5_gram1_run0_eq

private def box19932_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_5_gram1_run0 0 0 0 6 (115294489368487) false).map Grid.toRows)
private def box19932_5_gram1_left : Option (Grid 12) := box19932_5_gram1_leftRows.map Grid.ofRows
private theorem box19932_5_gram1_left_eq : splitChild? row19932Orientation.signs box19932_5_gram1_run0 0 0 0 6 (115294489368487) false = box19932_5_gram1_left := by decide +kernel

private def box19932_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_5_gram1_run0 0 0 0 6 (115294489368487) true).map Grid.toRows)
private def box19932_5_gram1_right : Option (Grid 12) := box19932_5_gram1_rightRows.map Grid.ofRows
private theorem box19932_5_gram1_right_eq : splitChild? row19932Orientation.signs box19932_5_gram1_run0 0 0 0 6 (115294489368487) true = box19932_5_gram1_right := by decide +kernel

private def box19932_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_5_gram1_left.bind (run row19932Orientation.signs 7 0x9064906264904096609490626480))).map Grid.toRows)
private def box19932_5_gram2_run0 : Option (Grid 12) := box19932_5_gram2_run0Rows.map Grid.ofRows
private theorem box19932_5_gram2_run0_eq : (box19932_5_gram1_left.bind (run row19932Orientation.signs 7 0x9064906264904096609490626480)) = box19932_5_gram2_run0 := by decide +kernel

private theorem box19932_5_gram2_run : box19932_5_gram1_left.bind (run row19932Orientation.signs 7 0x9064906264904096609490626480) = box19932_5_gram2_run0 :=
  box19932_5_gram2_run0_eq

def box19932_5_gram2 : Tree 12 := .close 7 0x9064906264904096609490626480
private theorem box19932_5_gram2_checked : box19932_5_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_5_gram2_run (by decide +kernel)

private def box19932_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_5_gram1_right.bind (run row19932Orientation.signs 5 0x42964231439193109062))).map Grid.toRows)
private def box19932_5_gram3_run0 : Option (Grid 12) := box19932_5_gram3_run0Rows.map Grid.ofRows
private theorem box19932_5_gram3_run0_eq : (box19932_5_gram1_right.bind (run row19932Orientation.signs 5 0x42964231439193109062)) = box19932_5_gram3_run0 := by decide +kernel

private theorem box19932_5_gram3_run : box19932_5_gram1_right.bind (run row19932Orientation.signs 5 0x42964231439193109062) = box19932_5_gram3_run0 :=
  box19932_5_gram3_run0_eq

private def box19932_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_5_gram3_run0 0 0 3 6 (59749611115153) false).map Grid.toRows)
private def box19932_5_gram3_left : Option (Grid 12) := box19932_5_gram3_leftRows.map Grid.ofRows
private theorem box19932_5_gram3_left_eq : splitChild? row19932Orientation.signs box19932_5_gram3_run0 0 0 3 6 (59749611115153) false = box19932_5_gram3_left := by decide +kernel

private def box19932_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_5_gram3_run0 0 0 3 6 (59749611115153) true).map Grid.toRows)
private def box19932_5_gram3_right : Option (Grid 12) := box19932_5_gram3_rightRows.map Grid.ofRows
private theorem box19932_5_gram3_right_eq : splitChild? row19932Orientation.signs box19932_5_gram3_run0 0 0 3 6 (59749611115153) true = box19932_5_gram3_right := by decide +kernel

private def box19932_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_5_gram3_left.bind (run row19932Orientation.signs 13 0x31909130931093b8b36590629271b961b1657263615361526532))).map Grid.toRows)
private def box19932_5_gram4_run0 : Option (Grid 12) := box19932_5_gram4_run0Rows.map Grid.ofRows
private theorem box19932_5_gram4_run0_eq : (box19932_5_gram3_left.bind (run row19932Orientation.signs 13 0x31909130931093b8b36590629271b961b1657263615361526532)) = box19932_5_gram4_run0 := by decide +kernel

private theorem box19932_5_gram4_run : box19932_5_gram3_left.bind (run row19932Orientation.signs 13 0x31909130931093b8b36590629271b961b1657263615361526532) = box19932_5_gram4_run0 :=
  box19932_5_gram4_run0_eq

def box19932_5_gram4 : Tree 12 := .close 13 0x31909130931093b8b36590629271b961b1657263615361526532
private theorem box19932_5_gram4_checked : box19932_5_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box19932_5_gram4_run (by decide +kernel)

private def box19932_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_5_gram3_right.bind (run row19932Orientation.signs 14 0x76327291926172619721632121309210321021969274726361535362))).map Grid.toRows)
private def box19932_5_gram5_run0 : Option (Grid 12) := box19932_5_gram5_run0Rows.map Grid.ofRows
private theorem box19932_5_gram5_run0_eq : (box19932_5_gram3_right.bind (run row19932Orientation.signs 14 0x76327291926172619721632121309210321021969274726361535362)) = box19932_5_gram5_run0 := by decide +kernel

private theorem box19932_5_gram5_run : box19932_5_gram3_right.bind (run row19932Orientation.signs 14 0x76327291926172619721632121309210321021969274726361535362) = box19932_5_gram5_run0 :=
  box19932_5_gram5_run0_eq

def box19932_5_gram5 : Tree 12 := .close 14 0x76327291926172619721632121309210321021969274726361535362
private theorem box19932_5_gram5_checked : box19932_5_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_5_gram5_run (by decide +kernel)

def box19932_5_gram3 : Tree 12 := .split 5 0x42964231439193109062 3 6 (59749611115153) box19932_5_gram4 box19932_5_gram5
private theorem box19932_5_gram3_checked : box19932_5_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_5_gram3_run box19932_5_gram3_left_eq box19932_5_gram3_right_eq box19932_5_gram4_checked box19932_5_gram5_checked

def box19932_5_gram1 : Tree 12 := .split 21 0x92712130421032102153615260526532603250212130321021532130321086b921303210215321303210 0 6 (115294489368487) box19932_5_gram2 box19932_5_gram3
private theorem box19932_5_gram1_checked : box19932_5_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_5_gram1_run box19932_5_gram1_left_eq box19932_5_gram1_right_eq box19932_5_gram2_checked box19932_5_gram3_checked

private def box19932_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_5_gram0_right.bind (run row19932Orientation.signs 17 0x20616051653150315021213061203210615321535362605265326032502121303210))).map Grid.toRows)
private def box19932_5_gram6_run0 : Option (Grid 12) := box19932_5_gram6_run0Rows.map Grid.ofRows
private theorem box19932_5_gram6_run0_eq : (box19932_5_gram0_right.bind (run row19932Orientation.signs 17 0x20616051653150315021213061203210615321535362605265326032502121303210)) = box19932_5_gram6_run0 := by decide +kernel

private theorem box19932_5_gram6_run : box19932_5_gram0_right.bind (run row19932Orientation.signs 17 0x20616051653150315021213061203210615321535362605265326032502121303210) = box19932_5_gram6_run0 :=
  box19932_5_gram6_run0_eq

def box19932_5_gram6 : Tree 12 := .close 17 0x20616051653150315021213061203210615321535362605265326032502121303210
private theorem box19932_5_gram6_checked : box19932_5_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_5_gram6_run (by decide +kernel)

def box19932_5_gram0 : Tree 12 := .split 26 0x21532130321021532130321021532130321021532130321021533210907490412130321063a764979174215365b2325121303210 3 6 (98352620757526) box19932_5_gram1 box19932_5_gram6
private theorem box19932_5_gram0_checked : box19932_5_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_5_start = true :=
  Tree.checkToFrom_split_eq box19932_5_gram0_run box19932_5_gram0_left_eq box19932_5_gram0_right_eq box19932_5_gram1_checked box19932_5_gram6_checked

def box19932_5 : CoherenceTree 12 := .box box19932_5_gram0

theorem box19932_5_checked : box19932_5.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19932_5_gram0)
    box19932_5_start_eq box19932_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19932_3_start : Option (Grid 12) := box19932_3_startRows.map Grid.ofRows
private theorem box19932_3_start_eq : (some (angleStart row19932Pattern row19932Cuts (205635062673177, 206004498580110))) = box19932_3_start := by decide +kernel

private def box19932_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_3_start.bind (run row19932Orientation.signs 32 0x21539062605260329271502121303210213032107253215321303210215384902130321090742153937190412130321063a79174215365b23251753121303210))).map Grid.toRows)
private def box19932_3_gram0_run0 : Option (Grid 12) := box19932_3_gram0_run0Rows.map Grid.ofRows
private theorem box19932_3_gram0_run0_eq : (box19932_3_start.bind (run row19932Orientation.signs 32 0x21539062605260329271502121303210213032107253215321303210215384902130321090742153937190412130321063a79174215365b23251753121303210)) = box19932_3_gram0_run0 := by decide +kernel

private theorem box19932_3_gram0_run : box19932_3_start.bind (run row19932Orientation.signs 32 0x21539062605260329271502121303210213032107253215321303210215384902130321090742153937190412130321063a79174215365b23251753121303210) = box19932_3_gram0_run0 :=
  box19932_3_gram0_run0_eq

private def box19932_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_3_gram0_run0 0 0 3 6 (96776882242099) false).map Grid.toRows)
private def box19932_3_gram0_left : Option (Grid 12) := box19932_3_gram0_leftRows.map Grid.ofRows
private theorem box19932_3_gram0_left_eq : splitChild? row19932Orientation.signs box19932_3_gram0_run0 0 0 3 6 (96776882242099) false = box19932_3_gram0_left := by decide +kernel

private def box19932_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_3_gram0_run0 0 0 3 6 (96776882242099) true).map Grid.toRows)
private def box19932_3_gram0_right : Option (Grid 12) := box19932_3_gram0_rightRows.map Grid.ofRows
private theorem box19932_3_gram0_right_eq : splitChild? row19932Orientation.signs box19932_3_gram0_run0 0 0 3 6 (96776882242099) true = box19932_3_gram0_right := by decide +kernel

private def box19932_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_3_gram0_left.bind (run row19932Orientation.signs 16 0x43916152605265326032927150212130321086b9b961b1657253615361526532))).map Grid.toRows)
private def box19932_3_gram1_run0 : Option (Grid 12) := box19932_3_gram1_run0Rows.map Grid.ofRows
private theorem box19932_3_gram1_run0_eq : (box19932_3_gram0_left.bind (run row19932Orientation.signs 16 0x43916152605265326032927150212130321086b9b961b1657253615361526532)) = box19932_3_gram1_run0 := by decide +kernel

private theorem box19932_3_gram1_run : box19932_3_gram0_left.bind (run row19932Orientation.signs 16 0x43916152605265326032927150212130321086b9b961b1657253615361526532) = box19932_3_gram1_run0 :=
  box19932_3_gram1_run0_eq

private def box19932_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_3_gram1_run0 0 0 0 6 (114177540941745) false).map Grid.toRows)
private def box19932_3_gram1_left : Option (Grid 12) := box19932_3_gram1_leftRows.map Grid.ofRows
private theorem box19932_3_gram1_left_eq : splitChild? row19932Orientation.signs box19932_3_gram1_run0 0 0 0 6 (114177540941745) false = box19932_3_gram1_left := by decide +kernel

private def box19932_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_3_gram1_run0 0 0 0 6 (114177540941745) true).map Grid.toRows)
private def box19932_3_gram1_right : Option (Grid 12) := box19932_3_gram1_rightRows.map Grid.ofRows
private theorem box19932_3_gram1_right_eq : splitChild? row19932Orientation.signs box19932_3_gram1_run0 0 0 0 6 (114177540941745) true = box19932_3_gram1_right := by decide +kernel

private def box19932_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_3_gram1_left.bind (run row19932Orientation.signs 7 0x7430431040967094609490626480))).map Grid.toRows)
private def box19932_3_gram2_run0 : Option (Grid 12) := box19932_3_gram2_run0Rows.map Grid.ofRows
private theorem box19932_3_gram2_run0_eq : (box19932_3_gram1_left.bind (run row19932Orientation.signs 7 0x7430431040967094609490626480)) = box19932_3_gram2_run0 := by decide +kernel

private theorem box19932_3_gram2_run : box19932_3_gram1_left.bind (run row19932Orientation.signs 7 0x7430431040967094609490626480) = box19932_3_gram2_run0 :=
  box19932_3_gram2_run0_eq

def box19932_3_gram2 : Tree 12 := .close 7 0x7430431040967094609490626480
private theorem box19932_3_gram2_checked : box19932_3_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_3_gram2_run (by decide +kernel)

private def box19932_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_3_gram1_right.bind (run row19932Orientation.signs 27 0x3276638585735362753265328691729192619231723191802130321085b6219661848691849187318190819384906470931070949062))).map Grid.toRows)
private def box19932_3_gram3_run0 : Option (Grid 12) := box19932_3_gram3_run0Rows.map Grid.ofRows
private theorem box19932_3_gram3_run0_eq : (box19932_3_gram1_right.bind (run row19932Orientation.signs 27 0x3276638585735362753265328691729192619231723191802130321085b6219661848691849187318190819384906470931070949062)) = box19932_3_gram3_run0 := by decide +kernel

private theorem box19932_3_gram3_run : box19932_3_gram1_right.bind (run row19932Orientation.signs 27 0x3276638585735362753265328691729192619231723191802130321085b6219661848691849187318190819384906470931070949062) = box19932_3_gram3_run0 :=
  box19932_3_gram3_run0_eq

def box19932_3_gram3 : Tree 12 := .close 27 0x3276638585735362753265328691729192619231723191802130321085b6219661848691849187318190819384906470931070949062
private theorem box19932_3_gram3_checked : box19932_3_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box19932_3_gram3_run (by decide +kernel)

def box19932_3_gram1 : Tree 12 := .split 16 0x43916152605265326032927150212130321086b9b961b1657253615361526532 0 6 (114177540941745) box19932_3_gram2 box19932_3_gram3
private theorem box19932_3_gram1_checked : box19932_3_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_3_gram1_run box19932_3_gram1_left_eq box19932_3_gram1_right_eq box19932_3_gram2_checked box19932_3_gram3_checked

private def box19932_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_3_gram0_right.bind (run row19932Orientation.signs 11 0x65316120607321535362605265327091502121303210))).map Grid.toRows)
private def box19932_3_gram4_run0 : Option (Grid 12) := box19932_3_gram4_run0Rows.map Grid.ofRows
private theorem box19932_3_gram4_run0_eq : (box19932_3_gram0_right.bind (run row19932Orientation.signs 11 0x65316120607321535362605265327091502121303210)) = box19932_3_gram4_run0 := by decide +kernel

private theorem box19932_3_gram4_run : box19932_3_gram0_right.bind (run row19932Orientation.signs 11 0x65316120607321535362605265327091502121303210) = box19932_3_gram4_run0 :=
  box19932_3_gram4_run0_eq

def box19932_3_gram4 : Tree 12 := .close 11 0x65316120607321535362605265327091502121303210
private theorem box19932_3_gram4_checked : box19932_3_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_3_gram4_run (by decide +kernel)

def box19932_3_gram0 : Tree 12 := .split 32 0x21539062605260329271502121303210213032107253215321303210215384902130321090742153937190412130321063a79174215365b23251753121303210 3 6 (96776882242099) box19932_3_gram1 box19932_3_gram4
private theorem box19932_3_gram0_checked : box19932_3_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_3_start = true :=
  Tree.checkToFrom_split_eq box19932_3_gram0_run box19932_3_gram0_left_eq box19932_3_gram0_right_eq box19932_3_gram1_checked box19932_3_gram4_checked

def box19932_3 : CoherenceTree 12 := .box box19932_3_gram0

theorem box19932_3_checked : box19932_3.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19932_3_gram0)
    box19932_3_start_eq box19932_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

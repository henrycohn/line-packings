module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box19743_9_start : Option (Grid 12) := box19743_9_startRows.map Grid.ofRows
private theorem box19743_9_start_eq : (some (angleStart row19743Pattern row19743Cuts (207112806300908, 207482242207841))) = box19743_9_start := by decide +kernel

private def box19743_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_9_start.bind (run row19743Orientation.signs 32 0x21303210b498439864a5b4932153984365a26152213032104398a265b3849184b4932153984365a270515021213032104398b384b4932153a9439843a38642a56375a265a984b384438021303210))).map Grid.toRows)
private def box19743_9_gram0_run0 : Option (Grid 12) := box19743_9_gram0_run0Rows.map Grid.ofRows
private theorem box19743_9_gram0_run0_eq : (box19743_9_start.bind (run row19743Orientation.signs 32 0x21303210b498439864a5b4932153984365a26152213032104398a265b3849184b4932153984365a270515021213032104398b384b4932153a9439843a38642a56375a265a984b384438021303210)) = box19743_9_gram0_run0 := by decide +kernel

private def box19743_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_9_gram0_run0.bind (run row19743Orientation.signs 7 0x21303210b498439864a5b4932153))).map Grid.toRows)
private def box19743_9_gram0_run32 : Option (Grid 12) := box19743_9_gram0_run32Rows.map Grid.ofRows
private theorem box19743_9_gram0_run32_eq : (box19743_9_gram0_run0.bind (run row19743Orientation.signs 7 0x21303210b498439864a5b4932153)) = box19743_9_gram0_run32 := by decide +kernel

private theorem box19743_9_gram0_run : box19743_9_start.bind (run row19743Orientation.signs 39 0x21303210b498439864a5b4932153984365a26152213032104398a265b3849184b4932153984365a270515021213032104398b384b4932153a9439843a38642a56375a265a984b384438021303210) = box19743_9_gram0_run32 :=
  run_from_eq row19743Orientation.signs 32 7 0x21303210b498439864a5b4932153984365a26152213032104398a265b3849184b4932153984365a270515021213032104398b384b4932153a9439843a38642a56375a265a984b384438021303210 box19743_9_gram0_run0_eq (box19743_9_gram0_run32_eq)

private def box19743_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_9_gram0_run32 0 0 1 10 (112507189236576) false).map Grid.toRows)
private def box19743_9_gram0_left : Option (Grid 12) := box19743_9_gram0_leftRows.map Grid.ofRows
private theorem box19743_9_gram0_left_eq : splitChild? row19743Orientation.signs box19743_9_gram0_run32 0 0 1 10 (112507189236576) false = box19743_9_gram0_left := by decide +kernel

private def box19743_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_9_gram0_run32 0 0 1 10 (112507189236576) true).map Grid.toRows)
private def box19743_9_gram0_right : Option (Grid 12) := box19743_9_gram0_rightRows.map Grid.ofRows
private theorem box19743_9_gram0_right_eq : splitChild? row19743Orientation.signs box19743_9_gram0_run32 0 0 1 10 (112507189236576) true = box19743_9_gram0_right := by decide +kernel

private def box19743_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_9_gram0_left.bind (run row19743Orientation.signs 27 0x864064b99653632060526032502121303210215321303210215321303210215321303210215395432130321095a4215354a121303210))).map Grid.toRows)
private def box19743_9_gram1_run0 : Option (Grid 12) := box19743_9_gram1_run0Rows.map Grid.ofRows
private theorem box19743_9_gram1_run0_eq : (box19743_9_gram0_left.bind (run row19743Orientation.signs 27 0x864064b99653632060526032502121303210215321303210215321303210215321303210215395432130321095a4215354a121303210)) = box19743_9_gram1_run0 := by decide +kernel

private theorem box19743_9_gram1_run : box19743_9_gram0_left.bind (run row19743Orientation.signs 27 0x864064b99653632060526032502121303210215321303210215321303210215321303210215395432130321095a4215354a121303210) = box19743_9_gram1_run0 :=
  box19743_9_gram1_run0_eq

private def box19743_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_9_gram1_run0 0 0 3 10 (-125834075576943) false).map Grid.toRows)
private def box19743_9_gram1_left : Option (Grid 12) := box19743_9_gram1_leftRows.map Grid.ofRows
private theorem box19743_9_gram1_left_eq : splitChild? row19743Orientation.signs box19743_9_gram1_run0 0 0 3 10 (-125834075576943) false = box19743_9_gram1_left := by decide +kernel

private def box19743_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_9_gram1_run0 0 0 3 10 (-125834075576943) true).map Grid.toRows)
private def box19743_9_gram1_right : Option (Grid 12) := box19743_9_gram1_rightRows.map Grid.ofRows
private theorem box19743_9_gram1_right_eq : splitChild? row19743Orientation.signs box19743_9_gram1_run0 0 0 3 10 (-125834075576943) true = box19743_9_gram1_right := by decide +kernel

private def box19743_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_9_gram1_left.bind (run row19743Orientation.signs 27 0x619796539153715361539543536261526342653221306320321064b993a79653425321535362a342634264b99653425395a454a3a943))).map Grid.toRows)
private def box19743_9_gram2_run0 : Option (Grid 12) := box19743_9_gram2_run0Rows.map Grid.ofRows
private theorem box19743_9_gram2_run0_eq : (box19743_9_gram1_left.bind (run row19743Orientation.signs 27 0x619796539153715361539543536261526342653221306320321064b993a79653425321535362a342634264b99653425395a454a3a943)) = box19743_9_gram2_run0 := by decide +kernel

private theorem box19743_9_gram2_run : box19743_9_gram1_left.bind (run row19743Orientation.signs 27 0x619796539153715361539543536261526342653221306320321064b993a79653425321535362a342634264b99653425395a454a3a943) = box19743_9_gram2_run0 :=
  box19743_9_gram2_run0_eq

def box19743_9_gram2 : Tree 12 := .close 27 0x619796539153715361539543536261526342653221306320321064b993a79653425321535362a342634264b99653425395a454a3a943
private theorem box19743_9_gram2_checked : box19743_9_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box19743_9_gram2_run (by decide +kernel)

private def box19743_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_9_gram1_right.bind (run row19743Orientation.signs 11 0x10737063715353626532634064b963a863a7968787a3))).map Grid.toRows)
private def box19743_9_gram3_run0 : Option (Grid 12) := box19743_9_gram3_run0Rows.map Grid.ofRows
private theorem box19743_9_gram3_run0_eq : (box19743_9_gram1_right.bind (run row19743Orientation.signs 11 0x10737063715353626532634064b963a863a7968787a3)) = box19743_9_gram3_run0 := by decide +kernel

private theorem box19743_9_gram3_run : box19743_9_gram1_right.bind (run row19743Orientation.signs 11 0x10737063715353626532634064b963a863a7968787a3) = box19743_9_gram3_run0 :=
  box19743_9_gram3_run0_eq

def box19743_9_gram3 : Tree 12 := .close 11 0x10737063715353626532634064b963a863a7968787a3
private theorem box19743_9_gram3_checked : box19743_9_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_9_gram3_run (by decide +kernel)

def box19743_9_gram1 : Tree 12 := .split 27 0x864064b99653632060526032502121303210215321303210215321303210215321303210215395432130321095a4215354a121303210 3 10 (-125834075576943) box19743_9_gram2 box19743_9_gram3
private theorem box19743_9_gram1_checked : box19743_9_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_9_gram1_run box19743_9_gram1_left_eq box19743_9_gram1_right_eq box19743_9_gram2_checked box19743_9_gram3_checked

private def box19743_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_9_gram0_right.bind (run row19743Orientation.signs 7 0x61a76197968791a4a19487a1a971))).map Grid.toRows)
private def box19743_9_gram4_run0 : Option (Grid 12) := box19743_9_gram4_run0Rows.map Grid.ofRows
private theorem box19743_9_gram4_run0_eq : (box19743_9_gram0_right.bind (run row19743Orientation.signs 7 0x61a76197968791a4a19487a1a971)) = box19743_9_gram4_run0 := by decide +kernel

private theorem box19743_9_gram4_run : box19743_9_gram0_right.bind (run row19743Orientation.signs 7 0x61a76197968791a4a19487a1a971) = box19743_9_gram4_run0 :=
  box19743_9_gram4_run0_eq

def box19743_9_gram4 : Tree 12 := .close 7 0x61a76197968791a4a19487a1a971
private theorem box19743_9_gram4_checked : box19743_9_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_9_gram4_run (by decide +kernel)

def box19743_9_gram0 : Tree 12 := .split 39 0x21303210b498439864a5b4932153984365a26152213032104398a265b3849184b4932153984365a270515021213032104398b384b4932153a9439843a38642a56375a265a984b384438021303210 1 10 (112507189236576) box19743_9_gram1 box19743_9_gram4
private theorem box19743_9_gram0_checked : box19743_9_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_9_start = true :=
  Tree.checkToFrom_split_eq box19743_9_gram0_run box19743_9_gram0_left_eq box19743_9_gram0_right_eq box19743_9_gram1_checked box19743_9_gram4_checked

def box19743_9 : CoherenceTree 12 := .box box19743_9_gram0

theorem box19743_9_checked : box19743_9.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19743_9_gram0)
    box19743_9_start_eq box19743_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

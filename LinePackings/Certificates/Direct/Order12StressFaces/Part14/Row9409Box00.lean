module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box9409_0_start : Option (Grid 12) := box9409_0_startRows.map Grid.ofRows
private theorem box9409_0_start_eq : (some (angleStart row9409Pattern row9409Cuts (203787883138514, 204157319045446))) = box9409_0_start := by decide +kernel

private def box9409_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_0_start.bind (run row9409Orientation.signs 27 0x431082a686424031438082408241403143802130431081433240403143804310403143804310403143804310a2b6b276403143803270))).map Grid.toRows)
private def box9409_0_gram0_run0 : Option (Grid 12) := box9409_0_gram0_run0Rows.map Grid.ofRows
private theorem box9409_0_gram0_run0_eq : (box9409_0_start.bind (run row9409Orientation.signs 27 0x431082a686424031438082408241403143802130431081433240403143804310403143804310403143804310a2b6b276403143803270)) = box9409_0_gram0_run0 := by decide +kernel

private theorem box9409_0_gram0_run : box9409_0_start.bind (run row9409Orientation.signs 27 0x431082a686424031438082408241403143802130431081433240403143804310403143804310403143804310a2b6b276403143803270) = box9409_0_gram0_run0 :=
  box9409_0_gram0_run0_eq

private def box9409_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_0_gram0_run0 0 0 5 6 (108883598559678) false).map Grid.toRows)
private def box9409_0_gram0_left : Option (Grid 12) := box9409_0_gram0_leftRows.map Grid.ofRows
private theorem box9409_0_gram0_left_eq : splitChild? row9409Orientation.signs box9409_0_gram0_run0 0 0 5 6 (108883598559678) false = box9409_0_gram0_left := by decide +kernel

private def box9409_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_0_gram0_run0 0 0 5 6 (108883598559678) true).map Grid.toRows)
private def box9409_0_gram0_right : Option (Grid 12) := box9409_0_gram0_rightRows.map Grid.ofRows
private theorem box9409_0_gram0_right_eq : splitChild? row9409Orientation.signs box9409_0_gram0_run0 0 0 5 6 (108883598559678) true = box9409_0_gram0_right := by decide +kernel

private def box9409_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_0_gram0_left.bind (run row9409Orientation.signs 15 0x428082a686424280824082a642958642403192a882a6a265864243808240))).map Grid.toRows)
private def box9409_0_gram1_run0 : Option (Grid 12) := box9409_0_gram1_run0Rows.map Grid.ofRows
private theorem box9409_0_gram1_run0_eq : (box9409_0_gram0_left.bind (run row9409Orientation.signs 15 0x428082a686424280824082a642958642403192a882a6a265864243808240)) = box9409_0_gram1_run0 := by decide +kernel

private theorem box9409_0_gram1_run : box9409_0_gram0_left.bind (run row9409Orientation.signs 15 0x428082a686424280824082a642958642403192a882a6a265864243808240) = box9409_0_gram1_run0 :=
  box9409_0_gram1_run0_eq

def box9409_0_gram1 : Tree 12 := .close 15 0x428082a686424280824082a642958642403192a882a6a265864243808240
private theorem box9409_0_gram1_checked : box9409_0_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box9409_0_gram1_run (by decide +kernel)

private def box9409_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_0_gram0_right.bind (run row9409Orientation.signs 7 0x82a686426571403196a5b4655164))).map Grid.toRows)
private def box9409_0_gram2_run0 : Option (Grid 12) := box9409_0_gram2_run0Rows.map Grid.ofRows
private theorem box9409_0_gram2_run0_eq : (box9409_0_gram0_right.bind (run row9409Orientation.signs 7 0x82a686426571403196a5b4655164)) = box9409_0_gram2_run0 := by decide +kernel

private theorem box9409_0_gram2_run : box9409_0_gram0_right.bind (run row9409Orientation.signs 7 0x82a686426571403196a5b4655164) = box9409_0_gram2_run0 :=
  box9409_0_gram2_run0_eq

private def box9409_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_0_gram2_run0 0 0 6 9 (-84656324290587) false).map Grid.toRows)
private def box9409_0_gram2_left : Option (Grid 12) := box9409_0_gram2_leftRows.map Grid.ofRows
private theorem box9409_0_gram2_left_eq : splitChild? row9409Orientation.signs box9409_0_gram2_run0 0 0 6 9 (-84656324290587) false = box9409_0_gram2_left := by decide +kernel

private def box9409_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_0_gram2_run0 0 0 6 9 (-84656324290587) true).map Grid.toRows)
private def box9409_0_gram2_right : Option (Grid 12) := box9409_0_gram2_rightRows.map Grid.ofRows
private theorem box9409_0_gram2_right_eq : splitChild? row9409Orientation.signs box9409_0_gram2_run0 0 0 6 9 (-84656324290587) true = box9409_0_gram2_right := by decide +kernel

private def box9409_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_0_gram2_left.bind (run row9409Orientation.signs 22 0x82a992a8a298a2b682a6b276a265926565748652742176b974b965a9a2b685a682a6b2767695976586428240))).map Grid.toRows)
private def box9409_0_gram3_run0 : Option (Grid 12) := box9409_0_gram3_run0Rows.map Grid.ofRows
private theorem box9409_0_gram3_run0_eq : (box9409_0_gram2_left.bind (run row9409Orientation.signs 22 0x82a992a8a298a2b682a6b276a265926565748652742176b974b965a9a2b685a682a6b2767695976586428240)) = box9409_0_gram3_run0 := by decide +kernel

private theorem box9409_0_gram3_run : box9409_0_gram2_left.bind (run row9409Orientation.signs 22 0x82a992a8a298a2b682a6b276a265926565748652742176b974b965a9a2b685a682a6b2767695976586428240) = box9409_0_gram3_run0 :=
  box9409_0_gram3_run0_eq

def box9409_0_gram3 : Tree 12 := .close 22 0x82a992a8a298a2b682a6b276a265926565748652742176b974b965a9a2b685a682a6b2767695976586428240
private theorem box9409_0_gram3_checked : box9409_0_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_0_gram3_run (by decide +kernel)

private def box9409_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_0_gram2_right.bind (run row9409Orientation.signs 4 0x865286a985a68694))).map Grid.toRows)
private def box9409_0_gram4_run0 : Option (Grid 12) := box9409_0_gram4_run0Rows.map Grid.ofRows
private theorem box9409_0_gram4_run0_eq : (box9409_0_gram2_right.bind (run row9409Orientation.signs 4 0x865286a985a68694)) = box9409_0_gram4_run0 := by decide +kernel

private theorem box9409_0_gram4_run : box9409_0_gram2_right.bind (run row9409Orientation.signs 4 0x865286a985a68694) = box9409_0_gram4_run0 :=
  box9409_0_gram4_run0_eq

def box9409_0_gram4 : Tree 12 := .close 4 0x865286a985a68694
private theorem box9409_0_gram4_checked : box9409_0_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box9409_0_gram4_run (by decide +kernel)

def box9409_0_gram2 : Tree 12 := .split 7 0x82a686426571403196a5b4655164 6 9 (-84656324290587) box9409_0_gram3 box9409_0_gram4
private theorem box9409_0_gram2_checked : box9409_0_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_0_gram2_run box9409_0_gram2_left_eq box9409_0_gram2_right_eq box9409_0_gram3_checked box9409_0_gram4_checked

def box9409_0_gram0 : Tree 12 := .split 27 0x431082a686424031438082408241403143802130431081433240403143804310403143804310403143804310a2b6b276403143803270 5 6 (108883598559678) box9409_0_gram1 box9409_0_gram2
private theorem box9409_0_gram0_checked : box9409_0_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_0_start = true :=
  Tree.checkToFrom_split_eq box9409_0_gram0_run box9409_0_gram0_left_eq box9409_0_gram0_right_eq box9409_0_gram1_checked box9409_0_gram2_checked

def box9409_0 : CoherenceTree 12 := .box box9409_0_gram0

theorem box9409_0_checked : box9409_0.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box9409_0_gram0)
    box9409_0_start_eq box9409_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

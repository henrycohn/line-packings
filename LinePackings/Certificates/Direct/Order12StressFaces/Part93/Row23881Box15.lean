module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box23881_15_start : Option (Grid 12) := box23881_15_startRows.map Grid.ofRows
private theorem box23881_15_start_eq : (some (angleStart row23881Pattern row23881Cuts (209329421742506, 209698857649439))) = box23881_15_start := by decide +kernel

private def box23881_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_start.bind (run row23881Orientation.signs 5 0x21303210213032102160))).map Grid.toRows)
private def box23881_15_gram0_run0 : Option (Grid 12) := box23881_15_gram0_run0Rows.map Grid.ofRows
private theorem box23881_15_gram0_run0_eq : (box23881_15_start.bind (run row23881Orientation.signs 5 0x21303210213032102160)) = box23881_15_gram0_run0 := by decide +kernel

private theorem box23881_15_gram0_run : box23881_15_start.bind (run row23881Orientation.signs 5 0x21303210213032102160) = box23881_15_gram0_run0 :=
  box23881_15_gram0_run0_eq

private def box23881_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_15_gram0_run0 0 0 1 11 (131702369670897) false).map Grid.toRows)
private def box23881_15_gram0_left : Option (Grid 12) := box23881_15_gram0_leftRows.map Grid.ofRows
private theorem box23881_15_gram0_left_eq : splitChild? row23881Orientation.signs box23881_15_gram0_run0 0 0 1 11 (131702369670897) false = box23881_15_gram0_left := by decide +kernel

private def box23881_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_15_gram0_run0 0 0 1 11 (131702369670897) true).map Grid.toRows)
private def box23881_15_gram0_right : Option (Grid 12) := box23881_15_gram0_rightRows.map Grid.ofRows
private theorem box23881_15_gram0_right_eq : splitChild? row23881Orientation.signs box23881_15_gram0_run0 0 0 1 11 (131702369670897) true = box23881_15_gram0_right := by decide +kernel

private def box23881_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_gram0_left.bind (run row23881Orientation.signs 22 0x325121303210539621536352321053962153635232105396635221303210539663522130321021b521303210))).map Grid.toRows)
private def box23881_15_gram1_run0 : Option (Grid 12) := box23881_15_gram1_run0Rows.map Grid.ofRows
private theorem box23881_15_gram1_run0_eq : (box23881_15_gram0_left.bind (run row23881Orientation.signs 22 0x325121303210539621536352321053962153635232105396635221303210539663522130321021b521303210)) = box23881_15_gram1_run0 := by decide +kernel

private theorem box23881_15_gram1_run : box23881_15_gram0_left.bind (run row23881Orientation.signs 22 0x325121303210539621536352321053962153635232105396635221303210539663522130321021b521303210) = box23881_15_gram1_run0 :=
  box23881_15_gram1_run0_eq

def box23881_15_gram1 : Tree 12 := .close 22 0x325121303210539621536352321053962153635232105396635221303210539663522130321021b521303210
private theorem box23881_15_gram1_checked : box23881_15_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_15_gram1_run (by decide +kernel)

private def box23881_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_gram0_right.bind (run row23881Orientation.signs 1 0x5021))).map Grid.toRows)
private def box23881_15_gram2_run0 : Option (Grid 12) := box23881_15_gram2_run0Rows.map Grid.ofRows
private theorem box23881_15_gram2_run0_eq : (box23881_15_gram0_right.bind (run row23881Orientation.signs 1 0x5021)) = box23881_15_gram2_run0 := by decide +kernel

private theorem box23881_15_gram2_run : box23881_15_gram0_right.bind (run row23881Orientation.signs 1 0x5021) = box23881_15_gram2_run0 :=
  box23881_15_gram2_run0_eq

private def box23881_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_15_gram2_run0 0 0 0 5 (171001828956937) false).map Grid.toRows)
private def box23881_15_gram2_left : Option (Grid 12) := box23881_15_gram2_leftRows.map Grid.ofRows
private theorem box23881_15_gram2_left_eq : splitChild? row23881Orientation.signs box23881_15_gram2_run0 0 0 0 5 (171001828956937) false = box23881_15_gram2_left := by decide +kernel

private def box23881_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_15_gram2_run0 0 0 0 5 (171001828956937) true).map Grid.toRows)
private def box23881_15_gram2_right : Option (Grid 12) := box23881_15_gram2_rightRows.map Grid.ofRows
private theorem box23881_15_gram2_right_eq : splitChild? row23881Orientation.signs box23881_15_gram2_run0 0 0 0 5 (171001828956937) true = box23881_15_gram2_right := by decide +kernel

private def box23881_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_gram2_left.bind (run row23881Orientation.signs 18 0x529692539560532053103210956260529231502192609160216021306120321060522150))).map Grid.toRows)
private def box23881_15_gram3_run0 : Option (Grid 12) := box23881_15_gram3_run0Rows.map Grid.ofRows
private theorem box23881_15_gram3_run0_eq : (box23881_15_gram2_left.bind (run row23881Orientation.signs 18 0x529692539560532053103210956260529231502192609160216021306120321060522150)) = box23881_15_gram3_run0 := by decide +kernel

private theorem box23881_15_gram3_run : box23881_15_gram2_left.bind (run row23881Orientation.signs 18 0x529692539560532053103210956260529231502192609160216021306120321060522150) = box23881_15_gram3_run0 :=
  box23881_15_gram3_run0_eq

def box23881_15_gram3 : Tree 12 := .close 18 0x529692539560532053103210956260529231502192609160216021306120321060522150
private theorem box23881_15_gram3_checked : box23881_15_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_15_gram3_run (by decide +kernel)

private def box23881_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_gram2_right.bind (run row23881Orientation.signs 6 0x213032102130321021606052))).map Grid.toRows)
private def box23881_15_gram4_run0 : Option (Grid 12) := box23881_15_gram4_run0Rows.map Grid.ofRows
private theorem box23881_15_gram4_run0_eq : (box23881_15_gram2_right.bind (run row23881Orientation.signs 6 0x213032102130321021606052)) = box23881_15_gram4_run0 := by decide +kernel

private theorem box23881_15_gram4_run : box23881_15_gram2_right.bind (run row23881Orientation.signs 6 0x213032102130321021606052) = box23881_15_gram4_run0 :=
  box23881_15_gram4_run0_eq

private def box23881_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_15_gram4_run0 0 0 1 11 (167673056665905) false).map Grid.toRows)
private def box23881_15_gram4_left : Option (Grid 12) := box23881_15_gram4_leftRows.map Grid.ofRows
private theorem box23881_15_gram4_left_eq : splitChild? row23881Orientation.signs box23881_15_gram4_run0 0 0 1 11 (167673056665905) false = box23881_15_gram4_left := by decide +kernel

private def box23881_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_15_gram4_run0 0 0 1 11 (167673056665905) true).map Grid.toRows)
private def box23881_15_gram4_right : Option (Grid 12) := box23881_15_gram4_rightRows.map Grid.ofRows
private theorem box23881_15_gram4_right_eq : splitChild? row23881Orientation.signs box23881_15_gram4_run0 0 0 1 11 (167673056665905) true = box23881_15_gram4_right := by decide +kernel

private def box23881_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_gram4_left.bind (run row23881Orientation.signs 32 0x63959563635232512130631053103210539621536352605250312130321053962160213063105310321021536052503121303210539621606310605250315396631061b5b621))).map Grid.toRows)
private def box23881_15_gram5_run0 : Option (Grid 12) := box23881_15_gram5_run0Rows.map Grid.ofRows
private theorem box23881_15_gram5_run0_eq : (box23881_15_gram4_left.bind (run row23881Orientation.signs 32 0x63959563635232512130631053103210539621536352605250312130321053962160213063105310321021536052503121303210539621606310605250315396631061b5b621)) = box23881_15_gram5_run0 := by decide +kernel

private def box23881_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_gram5_run0.bind (run row23881Orientation.signs 3 0x639595636352))).map Grid.toRows)
private def box23881_15_gram5_run32 : Option (Grid 12) := box23881_15_gram5_run32Rows.map Grid.ofRows
private theorem box23881_15_gram5_run32_eq : (box23881_15_gram5_run0.bind (run row23881Orientation.signs 3 0x639595636352)) = box23881_15_gram5_run32 := by decide +kernel

private theorem box23881_15_gram5_run : box23881_15_gram4_left.bind (run row23881Orientation.signs 35 0x63959563635232512130631053103210539621536352605250312130321053962160213063105310321021536052503121303210539621606310605250315396631061b5b621) = box23881_15_gram5_run32 :=
  run_from_eq row23881Orientation.signs 32 3 0x63959563635232512130631053103210539621536352605250312130321053962160213063105310321021536052503121303210539621606310605250315396631061b5b621 box23881_15_gram5_run0_eq (box23881_15_gram5_run32_eq)

def box23881_15_gram5 : Tree 12 := .close 35 0x63959563635232512130631053103210539621536352605250312130321053962160213063105310321021536052503121303210539621606310605250315396631061b5b621
private theorem box23881_15_gram5_checked : box23881_15_gram5.checkToFrom row23881Orientation.signs (fun _ => false) box23881_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box23881_15_gram5_run (by decide +kernel)

private def box23881_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_15_gram4_right.bind (run row23881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23881_15_gram6_run0 : Option (Grid 12) := box23881_15_gram6_run0Rows.map Grid.ofRows
private theorem box23881_15_gram6_run0_eq : (box23881_15_gram4_right.bind (run row23881Orientation.signs 1 0xb031)) = box23881_15_gram6_run0 := by decide +kernel

private theorem box23881_15_gram6_run : box23881_15_gram4_right.bind (run row23881Orientation.signs 1 0xb031) = box23881_15_gram6_run0 :=
  box23881_15_gram6_run0_eq

def box23881_15_gram6 : Tree 12 := .close 1 0xb031
private theorem box23881_15_gram6_checked : box23881_15_gram6.checkToFrom row23881Orientation.signs (fun _ => false) box23881_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box23881_15_gram6_run (by decide +kernel)

def box23881_15_gram4 : Tree 12 := .split 6 0x213032102130321021606052 1 11 (167673056665905) box23881_15_gram5 box23881_15_gram6
private theorem box23881_15_gram4_checked : box23881_15_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box23881_15_gram4_run box23881_15_gram4_left_eq box23881_15_gram4_right_eq box23881_15_gram5_checked box23881_15_gram6_checked

def box23881_15_gram2 : Tree 12 := .split 1 0x5021 0 5 (171001828956937) box23881_15_gram3 box23881_15_gram4
private theorem box23881_15_gram2_checked : box23881_15_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_15_gram2_run box23881_15_gram2_left_eq box23881_15_gram2_right_eq box23881_15_gram3_checked box23881_15_gram4_checked

def box23881_15_gram0 : Tree 12 := .split 5 0x21303210213032102160 1 11 (131702369670897) box23881_15_gram1 box23881_15_gram2
private theorem box23881_15_gram0_checked : box23881_15_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_15_start = true :=
  Tree.checkToFrom_split_eq box23881_15_gram0_run box23881_15_gram0_left_eq box23881_15_gram0_right_eq box23881_15_gram1_checked box23881_15_gram2_checked

def box23881_15 : CoherenceTree 12 := .box box23881_15_gram0

theorem box23881_15_checked : box23881_15.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23881_15_gram0)
    box23881_15_start_eq box23881_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

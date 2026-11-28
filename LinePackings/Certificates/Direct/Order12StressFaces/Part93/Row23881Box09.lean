module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23881_9_start : Option (Grid 12) := box23881_9_startRows.map Grid.ofRows
private theorem box23881_9_start_eq : (some (angleStart row23881Pattern row23881Cuts (207112806300908, 207482242207841))) = box23881_9_start := by decide +kernel

private def box23881_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_start.bind (run row23881Orientation.signs 11 0x60525021213032102130321021303210213032102160))).map Grid.toRows)
private def box23881_9_gram0_run0 : Option (Grid 12) := box23881_9_gram0_run0Rows.map Grid.ofRows
private theorem box23881_9_gram0_run0_eq : (box23881_9_start.bind (run row23881Orientation.signs 11 0x60525021213032102130321021303210213032102160)) = box23881_9_gram0_run0 := by decide +kernel

private theorem box23881_9_gram0_run : box23881_9_start.bind (run row23881Orientation.signs 11 0x60525021213032102130321021303210213032102160) = box23881_9_gram0_run0 :=
  box23881_9_gram0_run0_eq

private def box23881_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_9_gram0_run0 0 0 1 11 (130732376283110) false).map Grid.toRows)
private def box23881_9_gram0_left : Option (Grid 12) := box23881_9_gram0_leftRows.map Grid.ofRows
private theorem box23881_9_gram0_left_eq : splitChild? row23881Orientation.signs box23881_9_gram0_run0 0 0 1 11 (130732376283110) false = box23881_9_gram0_left := by decide +kernel

private def box23881_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_9_gram0_run0 0 0 1 11 (130732376283110) true).map Grid.toRows)
private def box23881_9_gram0_right : Option (Grid 12) := box23881_9_gram0_rightRows.map Grid.ofRows
private theorem box23881_9_gram0_right_eq : splitChild? row23881Orientation.signs box23881_9_gram0_run0 0 0 1 11 (130732376283110) true = box23881_9_gram0_right := by decide +kernel

private def box23881_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_gram0_left.bind (run row23881Orientation.signs 16 0x53212130321053962153635232515396635221303210539663522130321021b5))).map Grid.toRows)
private def box23881_9_gram1_run0 : Option (Grid 12) := box23881_9_gram1_run0Rows.map Grid.ofRows
private theorem box23881_9_gram1_run0_eq : (box23881_9_gram0_left.bind (run row23881Orientation.signs 16 0x53212130321053962153635232515396635221303210539663522130321021b5)) = box23881_9_gram1_run0 := by decide +kernel

private theorem box23881_9_gram1_run : box23881_9_gram0_left.bind (run row23881Orientation.signs 16 0x53212130321053962153635232515396635221303210539663522130321021b5) = box23881_9_gram1_run0 :=
  box23881_9_gram1_run0_eq

def box23881_9_gram1 : Tree 12 := .close 16 0x53212130321053962153635232515396635221303210539663522130321021b5
private theorem box23881_9_gram1_checked : box23881_9_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_9_gram1_run (by decide +kernel)

private def box23881_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_gram0_right.bind (run row23881Orientation.signs 11 0x50212130321021602130321060525021216021303210))).map Grid.toRows)
private def box23881_9_gram2_run0 : Option (Grid 12) := box23881_9_gram2_run0Rows.map Grid.ofRows
private theorem box23881_9_gram2_run0_eq : (box23881_9_gram0_right.bind (run row23881Orientation.signs 11 0x50212130321021602130321060525021216021303210)) = box23881_9_gram2_run0 := by decide +kernel

private theorem box23881_9_gram2_run : box23881_9_gram0_right.bind (run row23881Orientation.signs 11 0x50212130321021602130321060525021216021303210) = box23881_9_gram2_run0 :=
  box23881_9_gram2_run0_eq

private def box23881_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_9_gram2_run0 0 0 0 5 (167815125226491) false).map Grid.toRows)
private def box23881_9_gram2_left : Option (Grid 12) := box23881_9_gram2_leftRows.map Grid.ofRows
private theorem box23881_9_gram2_left_eq : splitChild? row23881Orientation.signs box23881_9_gram2_run0 0 0 0 5 (167815125226491) false = box23881_9_gram2_left := by decide +kernel

private def box23881_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_9_gram2_run0 0 0 0 5 (167815125226491) true).map Grid.toRows)
private def box23881_9_gram2_right : Option (Grid 12) := box23881_9_gram2_rightRows.map Grid.ofRows
private theorem box23881_9_gram2_right_eq : splitChild? row23881Orientation.signs box23881_9_gram2_run0 0 0 0 5 (167815125226491) true = box23881_9_gram2_right := by decide +kernel

private def box23881_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_gram2_left.bind (run row23881Orientation.signs 28 0x9265925395623251923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150))).map Grid.toRows)
private def box23881_9_gram3_run0 : Option (Grid 12) := box23881_9_gram3_run0Rows.map Grid.ofRows
private theorem box23881_9_gram3_run0_eq : (box23881_9_gram2_left.bind (run row23881Orientation.signs 28 0x9265925395623251923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150)) = box23881_9_gram3_run0 := by decide +kernel

private theorem box23881_9_gram3_run : box23881_9_gram2_left.bind (run row23881Orientation.signs 28 0x9265925395623251923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150) = box23881_9_gram3_run0 :=
  box23881_9_gram3_run0_eq

def box23881_9_gram3 : Tree 12 := .close 28 0x9265925395623251923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150
private theorem box23881_9_gram3_checked : box23881_9_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_9_gram3_run (by decide +kernel)

private def box23881_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_gram2_right.bind (run row23881Orientation.signs 32 0x5396635253103210539663525031216021303210539663526052503121605396635260525031531032105396635250312130539663525396635232105396635221303210539663522130321021303210216060525310))).map Grid.toRows)
private def box23881_9_gram4_run0 : Option (Grid 12) := box23881_9_gram4_run0Rows.map Grid.ofRows
private theorem box23881_9_gram4_run0_eq : (box23881_9_gram2_right.bind (run row23881Orientation.signs 32 0x5396635253103210539663525031216021303210539663526052503121605396635260525031531032105396635250312130539663525396635232105396635221303210539663522130321021303210216060525310)) = box23881_9_gram4_run0 := by decide +kernel

private def box23881_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_gram4_run0.bind (run row23881Orientation.signs 11 0x53966352531032105396635250312160213032105396))).map Grid.toRows)
private def box23881_9_gram4_run32 : Option (Grid 12) := box23881_9_gram4_run32Rows.map Grid.ofRows
private theorem box23881_9_gram4_run32_eq : (box23881_9_gram4_run0.bind (run row23881Orientation.signs 11 0x53966352531032105396635250312160213032105396)) = box23881_9_gram4_run32 := by decide +kernel

private theorem box23881_9_gram4_run : box23881_9_gram2_right.bind (run row23881Orientation.signs 43 0x5396635253103210539663525031216021303210539663526052503121605396635260525031531032105396635250312130539663525396635232105396635221303210539663522130321021303210216060525310) = box23881_9_gram4_run32 :=
  run_from_eq row23881Orientation.signs 32 11 0x5396635253103210539663525031216021303210539663526052503121605396635260525031531032105396635250312130539663525396635232105396635221303210539663522130321021303210216060525310 box23881_9_gram4_run0_eq (box23881_9_gram4_run32_eq)

private def box23881_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_9_gram4_run32 0 0 1 11 (169087293367369) false).map Grid.toRows)
private def box23881_9_gram4_left : Option (Grid 12) := box23881_9_gram4_leftRows.map Grid.ofRows
private theorem box23881_9_gram4_left_eq : splitChild? row23881Orientation.signs box23881_9_gram4_run32 0 0 1 11 (169087293367369) false = box23881_9_gram4_left := by decide +kernel

private def box23881_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_9_gram4_run32 0 0 1 11 (169087293367369) true).map Grid.toRows)
private def box23881_9_gram4_right : Option (Grid 12) := box23881_9_gram4_rightRows.map Grid.ofRows
private theorem box23881_9_gram4_right_eq : splitChild? row23881Orientation.signs box23881_9_gram4_run32 0 0 1 11 (169087293367369) true = box23881_9_gram4_right := by decide +kernel

private def box23881_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_gram4_left.bind (run row23881Orientation.signs 20 0x503153966352531032105396215350312130631053103210539661b52153635260525031b6212130))).map Grid.toRows)
private def box23881_9_gram5_run0 : Option (Grid 12) := box23881_9_gram5_run0Rows.map Grid.ofRows
private theorem box23881_9_gram5_run0_eq : (box23881_9_gram4_left.bind (run row23881Orientation.signs 20 0x503153966352531032105396215350312130631053103210539661b52153635260525031b6212130)) = box23881_9_gram5_run0 := by decide +kernel

private theorem box23881_9_gram5_run : box23881_9_gram4_left.bind (run row23881Orientation.signs 20 0x503153966352531032105396215350312130631053103210539661b52153635260525031b6212130) = box23881_9_gram5_run0 :=
  box23881_9_gram5_run0_eq

def box23881_9_gram5 : Tree 12 := .close 20 0x503153966352531032105396215350312130631053103210539661b52153635260525031b6212130
private theorem box23881_9_gram5_checked : box23881_9_gram5.checkToFrom row23881Orientation.signs (fun _ => false) box23881_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box23881_9_gram5_run (by decide +kernel)

private def box23881_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_9_gram4_right.bind (run row23881Orientation.signs 7 0xb531539663523210539621536352))).map Grid.toRows)
private def box23881_9_gram6_run0 : Option (Grid 12) := box23881_9_gram6_run0Rows.map Grid.ofRows
private theorem box23881_9_gram6_run0_eq : (box23881_9_gram4_right.bind (run row23881Orientation.signs 7 0xb531539663523210539621536352)) = box23881_9_gram6_run0 := by decide +kernel

private theorem box23881_9_gram6_run : box23881_9_gram4_right.bind (run row23881Orientation.signs 7 0xb531539663523210539621536352) = box23881_9_gram6_run0 :=
  box23881_9_gram6_run0_eq

def box23881_9_gram6 : Tree 12 := .close 7 0xb531539663523210539621536352
private theorem box23881_9_gram6_checked : box23881_9_gram6.checkToFrom row23881Orientation.signs (fun _ => false) box23881_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box23881_9_gram6_run (by decide +kernel)

def box23881_9_gram4 : Tree 12 := .split 43 0x5396635253103210539663525031216021303210539663526052503121605396635260525031531032105396635250312130539663525396635232105396635221303210539663522130321021303210216060525310 1 11 (169087293367369) box23881_9_gram5 box23881_9_gram6
private theorem box23881_9_gram4_checked : box23881_9_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box23881_9_gram4_run box23881_9_gram4_left_eq box23881_9_gram4_right_eq box23881_9_gram5_checked box23881_9_gram6_checked

def box23881_9_gram2 : Tree 12 := .split 11 0x50212130321021602130321060525021216021303210 0 5 (167815125226491) box23881_9_gram3 box23881_9_gram4
private theorem box23881_9_gram2_checked : box23881_9_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_9_gram2_run box23881_9_gram2_left_eq box23881_9_gram2_right_eq box23881_9_gram3_checked box23881_9_gram4_checked

def box23881_9_gram0 : Tree 12 := .split 11 0x60525021213032102130321021303210213032102160 1 11 (130732376283110) box23881_9_gram1 box23881_9_gram2
private theorem box23881_9_gram0_checked : box23881_9_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_9_start = true :=
  Tree.checkToFrom_split_eq box23881_9_gram0_run box23881_9_gram0_left_eq box23881_9_gram0_right_eq box23881_9_gram1_checked box23881_9_gram2_checked

def box23881_9 : CoherenceTree 12 := .box box23881_9_gram0

theorem box23881_9_checked : box23881_9.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23881_9_gram0)
    box23881_9_start_eq box23881_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

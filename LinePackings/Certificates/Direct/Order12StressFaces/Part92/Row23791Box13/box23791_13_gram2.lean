module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.Bounds

/-! # Gram checks for row 23791 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram1_left.bind (run row23791Orientation.signs 20 0x21303210607270627681876171808761806160726152768171802130762032102160807287207120))).map Grid.toRows)
private def box23791_13_gram2_run0 : Option (Grid 12) := box23791_13_gram2_run0Rows.map Grid.ofRows
private theorem box23791_13_gram2_run0_eq : (box23791_13_gram1_left.bind (run row23791Orientation.signs 20 0x21303210607270627681876171808761806160726152768171802130762032102160807287207120)) = box23791_13_gram2_run0 := by decide +kernel

private theorem box23791_13_gram2_run : box23791_13_gram1_left.bind (run row23791Orientation.signs 20 0x21303210607270627681876171808761806160726152768171802130762032102160807287207120) = box23791_13_gram2_run0 :=
  box23791_13_gram2_run0_eq

private def box23791_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram2_run0 0 0 1 2 (89038830488798) false).map Grid.toRows)
private def box23791_13_gram2_left : Option (Grid 12) := box23791_13_gram2_leftRows.map Grid.ofRows
private theorem box23791_13_gram2_left_eq : splitChild? row23791Orientation.signs box23791_13_gram2_run0 0 0 1 2 (89038830488798) false = box23791_13_gram2_left := by decide +kernel

private def box23791_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram2_run0 0 0 1 2 (89038830488798) true).map Grid.toRows)
private def box23791_13_gram2_right : Option (Grid 12) := box23791_13_gram2_rightRows.map Grid.ofRows
private theorem box23791_13_gram2_right_eq : splitChild? row23791Orientation.signs box23791_13_gram2_run0 0 0 1 2 (89038830488798) true = box23791_13_gram2_right := by decide +kernel

private def box23791_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram2_left.bind (run row23791Orientation.signs 32 0xa396a37673827681a67173517180872076206310a697a1767182708260727681826180617180618081602160a6976052768187618061502171809760216076206120))).map Grid.toRows)
private def box23791_13_gram3_run0 : Option (Grid 12) := box23791_13_gram3_run0Rows.map Grid.ofRows
private theorem box23791_13_gram3_run0_eq : (box23791_13_gram2_left.bind (run row23791Orientation.signs 32 0xa396a37673827681a67173517180872076206310a697a1767182708260727681826180617180618081602160a6976052768187618061502171809760216076206120)) = box23791_13_gram3_run0 := by decide +kernel

private def box23791_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram3_run0.bind (run row23791Orientation.signs 1 0xa396))).map Grid.toRows)
private def box23791_13_gram3_run32 : Option (Grid 12) := box23791_13_gram3_run32Rows.map Grid.ofRows
private theorem box23791_13_gram3_run32_eq : (box23791_13_gram3_run0.bind (run row23791Orientation.signs 1 0xa396)) = box23791_13_gram3_run32 := by decide +kernel

private theorem box23791_13_gram3_run : box23791_13_gram2_left.bind (run row23791Orientation.signs 33 0xa396a37673827681a67173517180872076206310a697a1767182708260727681826180617180618081602160a6976052768187618061502171809760216076206120) = box23791_13_gram3_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0xa396a37673827681a67173517180872076206310a697a1767182708260727681826180617180618081602160a6976052768187618061502171809760216076206120 box23791_13_gram3_run0_eq (box23791_13_gram3_run32_eq)

def box23791_13_gram3 : Tree 12 := .close 33 0xa396a37673827681a67173517180872076206310a697a1767182708260727681826180617180618081602160a6976052768187618061502171809760216076206120
private theorem box23791_13_gram3_checked : box23791_13_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram3_run (by decide +kernel)

private def box23791_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram2_right.bind (run row23791Orientation.signs 6 0x816261528132213082103210))).map Grid.toRows)
private def box23791_13_gram4_run0 : Option (Grid 12) := box23791_13_gram4_run0Rows.map Grid.ofRows
private theorem box23791_13_gram4_run0_eq : (box23791_13_gram2_right.bind (run row23791Orientation.signs 6 0x816261528132213082103210)) = box23791_13_gram4_run0 := by decide +kernel

private theorem box23791_13_gram4_run : box23791_13_gram2_right.bind (run row23791Orientation.signs 6 0x816261528132213082103210) = box23791_13_gram4_run0 :=
  box23791_13_gram4_run0_eq

def box23791_13_gram4 : Tree 12 := .close 6 0x816261528132213082103210
private theorem box23791_13_gram4_checked : box23791_13_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram4_run (by decide +kernel)

def box23791_13_gram2 : Tree 12 := .split 20 0x21303210607270627681876171808761806160726152768171802130762032102160807287207120 1 2 (89038830488798) box23791_13_gram3 box23791_13_gram4
theorem box23791_13_gram2_checked : box23791_13_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram2_run box23791_13_gram2_left_eq box23791_13_gram2_right_eq box23791_13_gram3_checked box23791_13_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

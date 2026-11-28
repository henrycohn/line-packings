module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27690 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27690_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27690Pattern row27690Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27690_0_start : Option (Grid 12) := box27690_0_startRows.map Grid.ofRows
private theorem box27690_0_start_eq : (some (angleStart row27690Pattern row27690Cuts (203787883138514, 205265626766245))) = box27690_0_start := by decide +kernel

private def box27690_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_0_start.bind (run row27690Orientation.signs 13 0x80516385508363518051b3a973a996b7b497618597b450845481))).map Grid.toRows)
private def box27690_0_gram0_run0 : Option (Grid 12) := box27690_0_gram0_run0Rows.map Grid.ofRows
private theorem box27690_0_gram0_run0_eq : (box27690_0_start.bind (run row27690Orientation.signs 13 0x80516385508363518051b3a973a996b7b497618597b450845481)) = box27690_0_gram0_run0 := by decide +kernel

private theorem box27690_0_gram0_run : box27690_0_start.bind (run row27690Orientation.signs 13 0x80516385508363518051b3a973a996b7b497618597b450845481) = box27690_0_gram0_run0 :=
  box27690_0_gram0_run0_eq

private def box27690_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_0_gram0_run0 0 0 3 11 (-122437440162847) false).map Grid.toRows)
private def box27690_0_gram0_left : Option (Grid 12) := box27690_0_gram0_leftRows.map Grid.ofRows
private theorem box27690_0_gram0_left_eq : splitChild? row27690Orientation.signs box27690_0_gram0_run0 0 0 3 11 (-122437440162847) false = box27690_0_gram0_left := by decide +kernel

private def box27690_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_0_gram0_run0 0 0 3 11 (-122437440162847) true).map Grid.toRows)
private def box27690_0_gram0_right : Option (Grid 12) := box27690_0_gram0_rightRows.map Grid.ofRows
private theorem box27690_0_gram0_right_eq : splitChild? row27690Orientation.signs box27690_0_gram0_run0 0 0 3 11 (-122437440162847) true = box27690_0_gram0_right := by decide +kernel

private def box27690_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_0_gram0_left.bind (run row27690Orientation.signs 22 0x76b24031b49063b996b795b6437597a375a396b7b2767685738597b497a375a3738575ba43b975b8b583b083))).map Grid.toRows)
private def box27690_0_gram1_run0 : Option (Grid 12) := box27690_0_gram1_run0Rows.map Grid.ofRows
private theorem box27690_0_gram1_run0_eq : (box27690_0_gram0_left.bind (run row27690Orientation.signs 22 0x76b24031b49063b996b795b6437597a375a396b7b2767685738597b497a375a3738575ba43b975b8b583b083)) = box27690_0_gram1_run0 := by decide +kernel

private theorem box27690_0_gram1_run : box27690_0_gram0_left.bind (run row27690Orientation.signs 22 0x76b24031b49063b996b795b6437597a375a396b7b2767685738597b497a375a3738575ba43b975b8b583b083) = box27690_0_gram1_run0 :=
  box27690_0_gram1_run0_eq

private def box27690_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_0_gram1_run0 0 0 3 11 (-163851533464546) false).map Grid.toRows)
private def box27690_0_gram1_left : Option (Grid 12) := box27690_0_gram1_leftRows.map Grid.ofRows
private theorem box27690_0_gram1_left_eq : splitChild? row27690Orientation.signs box27690_0_gram1_run0 0 0 3 11 (-163851533464546) false = box27690_0_gram1_left := by decide +kernel

private def box27690_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_0_gram1_run0 0 0 3 11 (-163851533464546) true).map Grid.toRows)
private def box27690_0_gram1_right : Option (Grid 12) := box27690_0_gram1_rightRows.map Grid.ofRows
private theorem box27690_0_gram1_right_eq : splitChild? row27690Orientation.signs box27690_0_gram1_run0 0 0 3 11 (-163851533464546) true = box27690_0_gram1_right := by decide +kernel

private def box27690_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_0_gram1_left.bind (run row27690Orientation.signs 32 0xb42042b7b4a7b27676a3b083a673a473a65376b2403173b963b943b9a3b873b8a4b7b397b27696857685437597b497a395a375a39573a453954153415431b49043b9a3b873b8918698b3b083))).map Grid.toRows)
private def box27690_0_gram2_run0 : Option (Grid 12) := box27690_0_gram2_run0Rows.map Grid.ofRows
private theorem box27690_0_gram2_run0_eq : (box27690_0_gram1_left.bind (run row27690Orientation.signs 32 0xb42042b7b4a7b27676a3b083a673a473a65376b2403173b963b943b9a3b873b8a4b7b397b27696857685437597b497a395a375a39573a453954153415431b49043b9a3b873b8918698b3b083)) = box27690_0_gram2_run0 := by decide +kernel

private def box27690_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_0_gram2_run0.bind (run row27690Orientation.signs 6 0xb42042b7b4a7b27676a3b083))).map Grid.toRows)
private def box27690_0_gram2_run32 : Option (Grid 12) := box27690_0_gram2_run32Rows.map Grid.ofRows
private theorem box27690_0_gram2_run32_eq : (box27690_0_gram2_run0.bind (run row27690Orientation.signs 6 0xb42042b7b4a7b27676a3b083)) = box27690_0_gram2_run32 := by decide +kernel

private theorem box27690_0_gram2_run : box27690_0_gram1_left.bind (run row27690Orientation.signs 38 0xb42042b7b4a7b27676a3b083a673a473a65376b2403173b963b943b9a3b873b8a4b7b397b27696857685437597b497a395a375a39573a453954153415431b49043b9a3b873b8918698b3b083) = box27690_0_gram2_run32 :=
  run_from_eq row27690Orientation.signs 32 6 0xb42042b7b4a7b27676a3b083a673a473a65376b2403173b963b943b9a3b873b8a4b7b397b27696857685437597b497a395a375a39573a453954153415431b49043b9a3b873b8918698b3b083 box27690_0_gram2_run0_eq (box27690_0_gram2_run32_eq)

def box27690_0_gram2 : Tree 12 := .close 38 0xb42042b7b4a7b27676a3b083a673a473a65376b2403173b963b943b9a3b873b8a4b7b397b27696857685437597b497a395a375a39573a453954153415431b49043b9a3b873b8918698b3b083
private theorem box27690_0_gram2_checked : box27690_0_gram2.checkToFrom row27690Orientation.signs (fun _ => false) box27690_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27690_0_gram2_run (by decide +kernel)

private def box27690_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_0_gram1_right.bind (run row27690Orientation.signs 27 0xa37673a5a365a6737563a65376b263b953a995b6b27673856385b37596a376a375a3a65376b285ba63b9a3b873b896b7b27676b3b573))).map Grid.toRows)
private def box27690_0_gram3_run0 : Option (Grid 12) := box27690_0_gram3_run0Rows.map Grid.ofRows
private theorem box27690_0_gram3_run0_eq : (box27690_0_gram1_right.bind (run row27690Orientation.signs 27 0xa37673a5a365a6737563a65376b263b953a995b6b27673856385b37596a376a375a3a65376b285ba63b9a3b873b896b7b27676b3b573)) = box27690_0_gram3_run0 := by decide +kernel

private theorem box27690_0_gram3_run : box27690_0_gram1_right.bind (run row27690Orientation.signs 27 0xa37673a5a365a6737563a65376b263b953a995b6b27673856385b37596a376a375a3a65376b285ba63b9a3b873b896b7b27676b3b573) = box27690_0_gram3_run0 :=
  box27690_0_gram3_run0_eq

def box27690_0_gram3 : Tree 12 := .close 27 0xa37673a5a365a6737563a65376b263b953a995b6b27673856385b37596a376a375a3a65376b285ba63b9a3b873b896b7b27676b3b573
private theorem box27690_0_gram3_checked : box27690_0_gram3.checkToFrom row27690Orientation.signs (fun _ => false) box27690_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27690_0_gram3_run (by decide +kernel)

def box27690_0_gram1 : Tree 12 := .split 22 0x76b24031b49063b996b795b6437597a375a396b7b2767685738597b497a375a3738575ba43b975b8b583b083 3 11 (-163851533464546) box27690_0_gram2 box27690_0_gram3
private theorem box27690_0_gram1_checked : box27690_0_gram1.checkToFrom row27690Orientation.signs (fun _ => false) box27690_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27690_0_gram1_run box27690_0_gram1_left_eq box27690_0_gram1_right_eq box27690_0_gram2_checked box27690_0_gram3_checked

private def box27690_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_0_gram0_right.bind (run row27690Orientation.signs 10 0x73b57385b56375ba63a9b5a67586a6b3a65363b9))).map Grid.toRows)
private def box27690_0_gram4_run0 : Option (Grid 12) := box27690_0_gram4_run0Rows.map Grid.ofRows
private theorem box27690_0_gram4_run0_eq : (box27690_0_gram0_right.bind (run row27690Orientation.signs 10 0x73b57385b56375ba63a9b5a67586a6b3a65363b9)) = box27690_0_gram4_run0 := by decide +kernel

private theorem box27690_0_gram4_run : box27690_0_gram0_right.bind (run row27690Orientation.signs 10 0x73b57385b56375ba63a9b5a67586a6b3a65363b9) = box27690_0_gram4_run0 :=
  box27690_0_gram4_run0_eq

def box27690_0_gram4 : Tree 12 := .close 10 0x73b57385b56375ba63a9b5a67586a6b3a65363b9
private theorem box27690_0_gram4_checked : box27690_0_gram4.checkToFrom row27690Orientation.signs (fun _ => false) box27690_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27690_0_gram4_run (by decide +kernel)

def box27690_0_gram0 : Tree 12 := .split 13 0x80516385508363518051b3a973a996b7b497618597b450845481 3 11 (-122437440162847) box27690_0_gram1 box27690_0_gram4
private theorem box27690_0_gram0_checked : box27690_0_gram0.checkToFrom row27690Orientation.signs (fun _ => false) box27690_0_start = true :=
  Tree.checkToFrom_split_eq box27690_0_gram0_run box27690_0_gram0_left_eq box27690_0_gram0_right_eq box27690_0_gram1_checked box27690_0_gram4_checked

def box27690_0 : CoherenceTree 12 := .box box27690_0_gram0

theorem box27690_0_checked : box27690_0.withAngles row27690Pattern row27690Orientation.signs row27690Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27690Pattern) (s := row27690Orientation.signs) (cuts := row27690Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27690_0_gram0)
    box27690_0_start_eq box27690_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

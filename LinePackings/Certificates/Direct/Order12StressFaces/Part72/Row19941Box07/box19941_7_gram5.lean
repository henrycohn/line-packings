module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_7_gram5_run0 : Option (Grid 12) := box19941_7_gram5_run0Rows.map Grid.ofRows
private theorem box19941_7_gram5_run0_eq : (box19941_7_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_7_gram5_run0 := by decide +kernel

private theorem box19941_7_gram5_run : box19941_7_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_7_gram5_run0 :=
  box19941_7_gram5_run0_eq

private def box19941_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram5_run0 0 0 4 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram5_left : Option (Grid 12) := box19941_7_gram5_leftRows.map Grid.ofRows
private theorem box19941_7_gram5_left_eq : splitChild? row19941Orientation.signs box19941_7_gram5_run0 0 0 4 11 (64341176766531) false = box19941_7_gram5_left := by decide +kernel

private def box19941_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram5_run0 0 0 4 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram5_right : Option (Grid 12) := box19941_7_gram5_rightRows.map Grid.ofRows
private theorem box19941_7_gram5_right_eq : splitChild? row19941Orientation.signs box19941_7_gram5_run0 0 0 4 11 (64341176766531) true = box19941_7_gram5_right := by decide +kernel

private theorem box19941_7_gram6_run : box19941_7_gram5_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram5_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram5_left

private def box19941_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram5_left 0 0 1 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram6_left : Option (Grid 12) := box19941_7_gram6_leftRows.map Grid.ofRows
private theorem box19941_7_gram6_left_eq : splitChild? row19941Orientation.signs box19941_7_gram5_left 0 0 1 11 (40853768433245) false = box19941_7_gram6_left := by decide +kernel

private def box19941_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram5_left 0 0 1 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram6_right : Option (Grid 12) := box19941_7_gram6_rightRows.map Grid.ofRows
private theorem box19941_7_gram6_right_eq : splitChild? row19941Orientation.signs box19941_7_gram5_left 0 0 1 11 (40853768433245) true = box19941_7_gram6_right := by decide +kernel

private def box19941_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram6_left.bind (run row19941Orientation.signs 9 0x705175baa5b174baa1b4b652b251b731b031))).map Grid.toRows)
private def box19941_7_gram7_run0 : Option (Grid 12) := box19941_7_gram7_run0Rows.map Grid.ofRows
private theorem box19941_7_gram7_run0_eq : (box19941_7_gram6_left.bind (run row19941Orientation.signs 9 0x705175baa5b174baa1b4b652b251b731b031)) = box19941_7_gram7_run0 := by decide +kernel

private theorem box19941_7_gram7_run : box19941_7_gram6_left.bind (run row19941Orientation.signs 9 0x705175baa5b174baa1b4b652b251b731b031) = box19941_7_gram7_run0 :=
  box19941_7_gram7_run0_eq

private def box19941_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram7_run0 0 0 3 11 (-181778218432960) false).map Grid.toRows)
private def box19941_7_gram7_left : Option (Grid 12) := box19941_7_gram7_leftRows.map Grid.ofRows
private theorem box19941_7_gram7_left_eq : splitChild? row19941Orientation.signs box19941_7_gram7_run0 0 0 3 11 (-181778218432960) false = box19941_7_gram7_left := by decide +kernel

private def box19941_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram7_run0 0 0 3 11 (-181778218432960) true).map Grid.toRows)
private def box19941_7_gram7_right : Option (Grid 12) := box19941_7_gram7_rightRows.map Grid.ofRows
private theorem box19941_7_gram7_right_eq : splitChild? row19941Orientation.signs box19941_7_gram7_run0 0 0 3 11 (-181778218432960) true = box19941_7_gram7_right := by decide +kernel

private def box19941_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram7_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram8_run0 : Option (Grid 12) := box19941_7_gram8_run0Rows.map Grid.ofRows
private theorem box19941_7_gram8_run0_eq : (box19941_7_gram7_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram8_run0 := by decide +kernel

private theorem box19941_7_gram8_run : box19941_7_gram7_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram8_run0 :=
  box19941_7_gram8_run0_eq

def box19941_7_gram8 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram8_checked : box19941_7_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram8_run (by decide +kernel)

private def box19941_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram7_right.bind (run row19941Orientation.signs 3 0xb07370b1b073))).map Grid.toRows)
private def box19941_7_gram9_run0 : Option (Grid 12) := box19941_7_gram9_run0Rows.map Grid.ofRows
private theorem box19941_7_gram9_run0_eq : (box19941_7_gram7_right.bind (run row19941Orientation.signs 3 0xb07370b1b073)) = box19941_7_gram9_run0 := by decide +kernel

private theorem box19941_7_gram9_run : box19941_7_gram7_right.bind (run row19941Orientation.signs 3 0xb07370b1b073) = box19941_7_gram9_run0 :=
  box19941_7_gram9_run0_eq

private def box19941_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram9_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram9_left : Option (Grid 12) := box19941_7_gram9_leftRows.map Grid.ofRows
private theorem box19941_7_gram9_left_eq : splitChild? row19941Orientation.signs box19941_7_gram9_run0 0 0 4 11 (40853768433245) false = box19941_7_gram9_left := by decide +kernel

private def box19941_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram9_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram9_right : Option (Grid 12) := box19941_7_gram9_rightRows.map Grid.ofRows
private theorem box19941_7_gram9_right_eq : splitChild? row19941Orientation.signs box19941_7_gram9_run0 0 0 4 11 (40853768433245) true = box19941_7_gram9_right := by decide +kernel

private def box19941_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram9_left.bind (run row19941Orientation.signs 1 0x40b1))).map Grid.toRows)
private def box19941_7_gram10_run0 : Option (Grid 12) := box19941_7_gram10_run0Rows.map Grid.ofRows
private theorem box19941_7_gram10_run0_eq : (box19941_7_gram9_left.bind (run row19941Orientation.signs 1 0x40b1)) = box19941_7_gram10_run0 := by decide +kernel

private theorem box19941_7_gram10_run : box19941_7_gram9_left.bind (run row19941Orientation.signs 1 0x40b1) = box19941_7_gram10_run0 :=
  box19941_7_gram10_run0_eq

private def box19941_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram10_run0 0 0 3 11 (-170034514266317) false).map Grid.toRows)
private def box19941_7_gram10_left : Option (Grid 12) := box19941_7_gram10_leftRows.map Grid.ofRows
private theorem box19941_7_gram10_left_eq : splitChild? row19941Orientation.signs box19941_7_gram10_run0 0 0 3 11 (-170034514266317) false = box19941_7_gram10_left := by decide +kernel

private def box19941_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram10_run0 0 0 3 11 (-170034514266317) true).map Grid.toRows)
private def box19941_7_gram10_right : Option (Grid 12) := box19941_7_gram10_rightRows.map Grid.ofRows
private theorem box19941_7_gram10_right_eq : splitChild? row19941Orientation.signs box19941_7_gram10_run0 0 0 3 11 (-170034514266317) true = box19941_7_gram10_right := by decide +kernel

private def box19941_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram10_left.bind (run row19941Orientation.signs 18 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b1b671b731b031))).map Grid.toRows)
private def box19941_7_gram11_run0 : Option (Grid 12) := box19941_7_gram11_run0Rows.map Grid.ofRows
private theorem box19941_7_gram11_run0_eq : (box19941_7_gram10_left.bind (run row19941Orientation.signs 18 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b1b671b731b031)) = box19941_7_gram11_run0 := by decide +kernel

private theorem box19941_7_gram11_run : box19941_7_gram10_left.bind (run row19941Orientation.signs 18 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b1b671b731b031) = box19941_7_gram11_run0 :=
  box19941_7_gram11_run0_eq

def box19941_7_gram11 : Tree 12 := .close 18 0x8496869464b1b671867184b0612061b460b487b381b3b073215364b153b1b671b731b031
private theorem box19941_7_gram11_checked : box19941_7_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram11_run (by decide +kernel)

private def box19941_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram10_right.bind (run row19941Orientation.signs 4 0x8173b07370b187b3))).map Grid.toRows)
private def box19941_7_gram12_run0 : Option (Grid 12) := box19941_7_gram12_run0Rows.map Grid.ofRows
private theorem box19941_7_gram12_run0_eq : (box19941_7_gram10_right.bind (run row19941Orientation.signs 4 0x8173b07370b187b3)) = box19941_7_gram12_run0 := by decide +kernel

private theorem box19941_7_gram12_run : box19941_7_gram10_right.bind (run row19941Orientation.signs 4 0x8173b07370b187b3) = box19941_7_gram12_run0 :=
  box19941_7_gram12_run0_eq

private def box19941_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram12_run0 0 0 1 11 (29110064266602) false).map Grid.toRows)
private def box19941_7_gram12_left : Option (Grid 12) := box19941_7_gram12_leftRows.map Grid.ofRows
private theorem box19941_7_gram12_left_eq : splitChild? row19941Orientation.signs box19941_7_gram12_run0 0 0 1 11 (29110064266602) false = box19941_7_gram12_left := by decide +kernel

private def box19941_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram12_run0 0 0 1 11 (29110064266602) true).map Grid.toRows)
private def box19941_7_gram12_right : Option (Grid 12) := box19941_7_gram12_rightRows.map Grid.ofRows
private theorem box19941_7_gram12_right_eq : splitChild? row19941Orientation.signs box19941_7_gram12_run0 0 0 1 11 (29110064266602) true = box19941_7_gram12_right := by decide +kernel

private def box19941_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram12_left.bind (run row19941Orientation.signs 24 0x8640649884968694605264b1b671502186b084b021306120321061b460b42153b65264b153b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_7_gram13_run0 : Option (Grid 12) := box19941_7_gram13_run0Rows.map Grid.ofRows
private theorem box19941_7_gram13_run0_eq : (box19941_7_gram12_left.bind (run row19941Orientation.signs 24 0x8640649884968694605264b1b671502186b084b021306120321061b460b42153b65264b153b140b1b671b251b731b031)) = box19941_7_gram13_run0 := by decide +kernel

private theorem box19941_7_gram13_run : box19941_7_gram12_left.bind (run row19941Orientation.signs 24 0x8640649884968694605264b1b671502186b084b021306120321061b460b42153b65264b153b140b1b671b251b731b031) = box19941_7_gram13_run0 :=
  box19941_7_gram13_run0_eq

def box19941_7_gram13 : Tree 12 := .close 24 0x8640649884968694605264b1b671502186b084b021306120321061b460b42153b65264b153b140b1b671b251b731b031
private theorem box19941_7_gram13_checked : box19941_7_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram13_run (by decide +kernel)

private def box19941_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram12_right.bind (run row19941Orientation.signs 18 0x8496869464b1867184b0612061b460b481b32153605264b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_7_gram14_run0 : Option (Grid 12) := box19941_7_gram14_run0Rows.map Grid.ofRows
private theorem box19941_7_gram14_run0_eq : (box19941_7_gram12_right.bind (run row19941Orientation.signs 18 0x8496869464b1867184b0612061b460b481b32153605264b153b150b140b1b671b731b031)) = box19941_7_gram14_run0 := by decide +kernel

private theorem box19941_7_gram14_run : box19941_7_gram12_right.bind (run row19941Orientation.signs 18 0x8496869464b1867184b0612061b460b481b32153605264b153b150b140b1b671b731b031) = box19941_7_gram14_run0 :=
  box19941_7_gram14_run0_eq

def box19941_7_gram14 : Tree 12 := .close 18 0x8496869464b1867184b0612061b460b481b32153605264b153b150b140b1b671b731b031
private theorem box19941_7_gram14_checked : box19941_7_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram14_run (by decide +kernel)

def box19941_7_gram12 : Tree 12 := .split 4 0x8173b07370b187b3 1 11 (29110064266602) box19941_7_gram13 box19941_7_gram14
private theorem box19941_7_gram12_checked : box19941_7_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram12_run box19941_7_gram12_left_eq box19941_7_gram12_right_eq box19941_7_gram13_checked box19941_7_gram14_checked

def box19941_7_gram10 : Tree 12 := .split 1 0x40b1 3 11 (-170034514266317) box19941_7_gram11 box19941_7_gram12
private theorem box19941_7_gram10_checked : box19941_7_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram10_run box19941_7_gram10_left_eq box19941_7_gram10_right_eq box19941_7_gram11_checked box19941_7_gram12_checked

private def box19941_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram9_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_7_gram15_run0 : Option (Grid 12) := box19941_7_gram15_run0Rows.map Grid.ofRows
private theorem box19941_7_gram15_run0_eq : (box19941_7_gram9_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b7a474b1)) = box19941_7_gram15_run0 := by decide +kernel

private theorem box19941_7_gram15_run : box19941_7_gram9_right.bind (run row19941Orientation.signs 7 0xba71b74174ba71baa1b4b7a474b1) = box19941_7_gram15_run0 :=
  box19941_7_gram15_run0_eq

def box19941_7_gram15 : Tree 12 := .close 7 0xba71b74174ba71baa1b4b7a474b1
private theorem box19941_7_gram15_checked : box19941_7_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram15_run (by decide +kernel)

def box19941_7_gram9 : Tree 12 := .split 3 0xb07370b1b073 4 11 (40853768433245) box19941_7_gram10 box19941_7_gram15
private theorem box19941_7_gram9_checked : box19941_7_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram9_run box19941_7_gram9_left_eq box19941_7_gram9_right_eq box19941_7_gram10_checked box19941_7_gram15_checked

def box19941_7_gram7 : Tree 12 := .split 9 0x705175baa5b174baa1b4b652b251b731b031 3 11 (-181778218432960) box19941_7_gram8 box19941_7_gram9
private theorem box19941_7_gram7_checked : box19941_7_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram7_run box19941_7_gram7_left_eq box19941_7_gram7_right_eq box19941_7_gram8_checked box19941_7_gram9_checked

private def box19941_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram6_right.bind (run row19941Orientation.signs 15 0x1053536250212130321021535362321021535362213032102153653253b1))).map Grid.toRows)
private def box19941_7_gram16_run0 : Option (Grid 12) := box19941_7_gram16_run0Rows.map Grid.ofRows
private theorem box19941_7_gram16_run0_eq : (box19941_7_gram6_right.bind (run row19941Orientation.signs 15 0x1053536250212130321021535362321021535362213032102153653253b1)) = box19941_7_gram16_run0 := by decide +kernel

private theorem box19941_7_gram16_run : box19941_7_gram6_right.bind (run row19941Orientation.signs 15 0x1053536250212130321021535362321021535362213032102153653253b1) = box19941_7_gram16_run0 :=
  box19941_7_gram16_run0_eq

def box19941_7_gram16 : Tree 12 := .close 15 0x1053536250212130321021535362321021535362213032102153653253b1
private theorem box19941_7_gram16_checked : box19941_7_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram16_run (by decide +kernel)

def box19941_7_gram6 : Tree 12 := .split 0 0x0 1 11 (40853768433245) box19941_7_gram7 box19941_7_gram16
private theorem box19941_7_gram6_checked : box19941_7_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram6_run box19941_7_gram6_left_eq box19941_7_gram6_right_eq box19941_7_gram7_checked box19941_7_gram16_checked

private def box19941_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4))).map Grid.toRows)
private def box19941_7_gram17_run0 : Option (Grid 12) := box19941_7_gram17_run0Rows.map Grid.ofRows
private theorem box19941_7_gram17_run0_eq : (box19941_7_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4)) = box19941_7_gram17_run0 := by decide +kernel

private theorem box19941_7_gram17_run : box19941_7_gram5_right.bind (run row19941Orientation.signs 8 0xb1a4b174a17474b1b47174ba71baa1b4) = box19941_7_gram17_run0 :=
  box19941_7_gram17_run0_eq

def box19941_7_gram17 : Tree 12 := .close 8 0xb1a4b174a17474b1b47174ba71baa1b4
private theorem box19941_7_gram17_checked : box19941_7_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram17_run (by decide +kernel)

def box19941_7_gram5 : Tree 12 := .split 1 0xb731 4 11 (64341176766531) box19941_7_gram6 box19941_7_gram17
theorem box19941_7_gram5_checked : box19941_7_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram5_run box19941_7_gram5_left_eq box19941_7_gram5_right_eq box19941_7_gram6_checked box19941_7_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

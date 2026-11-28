module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram101_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_29_gram102_run0 : Option (Grid 12) := box19941_29_gram102_run0Rows.map Grid.ofRows
private theorem box19941_29_gram102_run0_eq : (box19941_29_gram101_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_29_gram102_run0 := by decide +kernel

private theorem box19941_29_gram102_run : box19941_29_gram101_left.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_29_gram102_run0 :=
  box19941_29_gram102_run0_eq

private def box19941_29_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram102_run0 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram102_left : Option (Grid 12) := box19941_29_gram102_leftRows.map Grid.ofRows
private theorem box19941_29_gram102_left_eq : splitChild? row19941Orientation.signs box19941_29_gram102_run0 0 0 1 11 (63077555366089) false = box19941_29_gram102_left := by decide +kernel

private def box19941_29_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram102_run0 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram102_right : Option (Grid 12) := box19941_29_gram102_rightRows.map Grid.ofRows
private theorem box19941_29_gram102_right_eq : splitChild? row19941Orientation.signs box19941_29_gram102_run0 0 0 1 11 (63077555366089) true = box19941_29_gram102_right := by decide +kernel

private def box19941_29_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram102_left.bind (run row19941Orientation.signs 4 0x65b2b671b251b731))).map Grid.toRows)
private def box19941_29_gram103_run0 : Option (Grid 12) := box19941_29_gram103_run0Rows.map Grid.ofRows
private theorem box19941_29_gram103_run0_eq : (box19941_29_gram102_left.bind (run row19941Orientation.signs 4 0x65b2b671b251b731)) = box19941_29_gram103_run0 := by decide +kernel

private theorem box19941_29_gram103_run : box19941_29_gram102_left.bind (run row19941Orientation.signs 4 0x65b2b671b251b731) = box19941_29_gram103_run0 :=
  box19941_29_gram103_run0_eq

private def box19941_29_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram103_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram103_left : Option (Grid 12) := box19941_29_gram103_leftRows.map Grid.ofRows
private theorem box19941_29_gram103_left_eq : splitChild? row19941Orientation.signs box19941_29_gram103_run0 0 0 4 11 (63077555366089) false = box19941_29_gram103_left := by decide +kernel

private def box19941_29_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram103_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram103_right : Option (Grid 12) := box19941_29_gram103_rightRows.map Grid.ofRows
private theorem box19941_29_gram103_right_eq : splitChild? row19941Orientation.signs box19941_29_gram103_run0 0 0 4 11 (63077555366089) true = box19941_29_gram103_right := by decide +kernel

private def box19941_29_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram103_left.bind (run row19941Orientation.signs 4 0x63b8703171baa1b4))).map Grid.toRows)
private def box19941_29_gram104_run0 : Option (Grid 12) := box19941_29_gram104_run0Rows.map Grid.ofRows
private theorem box19941_29_gram104_run0_eq : (box19941_29_gram103_left.bind (run row19941Orientation.signs 4 0x63b8703171baa1b4)) = box19941_29_gram104_run0 := by decide +kernel

private theorem box19941_29_gram104_run : box19941_29_gram103_left.bind (run row19941Orientation.signs 4 0x63b8703171baa1b4) = box19941_29_gram104_run0 :=
  box19941_29_gram104_run0_eq

private def box19941_29_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram104_run0 0 0 3 11 (-136203488554299) false).map Grid.toRows)
private def box19941_29_gram104_left : Option (Grid 12) := box19941_29_gram104_leftRows.map Grid.ofRows
private theorem box19941_29_gram104_left_eq : splitChild? row19941Orientation.signs box19941_29_gram104_run0 0 0 3 11 (-136203488554299) false = box19941_29_gram104_left := by decide +kernel

private def box19941_29_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram104_run0 0 0 3 11 (-136203488554299) true).map Grid.toRows)
private def box19941_29_gram104_right : Option (Grid 12) := box19941_29_gram104_rightRows.map Grid.ofRows
private theorem box19941_29_gram104_right_eq : splitChild? row19941Orientation.signs box19941_29_gram104_run0 0 0 3 11 (-136203488554299) true = box19941_29_gram104_right := by decide +kernel

private def box19941_29_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram104_left.bind (run row19941Orientation.signs 32 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671b251904184b021306120321060b49184817380732153b652605250b140b1b671b251703184b02130321071ba87b381b3b07321536152653253b140b1b731b031))).map Grid.toRows)
private def box19941_29_gram105_run0 : Option (Grid 12) := box19941_29_gram105_run0Rows.map Grid.ofRows
private theorem box19941_29_gram105_run0_eq : (box19941_29_gram104_left.bind (run row19941Orientation.signs 32 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671b251904184b021306120321060b49184817380732153b652605250b140b1b671b251703184b02130321071ba87b381b3b07321536152653253b140b1b731b031)) = box19941_29_gram105_run0 := by decide +kernel

private def box19941_29_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram105_run0.bind (run row19941Orientation.signs 32 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671))).map Grid.toRows)
private def box19941_29_gram105_run32 : Option (Grid 12) := box19941_29_gram105_run32Rows.map Grid.ofRows
private theorem box19941_29_gram105_run32_eq : (box19941_29_gram105_run0.bind (run row19941Orientation.signs 32 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671)) = box19941_29_gram105_run32 := by decide +kernel

private def box19941_29_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram105_run32.bind (run row19941Orientation.signs 32 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b4215353629062))).map Grid.toRows)
private def box19941_29_gram105_run64 : Option (Grid 12) := box19941_29_gram105_run64Rows.map Grid.ofRows
private theorem box19941_29_gram105_run64_eq : (box19941_29_gram105_run32.bind (run row19941Orientation.signs 32 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b4215353629062)) = box19941_29_gram105_run64 := by decide +kernel

private def box19941_29_gram105_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram105_run64.bind (run row19941Orientation.signs 3 0xb410b0984098))).map Grid.toRows)
private def box19941_29_gram105_run96 : Option (Grid 12) := box19941_29_gram105_run96Rows.map Grid.ofRows
private theorem box19941_29_gram105_run96_eq : (box19941_29_gram105_run64.bind (run row19941Orientation.signs 3 0xb410b0984098)) = box19941_29_gram105_run96 := by decide +kernel

private theorem box19941_29_gram105_run : box19941_29_gram104_left.bind (run row19941Orientation.signs 99 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671b251904184b021306120321060b49184817380732153b652605250b140b1b671b251703184b02130321071ba87b381b3b07321536152653253b140b1b731b031) = box19941_29_gram105_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671b251904184b021306120321060b49184817380732153b652605250b140b1b671b251703184b02130321071ba87b381b3b07321536152653253b140b1b731b031 box19941_29_gram105_run0_eq (run_from_eq row19941Orientation.signs 32 35 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671 box19941_29_gram105_run32_eq (run_from_eq row19941Orientation.signs 32 3 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b4215353629062 box19941_29_gram105_run64_eq (box19941_29_gram105_run96_eq)))

def box19941_29_gram105 : Tree 12 := .close 99 0xb410b098409880949062605292b1b2515021b980b94021303210b26560b42153536290626052653263b192b1b671b2515021b980b940213061203210b26560b421535362906292b1b671b251b980213061203210b26560b4215353629062653263b192b1b671b251b9402130612032109076b26560b4918490842153b652653263b19781b671b251904184b021306120321060b49184817380732153b652605250b140b1b671b251703184b02130321071ba87b381b3b07321536152653253b140b1b731b031
private theorem box19941_29_gram105_checked : box19941_29_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram105_run (by decide +kernel)

private def box19941_29_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram104_right.bind (run row19941Orientation.signs 1 0x8173))).map Grid.toRows)
private def box19941_29_gram106_run0 : Option (Grid 12) := box19941_29_gram106_run0Rows.map Grid.ofRows
private theorem box19941_29_gram106_run0_eq : (box19941_29_gram104_right.bind (run row19941Orientation.signs 1 0x8173)) = box19941_29_gram106_run0 := by decide +kernel

private theorem box19941_29_gram106_run : box19941_29_gram104_right.bind (run row19941Orientation.signs 1 0x8173) = box19941_29_gram106_run0 :=
  box19941_29_gram106_run0_eq

private def box19941_29_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram106_run0 0 0 1 11 (57452483582381) false).map Grid.toRows)
private def box19941_29_gram106_left : Option (Grid 12) := box19941_29_gram106_leftRows.map Grid.ofRows
private theorem box19941_29_gram106_left_eq : splitChild? row19941Orientation.signs box19941_29_gram106_run0 0 0 1 11 (57452483582381) false = box19941_29_gram106_left := by decide +kernel

private def box19941_29_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram106_run0 0 0 1 11 (57452483582381) true).map Grid.toRows)
private def box19941_29_gram106_right : Option (Grid 12) := box19941_29_gram106_rightRows.map Grid.ofRows
private theorem box19941_29_gram106_right_eq : splitChild? row19941Orientation.signs box19941_29_gram106_run0 0 0 1 11 (57452483582381) true = box19941_29_gram106_right := by decide +kernel

private def box19941_29_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram106_left.bind (run row19941Orientation.signs 22 0xb860b640864060b48694605265326351b631803184b064b061b081b380b3b6526052653250b140b1b251b031))).map Grid.toRows)
private def box19941_29_gram107_run0 : Option (Grid 12) := box19941_29_gram107_run0Rows.map Grid.ofRows
private theorem box19941_29_gram107_run0_eq : (box19941_29_gram106_left.bind (run row19941Orientation.signs 22 0xb860b640864060b48694605265326351b631803184b064b061b081b380b3b6526052653250b140b1b251b031)) = box19941_29_gram107_run0 := by decide +kernel

private theorem box19941_29_gram107_run : box19941_29_gram106_left.bind (run row19941Orientation.signs 22 0xb860b640864060b48694605265326351b631803184b064b061b081b380b3b6526052653250b140b1b251b031) = box19941_29_gram107_run0 :=
  box19941_29_gram107_run0_eq

def box19941_29_gram107 : Tree 12 := .close 22 0xb860b640864060b48694605265326351b631803184b064b061b081b380b3b6526052653250b140b1b251b031
private theorem box19941_29_gram107_checked : box19941_29_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram107_run (by decide +kernel)

private def box19941_29_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram106_right.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b671b2516370b940213061203210b26560b491849084b671904184b06120907660b4918480732153b6526052653250b140b19781b671703184b0321071ba87b381b3b073215353b140b1b731b031))).map Grid.toRows)
private def box19941_29_gram108_run0 : Option (Grid 12) := box19941_29_gram108_run0Rows.map Grid.ofRows
private theorem box19941_29_gram108_run0_eq : (box19941_29_gram106_right.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b671b2516370b940213061203210b26560b491849084b671904184b06120907660b4918480732153b6526052653250b140b19781b671703184b0321071ba87b381b3b073215353b140b1b731b031)) = box19941_29_gram108_run0 := by decide +kernel

private def box19941_29_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram108_run0.bind (run row19941Orientation.signs 21 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b671b2516370b940213061203210))).map Grid.toRows)
private def box19941_29_gram108_run32 : Option (Grid 12) := box19941_29_gram108_run32Rows.map Grid.ofRows
private theorem box19941_29_gram108_run32_eq : (box19941_29_gram108_run0.bind (run row19941Orientation.signs 21 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b671b2516370b940213061203210)) = box19941_29_gram108_run32 := by decide +kernel

private theorem box19941_29_gram108_run : box19941_29_gram106_right.bind (run row19941Orientation.signs 53 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b671b2516370b940213061203210b26560b491849084b671904184b06120907660b4918480732153b6526052653250b140b19781b671703184b0321071ba87b381b3b073215353b140b1b731b031) = box19941_29_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b671b2516370b940213061203210b26560b491849084b671904184b06120907660b4918480732153b6526052653250b140b19781b671703184b0321071ba87b381b3b073215353b140b1b731b031 box19941_29_gram108_run0_eq (box19941_29_gram108_run32_eq)

def box19941_29_gram108 : Tree 12 := .close 53 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b671b2516370b940213061203210b26560b491849084b671904184b06120907660b4918480732153b6526052653250b140b19781b671703184b0321071ba87b381b3b073215353b140b1b731b031
private theorem box19941_29_gram108_checked : box19941_29_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram108_run (by decide +kernel)

def box19941_29_gram106 : Tree 12 := .split 1 0x8173 1 11 (57452483582381) box19941_29_gram107 box19941_29_gram108
private theorem box19941_29_gram106_checked : box19941_29_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram104_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram106_run box19941_29_gram106_left_eq box19941_29_gram106_right_eq box19941_29_gram107_checked box19941_29_gram108_checked

def box19941_29_gram104 : Tree 12 := .split 4 0x63b8703171baa1b4 3 11 (-136203488554299) box19941_29_gram105 box19941_29_gram106
private theorem box19941_29_gram104_checked : box19941_29_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram103_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram104_run box19941_29_gram104_left_eq box19941_29_gram104_right_eq box19941_29_gram105_checked box19941_29_gram106_checked

private def box19941_29_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram103_right.bind (run row19941Orientation.signs 9 0xba71b7a1b74174bab74174ba71baa1b474b1))).map Grid.toRows)
private def box19941_29_gram109_run0 : Option (Grid 12) := box19941_29_gram109_run0Rows.map Grid.ofRows
private theorem box19941_29_gram109_run0_eq : (box19941_29_gram103_right.bind (run row19941Orientation.signs 9 0xba71b7a1b74174bab74174ba71baa1b474b1)) = box19941_29_gram109_run0 := by decide +kernel

private theorem box19941_29_gram109_run : box19941_29_gram103_right.bind (run row19941Orientation.signs 9 0xba71b7a1b74174bab74174ba71baa1b474b1) = box19941_29_gram109_run0 :=
  box19941_29_gram109_run0_eq

def box19941_29_gram109 : Tree 12 := .close 9 0xba71b7a1b74174bab74174ba71baa1b474b1
private theorem box19941_29_gram109_checked : box19941_29_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram109_run (by decide +kernel)

def box19941_29_gram103 : Tree 12 := .split 4 0x65b2b671b251b731 4 11 (63077555366089) box19941_29_gram104 box19941_29_gram109
private theorem box19941_29_gram103_checked : box19941_29_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram103_run box19941_29_gram103_left_eq box19941_29_gram103_right_eq box19941_29_gram104_checked box19941_29_gram109_checked

private def box19941_29_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram102_right.bind (run row19941Orientation.signs 31 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130632032102153605221303210215353b150b1b031))).map Grid.toRows)
private def box19941_29_gram110_run0 : Option (Grid 12) := box19941_29_gram110_run0Rows.map Grid.ofRows
private theorem box19941_29_gram110_run0_eq : (box19941_29_gram102_right.bind (run row19941Orientation.signs 31 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130632032102153605221303210215353b150b1b031)) = box19941_29_gram110_run0 := by decide +kernel

private theorem box19941_29_gram110_run : box19941_29_gram102_right.bind (run row19941Orientation.signs 31 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130632032102153605221303210215353b150b1b031) = box19941_29_gram110_run0 :=
  box19941_29_gram110_run0_eq

def box19941_29_gram110 : Tree 12 := .close 31 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130632032102153605221303210215353b150b1b031
private theorem box19941_29_gram110_checked : box19941_29_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram110_run (by decide +kernel)

def box19941_29_gram102 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (63077555366089) box19941_29_gram103 box19941_29_gram110
theorem box19941_29_gram102_checked : box19941_29_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram101_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram102_run box19941_29_gram102_left_eq box19941_29_gram102_right_eq box19941_29_gram103_checked box19941_29_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

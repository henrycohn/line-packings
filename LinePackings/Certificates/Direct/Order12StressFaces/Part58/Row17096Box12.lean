module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box17096_12_start : Option (Grid 12) := box17096_12_startRows.map Grid.ofRows
private theorem box17096_12_start_eq : (some (angleStart row17096Pattern row17096Cuts (208959985835573, 209329421742506))) = box17096_12_start := by decide +kernel

private def box17096_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_start.bind (run row17096Orientation.signs 15 0xb2639163613063b9637273b953b951a8b795927573826542514232809460))).map Grid.toRows)
private def box17096_12_gram0_run0 : Option (Grid 12) := box17096_12_gram0_run0Rows.map Grid.ofRows
private theorem box17096_12_gram0_run0_eq : (box17096_12_start.bind (run row17096Orientation.signs 15 0xb2639163613063b9637273b953b951a8b795927573826542514232809460)) = box17096_12_gram0_run0 := by decide +kernel

private theorem box17096_12_gram0_run : box17096_12_start.bind (run row17096Orientation.signs 15 0xb2639163613063b9637273b953b951a8b795927573826542514232809460) = box17096_12_gram0_run0 :=
  box17096_12_gram0_run0_eq

private def box17096_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram0_run0 0 0 2 9 (-133202044065257) false).map Grid.toRows)
private def box17096_12_gram0_left : Option (Grid 12) := box17096_12_gram0_leftRows.map Grid.ofRows
private theorem box17096_12_gram0_left_eq : splitChild? row17096Orientation.signs box17096_12_gram0_run0 0 0 2 9 (-133202044065257) false = box17096_12_gram0_left := by decide +kernel

private def box17096_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram0_run0 0 0 2 9 (-133202044065257) true).map Grid.toRows)
private def box17096_12_gram0_right : Option (Grid 12) := box17096_12_gram0_rightRows.map Grid.ofRows
private theorem box17096_12_gram0_right_eq : splitChild? row17096Orientation.signs box17096_12_gram0_run0 0 0 2 9 (-133202044065257) true = box17096_12_gram0_right := by decide +kernel

private def box17096_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram0_left.bind (run row17096Orientation.signs 2 0x32b99832))).map Grid.toRows)
private def box17096_12_gram1_run0 : Option (Grid 12) := box17096_12_gram1_run0Rows.map Grid.ofRows
private theorem box17096_12_gram1_run0_eq : (box17096_12_gram0_left.bind (run row17096Orientation.signs 2 0x32b99832)) = box17096_12_gram1_run0 := by decide +kernel

private theorem box17096_12_gram1_run : box17096_12_gram0_left.bind (run row17096Orientation.signs 2 0x32b99832) = box17096_12_gram1_run0 :=
  box17096_12_gram1_run0_eq

private def box17096_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram1_run0 0 0 2 9 (-171265732903882) false).map Grid.toRows)
private def box17096_12_gram1_left : Option (Grid 12) := box17096_12_gram1_leftRows.map Grid.ofRows
private theorem box17096_12_gram1_left_eq : splitChild? row17096Orientation.signs box17096_12_gram1_run0 0 0 2 9 (-171265732903882) false = box17096_12_gram1_left := by decide +kernel

private def box17096_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram1_run0 0 0 2 9 (-171265732903882) true).map Grid.toRows)
private def box17096_12_gram1_right : Option (Grid 12) := box17096_12_gram1_rightRows.map Grid.ofRows
private theorem box17096_12_gram1_right_eq : splitChild? row17096Orientation.signs box17096_12_gram1_run0 0 0 2 9 (-171265732903882) true = box17096_12_gram1_right := by decide +kernel

private def box17096_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram1_left.bind (run row17096Orientation.signs 1 0x9120))).map Grid.toRows)
private def box17096_12_gram2_run0 : Option (Grid 12) := box17096_12_gram2_run0Rows.map Grid.ofRows
private theorem box17096_12_gram2_run0_eq : (box17096_12_gram1_left.bind (run row17096Orientation.signs 1 0x9120)) = box17096_12_gram2_run0 := by decide +kernel

private theorem box17096_12_gram2_run : box17096_12_gram1_left.bind (run row17096Orientation.signs 1 0x9120) = box17096_12_gram2_run0 :=
  box17096_12_gram2_run0_eq

def box17096_12_gram2 : Tree 12 := .close 1 0x9120
private theorem box17096_12_gram2_checked : box17096_12_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_12_gram2_run (by decide +kernel)

private def box17096_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram1_right.bind (run row17096Orientation.signs 9 0x73b9a28787a2a287b7968795829565929762))).map Grid.toRows)
private def box17096_12_gram3_run0 : Option (Grid 12) := box17096_12_gram3_run0Rows.map Grid.ofRows
private theorem box17096_12_gram3_run0_eq : (box17096_12_gram1_right.bind (run row17096Orientation.signs 9 0x73b9a28787a2a287b7968795829565929762)) = box17096_12_gram3_run0 := by decide +kernel

private theorem box17096_12_gram3_run : box17096_12_gram1_right.bind (run row17096Orientation.signs 9 0x73b9a28787a2a287b7968795829565929762) = box17096_12_gram3_run0 :=
  box17096_12_gram3_run0_eq

private def box17096_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram3_run0 0 0 2 3 (61719918419328) false).map Grid.toRows)
private def box17096_12_gram3_left : Option (Grid 12) := box17096_12_gram3_leftRows.map Grid.ofRows
private theorem box17096_12_gram3_left_eq : splitChild? row17096Orientation.signs box17096_12_gram3_run0 0 0 2 3 (61719918419328) false = box17096_12_gram3_left := by decide +kernel

private def box17096_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram3_run0 0 0 2 3 (61719918419328) true).map Grid.toRows)
private def box17096_12_gram3_right : Option (Grid 12) := box17096_12_gram3_rightRows.map Grid.ofRows
private theorem box17096_12_gram3_right_eq : splitChild? row17096Orientation.signs box17096_12_gram3_run0 0 0 2 3 (61719918419328) true = box17096_12_gram3_right := by decide +kernel

private def box17096_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram3_left.bind (run row17096Orientation.signs 2 0x73627132))).map Grid.toRows)
private def box17096_12_gram4_run0 : Option (Grid 12) := box17096_12_gram4_run0Rows.map Grid.ofRows
private theorem box17096_12_gram4_run0_eq : (box17096_12_gram3_left.bind (run row17096Orientation.signs 2 0x73627132)) = box17096_12_gram4_run0 := by decide +kernel

private theorem box17096_12_gram4_run : box17096_12_gram3_left.bind (run row17096Orientation.signs 2 0x73627132) = box17096_12_gram4_run0 :=
  box17096_12_gram4_run0_eq

private def box17096_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram4_run0 0 0 2 9 (-152233888484570) false).map Grid.toRows)
private def box17096_12_gram4_left : Option (Grid 12) := box17096_12_gram4_leftRows.map Grid.ofRows
private theorem box17096_12_gram4_left_eq : splitChild? row17096Orientation.signs box17096_12_gram4_run0 0 0 2 9 (-152233888484570) false = box17096_12_gram4_left := by decide +kernel

private def box17096_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram4_run0 0 0 2 9 (-152233888484570) true).map Grid.toRows)
private def box17096_12_gram4_right : Option (Grid 12) := box17096_12_gram4_rightRows.map Grid.ofRows
private theorem box17096_12_gram4_right_eq : splitChild? row17096Orientation.signs box17096_12_gram4_run0 0 0 2 9 (-152233888484570) true = box17096_12_gram4_right := by decide +kernel

private def box17096_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram4_left.bind (run row17096Orientation.signs 7 0xa17671a561a5a675a67275626592))).map Grid.toRows)
private def box17096_12_gram5_run0 : Option (Grid 12) := box17096_12_gram5_run0Rows.map Grid.ofRows
private theorem box17096_12_gram5_run0_eq : (box17096_12_gram4_left.bind (run row17096Orientation.signs 7 0xa17671a561a5a675a67275626592)) = box17096_12_gram5_run0 := by decide +kernel

private theorem box17096_12_gram5_run : box17096_12_gram4_left.bind (run row17096Orientation.signs 7 0xa17671a561a5a675a67275626592) = box17096_12_gram5_run0 :=
  box17096_12_gram5_run0_eq

def box17096_12_gram5 : Tree 12 := .close 7 0xa17671a561a5a675a67275626592
private theorem box17096_12_gram5_checked : box17096_12_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box17096_12_gram5_run (by decide +kernel)

private def box17096_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram4_right.bind (run row17096Orientation.signs 10 0xa47674a5a67274517130547671a5756270326592))).map Grid.toRows)
private def box17096_12_gram6_run0 : Option (Grid 12) := box17096_12_gram6_run0Rows.map Grid.ofRows
private theorem box17096_12_gram6_run0_eq : (box17096_12_gram4_right.bind (run row17096Orientation.signs 10 0xa47674a5a67274517130547671a5756270326592)) = box17096_12_gram6_run0 := by decide +kernel

private theorem box17096_12_gram6_run : box17096_12_gram4_right.bind (run row17096Orientation.signs 10 0xa47674a5a67274517130547671a5756270326592) = box17096_12_gram6_run0 :=
  box17096_12_gram6_run0_eq

def box17096_12_gram6 : Tree 12 := .close 10 0xa47674a5a67274517130547671a5756270326592
private theorem box17096_12_gram6_checked : box17096_12_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box17096_12_gram6_run (by decide +kernel)

def box17096_12_gram4 : Tree 12 := .split 2 0x73627132 2 9 (-152233888484570) box17096_12_gram5 box17096_12_gram6
private theorem box17096_12_gram4_checked : box17096_12_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box17096_12_gram4_run box17096_12_gram4_left_eq box17096_12_gram4_right_eq box17096_12_gram5_checked box17096_12_gram6_checked

private def box17096_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram3_right.bind (run row17096Orientation.signs 18 0x42a774a642a6a276a295a985a675a9836592a6727562a64298326532a2819231a3212130))).map Grid.toRows)
private def box17096_12_gram7_run0 : Option (Grid 12) := box17096_12_gram7_run0Rows.map Grid.ofRows
private theorem box17096_12_gram7_run0_eq : (box17096_12_gram3_right.bind (run row17096Orientation.signs 18 0x42a774a642a6a276a295a985a675a9836592a6727562a64298326532a2819231a3212130)) = box17096_12_gram7_run0 := by decide +kernel

private theorem box17096_12_gram7_run : box17096_12_gram3_right.bind (run row17096Orientation.signs 18 0x42a774a642a6a276a295a985a675a9836592a6727562a64298326532a2819231a3212130) = box17096_12_gram7_run0 :=
  box17096_12_gram7_run0_eq

def box17096_12_gram7 : Tree 12 := .close 18 0x42a774a642a6a276a295a985a675a9836592a6727562a64298326532a2819231a3212130
private theorem box17096_12_gram7_checked : box17096_12_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box17096_12_gram7_run (by decide +kernel)

def box17096_12_gram3 : Tree 12 := .split 9 0x73b9a28787a2a287b7968795829565929762 2 3 (61719918419328) box17096_12_gram4 box17096_12_gram7
private theorem box17096_12_gram3_checked : box17096_12_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box17096_12_gram3_run box17096_12_gram3_left_eq box17096_12_gram3_right_eq box17096_12_gram4_checked box17096_12_gram7_checked

def box17096_12_gram1 : Tree 12 := .split 2 0x32b99832 2 9 (-171265732903882) box17096_12_gram2 box17096_12_gram3
private theorem box17096_12_gram1_checked : box17096_12_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_12_gram1_run box17096_12_gram1_left_eq box17096_12_gram1_right_eq box17096_12_gram2_checked box17096_12_gram3_checked

private def box17096_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram0_right.bind (run row17096Orientation.signs 22 0xa28787a2a28787a2a28787a23280a28782b58795927598b243827562804292b6b29684a5b295546365929452))).map Grid.toRows)
private def box17096_12_gram8_run0 : Option (Grid 12) := box17096_12_gram8_run0Rows.map Grid.ofRows
private theorem box17096_12_gram8_run0_eq : (box17096_12_gram0_right.bind (run row17096Orientation.signs 22 0xa28787a2a28787a2a28787a23280a28782b58795927598b243827562804292b6b29684a5b295546365929452)) = box17096_12_gram8_run0 := by decide +kernel

private theorem box17096_12_gram8_run : box17096_12_gram0_right.bind (run row17096Orientation.signs 22 0xa28787a2a28787a2a28787a23280a28782b58795927598b243827562804292b6b29684a5b295546365929452) = box17096_12_gram8_run0 :=
  box17096_12_gram8_run0_eq

private def box17096_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram8_run0 0 0 2 3 (83661671085909) false).map Grid.toRows)
private def box17096_12_gram8_left : Option (Grid 12) := box17096_12_gram8_leftRows.map Grid.ofRows
private theorem box17096_12_gram8_left_eq : splitChild? row17096Orientation.signs box17096_12_gram8_run0 0 0 2 3 (83661671085909) false = box17096_12_gram8_left := by decide +kernel

private def box17096_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram8_run0 0 0 2 3 (83661671085909) true).map Grid.toRows)
private def box17096_12_gram8_right : Option (Grid 12) := box17096_12_gram8_rightRows.map Grid.ofRows
private theorem box17096_12_gram8_right_eq : splitChild? row17096Orientation.signs box17096_12_gram8_run0 0 0 2 3 (83661671085909) true = box17096_12_gram8_right := by decide +kernel

private theorem box17096_12_gram9_run : box17096_12_gram8_left.bind (run row17096Orientation.signs 0 0x0) = box17096_12_gram8_left :=
  run_from_zero row17096Orientation.signs 0 box17096_12_gram8_left

private def box17096_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram8_left 0 0 2 9 (-98811325316184) false).map Grid.toRows)
private def box17096_12_gram9_left : Option (Grid 12) := box17096_12_gram9_leftRows.map Grid.ofRows
private theorem box17096_12_gram9_left_eq : splitChild? row17096Orientation.signs box17096_12_gram8_left 0 0 2 9 (-98811325316184) false = box17096_12_gram9_left := by decide +kernel

private def box17096_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_12_gram8_left 0 0 2 9 (-98811325316184) true).map Grid.toRows)
private def box17096_12_gram9_right : Option (Grid 12) := box17096_12_gram9_rightRows.map Grid.ofRows
private theorem box17096_12_gram9_right_eq : splitChild? row17096Orientation.signs box17096_12_gram8_left 0 0 2 9 (-98811325316184) true = box17096_12_gram9_right := by decide +kernel

private def box17096_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram9_left.bind (run row17096Orientation.signs 4 0x605454a765927492))).map Grid.toRows)
private def box17096_12_gram10_run0 : Option (Grid 12) := box17096_12_gram10_run0Rows.map Grid.ofRows
private theorem box17096_12_gram10_run0_eq : (box17096_12_gram9_left.bind (run row17096Orientation.signs 4 0x605454a765927492)) = box17096_12_gram10_run0 := by decide +kernel

private theorem box17096_12_gram10_run : box17096_12_gram9_left.bind (run row17096Orientation.signs 4 0x605454a765927492) = box17096_12_gram10_run0 :=
  box17096_12_gram10_run0_eq

def box17096_12_gram10 : Tree 12 := .close 4 0x605454a765927492
private theorem box17096_12_gram10_checked : box17096_12_gram10.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box17096_12_gram10_run (by decide +kernel)

private def box17096_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram9_right.bind (run row17096Orientation.signs 2 0x60546592))).map Grid.toRows)
private def box17096_12_gram11_run0 : Option (Grid 12) := box17096_12_gram11_run0Rows.map Grid.ofRows
private theorem box17096_12_gram11_run0_eq : (box17096_12_gram9_right.bind (run row17096Orientation.signs 2 0x60546592)) = box17096_12_gram11_run0 := by decide +kernel

private theorem box17096_12_gram11_run : box17096_12_gram9_right.bind (run row17096Orientation.signs 2 0x60546592) = box17096_12_gram11_run0 :=
  box17096_12_gram11_run0_eq

def box17096_12_gram11 : Tree 12 := .close 2 0x60546592
private theorem box17096_12_gram11_checked : box17096_12_gram11.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box17096_12_gram11_run (by decide +kernel)

def box17096_12_gram9 : Tree 12 := .split 0 0x0 2 9 (-98811325316184) box17096_12_gram10 box17096_12_gram11
private theorem box17096_12_gram9_checked : box17096_12_gram9.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box17096_12_gram9_run box17096_12_gram9_left_eq box17096_12_gram9_right_eq box17096_12_gram10_checked box17096_12_gram11_checked

private def box17096_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_12_gram8_right.bind (run row17096Orientation.signs 16 0x54b3534243212130321053b954a774a6b9859853a672a6425342a28182302130))).map Grid.toRows)
private def box17096_12_gram12_run0 : Option (Grid 12) := box17096_12_gram12_run0Rows.map Grid.ofRows
private theorem box17096_12_gram12_run0_eq : (box17096_12_gram8_right.bind (run row17096Orientation.signs 16 0x54b3534243212130321053b954a774a6b9859853a672a6425342a28182302130)) = box17096_12_gram12_run0 := by decide +kernel

private theorem box17096_12_gram12_run : box17096_12_gram8_right.bind (run row17096Orientation.signs 16 0x54b3534243212130321053b954a774a6b9859853a672a6425342a28182302130) = box17096_12_gram12_run0 :=
  box17096_12_gram12_run0_eq

def box17096_12_gram12 : Tree 12 := .close 16 0x54b3534243212130321053b954a774a6b9859853a672a6425342a28182302130
private theorem box17096_12_gram12_checked : box17096_12_gram12.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box17096_12_gram12_run (by decide +kernel)

def box17096_12_gram8 : Tree 12 := .split 22 0xa28787a2a28787a2a28787a23280a28782b58795927598b243827562804292b6b29684a5b295546365929452 2 3 (83661671085909) box17096_12_gram9 box17096_12_gram12
private theorem box17096_12_gram8_checked : box17096_12_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_12_gram8_run box17096_12_gram8_left_eq box17096_12_gram8_right_eq box17096_12_gram9_checked box17096_12_gram12_checked

def box17096_12_gram0 : Tree 12 := .split 15 0xb2639163613063b9637273b953b951a8b795927573826542514232809460 2 9 (-133202044065257) box17096_12_gram1 box17096_12_gram8
private theorem box17096_12_gram0_checked : box17096_12_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_12_start = true :=
  Tree.checkToFrom_split_eq box17096_12_gram0_run box17096_12_gram0_left_eq box17096_12_gram0_right_eq box17096_12_gram1_checked box17096_12_gram8_checked

def box17096_12 : CoherenceTree 12 := .box box17096_12_gram0

theorem box17096_12_checked : box17096_12.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17096_12_gram0)
    box17096_12_start_eq box17096_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

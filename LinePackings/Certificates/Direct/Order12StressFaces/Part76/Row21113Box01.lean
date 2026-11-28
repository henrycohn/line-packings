module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21113 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21113_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21113Pattern row21113Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box21113_1_start : Option (Grid 12) := box21113_1_startRows.map Grid.ofRows
private theorem box21113_1_start_eq : (some (angleStart row21113Pattern row21113Cuts (205265626766245, 206004498580110))) = box21113_1_start := by decide +kernel

private def box21113_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_start.bind (run row21113Orientation.signs 19 0x5481a85121303210a1b88453215354815461a8516581a1867385846386b16340614063103210))).map Grid.toRows)
private def box21113_1_gram0_run0 : Option (Grid 12) := box21113_1_gram0_run0Rows.map Grid.ofRows
private theorem box21113_1_gram0_run0_eq : (box21113_1_start.bind (run row21113Orientation.signs 19 0x5481a85121303210a1b88453215354815461a8516581a1867385846386b16340614063103210)) = box21113_1_gram0_run0 := by decide +kernel

private theorem box21113_1_gram0_run : box21113_1_start.bind (run row21113Orientation.signs 19 0x5481a85121303210a1b88453215354815461a8516581a1867385846386b16340614063103210) = box21113_1_gram0_run0 :=
  box21113_1_gram0_run0_eq

private def box21113_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_1_gram0_run0 0 0 1 2 (80442604783422) false).map Grid.toRows)
private def box21113_1_gram0_left : Option (Grid 12) := box21113_1_gram0_leftRows.map Grid.ofRows
private theorem box21113_1_gram0_left_eq : splitChild? row21113Orientation.signs box21113_1_gram0_run0 0 0 1 2 (80442604783422) false = box21113_1_gram0_left := by decide +kernel

private def box21113_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_1_gram0_run0 0 0 1 2 (80442604783422) true).map Grid.toRows)
private def box21113_1_gram0_right : Option (Grid 12) := box21113_1_gram0_rightRows.map Grid.ofRows
private theorem box21113_1_gram0_right_eq : splitChild? row21113Orientation.signs box21113_1_gram0_run0 0 0 1 2 (80442604783422) true = box21113_1_gram0_right := by decide +kernel

private def box21113_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_gram0_left.bind (run row21113Orientation.signs 17 0x74a9a7947453a462a732a4324231a321532154103210a2b521b5a162b261b2515021))).map Grid.toRows)
private def box21113_1_gram1_run0 : Option (Grid 12) := box21113_1_gram1_run0Rows.map Grid.ofRows
private theorem box21113_1_gram1_run0_eq : (box21113_1_gram0_left.bind (run row21113Orientation.signs 17 0x74a9a7947453a462a732a4324231a321532154103210a2b521b5a162b261b2515021)) = box21113_1_gram1_run0 := by decide +kernel

private theorem box21113_1_gram1_run : box21113_1_gram0_left.bind (run row21113Orientation.signs 17 0x74a9a7947453a462a732a4324231a321532154103210a2b521b5a162b261b2515021) = box21113_1_gram1_run0 :=
  box21113_1_gram1_run0_eq

def box21113_1_gram1 : Tree 12 := .close 17 0x74a9a7947453a462a732a4324231a321532154103210a2b521b5a162b261b2515021
private theorem box21113_1_gram1_checked : box21113_1_gram1.checkToFrom row21113Orientation.signs (fun _ => false) box21113_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box21113_1_gram1_run (by decide +kernel)

private def box21113_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_gram0_right.bind (run row21113Orientation.signs 32 0xa2b573547054b261b25161402130321074a9a3b87453a462b3526052a732b2516521b321a321502121304210321021303210a3b8a2b5b3527132b261b251b32121303210654021303210502121303210))).map Grid.toRows)
private def box21113_1_gram2_run0 : Option (Grid 12) := box21113_1_gram2_run0Rows.map Grid.ofRows
private theorem box21113_1_gram2_run0_eq : (box21113_1_gram0_right.bind (run row21113Orientation.signs 32 0xa2b573547054b261b25161402130321074a9a3b87453a462b3526052a732b2516521b321a321502121304210321021303210a3b8a2b5b3527132b261b251b32121303210654021303210502121303210)) = box21113_1_gram2_run0 := by decide +kernel

private def box21113_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_gram2_run0.bind (run row21113Orientation.signs 8 0xa2b573547054b261b251614021303210))).map Grid.toRows)
private def box21113_1_gram2_run32 : Option (Grid 12) := box21113_1_gram2_run32Rows.map Grid.ofRows
private theorem box21113_1_gram2_run32_eq : (box21113_1_gram2_run0.bind (run row21113Orientation.signs 8 0xa2b573547054b261b251614021303210)) = box21113_1_gram2_run32 := by decide +kernel

private theorem box21113_1_gram2_run : box21113_1_gram0_right.bind (run row21113Orientation.signs 40 0xa2b573547054b261b25161402130321074a9a3b87453a462b3526052a732b2516521b321a321502121304210321021303210a3b8a2b5b3527132b261b251b32121303210654021303210502121303210) = box21113_1_gram2_run32 :=
  run_from_eq row21113Orientation.signs 32 8 0xa2b573547054b261b25161402130321074a9a3b87453a462b3526052a732b2516521b321a321502121304210321021303210a3b8a2b5b3527132b261b251b32121303210654021303210502121303210 box21113_1_gram2_run0_eq (box21113_1_gram2_run32_eq)

private def box21113_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_1_gram2_run32 0 0 1 2 (91392790151815) false).map Grid.toRows)
private def box21113_1_gram2_left : Option (Grid 12) := box21113_1_gram2_leftRows.map Grid.ofRows
private theorem box21113_1_gram2_left_eq : splitChild? row21113Orientation.signs box21113_1_gram2_run32 0 0 1 2 (91392790151815) false = box21113_1_gram2_left := by decide +kernel

private def box21113_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_1_gram2_run32 0 0 1 2 (91392790151815) true).map Grid.toRows)
private def box21113_1_gram2_right : Option (Grid 12) := box21113_1_gram2_rightRows.map Grid.ofRows
private theorem box21113_1_gram2_right_eq : splitChild? row21113Orientation.signs box21113_1_gram2_run32 0 0 1 2 (91392790151815) true = box21113_1_gram2_right := by decide +kernel

private def box21113_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_gram2_left.bind (run row21113Orientation.signs 32 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140541074a9a3b89076a2b5738570547453a462a162b352b0526052764265427342a73275327132b781b261b251543142316521b321a32153215021712042103210))).map Grid.toRows)
private def box21113_1_gram3_run0 : Option (Grid 12) := box21113_1_gram3_run0Rows.map Grid.ofRows
private theorem box21113_1_gram3_run0_eq : (box21113_1_gram2_left.bind (run row21113Orientation.signs 32 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140541074a9a3b89076a2b5738570547453a462a162b352b0526052764265427342a73275327132b781b261b251543142316521b321a32153215021712042103210)) = box21113_1_gram3_run0 := by decide +kernel

private def box21113_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_gram3_run0.bind (run row21113Orientation.signs 32 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140))).map Grid.toRows)
private def box21113_1_gram3_run32 : Option (Grid 12) := box21113_1_gram3_run32Rows.map Grid.ofRows
private theorem box21113_1_gram3_run32_eq : (box21113_1_gram3_run0.bind (run row21113Orientation.signs 32 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140)) = box21113_1_gram3_run32 := by decide +kernel

private def box21113_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_gram3_run32.bind (run row21113Orientation.signs 1 0xb096))).map Grid.toRows)
private def box21113_1_gram3_run64 : Option (Grid 12) := box21113_1_gram3_run64Rows.map Grid.ofRows
private theorem box21113_1_gram3_run64_eq : (box21113_1_gram3_run32.bind (run row21113Orientation.signs 1 0xb096)) = box21113_1_gram3_run64 := by decide +kernel

private theorem box21113_1_gram3_run : box21113_1_gram2_left.bind (run row21113Orientation.signs 65 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140541074a9a3b89076a2b5738570547453a462a162b352b0526052764265427342a73275327132b781b261b251543142316521b321a32153215021712042103210) = box21113_1_gram3_run64 :=
  run_from_eq row21113Orientation.signs 32 33 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140541074a9a3b89076a2b5738570547453a462a162b352b0526052764265427342a73275327132b781b261b251543142316521b321a32153215021712042103210 box21113_1_gram3_run0_eq (run_from_eq row21113Orientation.signs 32 1 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140 box21113_1_gram3_run32_eq (box21113_1_gram3_run64_eq))

def box21113_1_gram3 : Tree 12 := .close 65 0xb096907696b5b9a5b084b9749674957480749054805495a3845374536543a3b263a260a2b35273427042753276b1b781b471b761b261a0516521b021b46076406140541074a9a3b89076a2b5738570547453a462a162b352b0526052764265427342a73275327132b781b261b251543142316521b321a32153215021712042103210
private theorem box21113_1_gram3_checked : box21113_1_gram3.checkToFrom row21113Orientation.signs (fun _ => false) box21113_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box21113_1_gram3_run (by decide +kernel)

private def box21113_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_1_gram2_right.bind (run row21113Orientation.signs 20 0x317471437132734074a97385a46273427042a73275324231a3217321532121307420712042103210))).map Grid.toRows)
private def box21113_1_gram4_run0 : Option (Grid 12) := box21113_1_gram4_run0Rows.map Grid.ofRows
private theorem box21113_1_gram4_run0_eq : (box21113_1_gram2_right.bind (run row21113Orientation.signs 20 0x317471437132734074a97385a46273427042a73275324231a3217321532121307420712042103210)) = box21113_1_gram4_run0 := by decide +kernel

private theorem box21113_1_gram4_run : box21113_1_gram2_right.bind (run row21113Orientation.signs 20 0x317471437132734074a97385a46273427042a73275324231a3217321532121307420712042103210) = box21113_1_gram4_run0 :=
  box21113_1_gram4_run0_eq

def box21113_1_gram4 : Tree 12 := .close 20 0x317471437132734074a97385a46273427042a73275324231a3217321532121307420712042103210
private theorem box21113_1_gram4_checked : box21113_1_gram4.checkToFrom row21113Orientation.signs (fun _ => false) box21113_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box21113_1_gram4_run (by decide +kernel)

def box21113_1_gram2 : Tree 12 := .split 40 0xa2b573547054b261b25161402130321074a9a3b87453a462b3526052a732b2516521b321a321502121304210321021303210a3b8a2b5b3527132b261b251b32121303210654021303210502121303210 1 2 (91392790151815) box21113_1_gram3 box21113_1_gram4
private theorem box21113_1_gram2_checked : box21113_1_gram2.checkToFrom row21113Orientation.signs (fun _ => false) box21113_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21113_1_gram2_run box21113_1_gram2_left_eq box21113_1_gram2_right_eq box21113_1_gram3_checked box21113_1_gram4_checked

def box21113_1_gram0 : Tree 12 := .split 19 0x5481a85121303210a1b88453215354815461a8516581a1867385846386b16340614063103210 1 2 (80442604783422) box21113_1_gram1 box21113_1_gram2
private theorem box21113_1_gram0_checked : box21113_1_gram0.checkToFrom row21113Orientation.signs (fun _ => false) box21113_1_start = true :=
  Tree.checkToFrom_split_eq box21113_1_gram0_run box21113_1_gram0_left_eq box21113_1_gram0_right_eq box21113_1_gram1_checked box21113_1_gram2_checked

def box21113_1 : CoherenceTree 12 := .box box21113_1_gram0

theorem box21113_1_checked : box21113_1.withAngles row21113Pattern row21113Orientation.signs row21113Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21113Pattern) (s := row21113Orientation.signs) (cuts := row21113Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box21113_1_gram0)
    box21113_1_start_eq box21113_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

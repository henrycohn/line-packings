module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_10_gram490_run : box12112_10_gram489_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram489_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram489_left

private def box12112_10_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram489_left 0 0 3 6 (61559657458800) false).map Grid.toRows)
private def box12112_10_gram490_left : Option (Grid 12) := box12112_10_gram490_leftRows.map Grid.ofRows
private theorem box12112_10_gram490_left_eq : splitChild? row12112Orientation.signs box12112_10_gram489_left 0 0 3 6 (61559657458800) false = box12112_10_gram490_left := by decide +kernel

private def box12112_10_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram489_left 0 0 3 6 (61559657458800) true).map Grid.toRows)
private def box12112_10_gram490_right : Option (Grid 12) := box12112_10_gram490_rightRows.map Grid.ofRows
private theorem box12112_10_gram490_right_eq : splitChild? row12112Orientation.signs box12112_10_gram489_left 0 0 3 6 (61559657458800) true = box12112_10_gram490_right := by decide +kernel

private def box12112_10_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram490_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_10_gram491_run0 : Option (Grid 12) := box12112_10_gram491_run0Rows.map Grid.ofRows
private theorem box12112_10_gram491_run0_eq : (box12112_10_gram490_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_10_gram491_run0 := by decide +kernel

private theorem box12112_10_gram491_run : box12112_10_gram490_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_10_gram491_run0 :=
  box12112_10_gram491_run0_eq

private def box12112_10_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram491_run0 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram491_left : Option (Grid 12) := box12112_10_gram491_leftRows.map Grid.ofRows
private theorem box12112_10_gram491_left_eq : splitChild? row12112Orientation.signs box12112_10_gram491_run0 0 0 2 8 (-65692610834926) false = box12112_10_gram491_left := by decide +kernel

private def box12112_10_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram491_run0 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram491_right : Option (Grid 12) := box12112_10_gram491_rightRows.map Grid.ofRows
private theorem box12112_10_gram491_right_eq : splitChild? row12112Orientation.signs box12112_10_gram491_run0 0 0 2 8 (-65692610834926) true = box12112_10_gram491_right := by decide +kernel

private theorem box12112_10_gram492_run : box12112_10_gram491_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram491_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram491_left

private def box12112_10_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram491_left 0 0 2 3 (51912265575014) false).map Grid.toRows)
private def box12112_10_gram492_left : Option (Grid 12) := box12112_10_gram492_leftRows.map Grid.ofRows
private theorem box12112_10_gram492_left_eq : splitChild? row12112Orientation.signs box12112_10_gram491_left 0 0 2 3 (51912265575014) false = box12112_10_gram492_left := by decide +kernel

private def box12112_10_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram491_left 0 0 2 3 (51912265575014) true).map Grid.toRows)
private def box12112_10_gram492_right : Option (Grid 12) := box12112_10_gram492_rightRows.map Grid.ofRows
private theorem box12112_10_gram492_right_eq : splitChild? row12112Orientation.signs box12112_10_gram491_left 0 0 2 3 (51912265575014) true = box12112_10_gram492_right := by decide +kernel

private def box12112_10_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram492_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532))).map Grid.toRows)
private def box12112_10_gram493_run0 : Option (Grid 12) := box12112_10_gram493_run0Rows.map Grid.ofRows
private theorem box12112_10_gram493_run0_eq : (box12112_10_gram492_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532)) = box12112_10_gram493_run0 := by decide +kernel

private theorem box12112_10_gram493_run : box12112_10_gram492_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532) = box12112_10_gram493_run0 :=
  box12112_10_gram493_run0_eq

def box12112_10_gram493 : Tree 12 := .close 6 0x63b776836382863286526532
private theorem box12112_10_gram493_checked : box12112_10_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram492_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram493_run (by decide +kernel)

private def box12112_10_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram492_right.bind (run row12112Orientation.signs 4 0x5120506360322130))).map Grid.toRows)
private def box12112_10_gram494_run0 : Option (Grid 12) := box12112_10_gram494_run0Rows.map Grid.ofRows
private theorem box12112_10_gram494_run0_eq : (box12112_10_gram492_right.bind (run row12112Orientation.signs 4 0x5120506360322130)) = box12112_10_gram494_run0 := by decide +kernel

private theorem box12112_10_gram494_run : box12112_10_gram492_right.bind (run row12112Orientation.signs 4 0x5120506360322130) = box12112_10_gram494_run0 :=
  box12112_10_gram494_run0_eq

private def box12112_10_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram494_run0 0 0 3 6 (37516303597493) false).map Grid.toRows)
private def box12112_10_gram494_left : Option (Grid 12) := box12112_10_gram494_leftRows.map Grid.ofRows
private theorem box12112_10_gram494_left_eq : splitChild? row12112Orientation.signs box12112_10_gram494_run0 0 0 3 6 (37516303597493) false = box12112_10_gram494_left := by decide +kernel

private def box12112_10_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram494_run0 0 0 3 6 (37516303597493) true).map Grid.toRows)
private def box12112_10_gram494_right : Option (Grid 12) := box12112_10_gram494_rightRows.map Grid.ofRows
private theorem box12112_10_gram494_right_eq : splitChild? row12112Orientation.signs box12112_10_gram494_run0 0 0 3 6 (37516303597493) true = box12112_10_gram494_right := by decide +kernel

private def box12112_10_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram494_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_10_gram495_run0 : Option (Grid 12) := box12112_10_gram495_run0Rows.map Grid.ofRows
private theorem box12112_10_gram495_run0_eq : (box12112_10_gram494_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_10_gram495_run0 := by decide +kernel

private theorem box12112_10_gram495_run : box12112_10_gram494_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_10_gram495_run0 :=
  box12112_10_gram495_run0_eq

private def box12112_10_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram495_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram495_left : Option (Grid 12) := box12112_10_gram495_leftRows.map Grid.ofRows
private theorem box12112_10_gram495_left_eq : splitChild? row12112Orientation.signs box12112_10_gram495_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram495_left := by decide +kernel

private def box12112_10_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram495_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram495_right : Option (Grid 12) := box12112_10_gram495_rightRows.map Grid.ofRows
private theorem box12112_10_gram495_right_eq : splitChild? row12112Orientation.signs box12112_10_gram495_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram495_right := by decide +kernel

private theorem box12112_10_gram496_run : box12112_10_gram495_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram495_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram495_left

private def box12112_10_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram495_left 0 0 2 3 (68376621243678) false).map Grid.toRows)
private def box12112_10_gram496_left : Option (Grid 12) := box12112_10_gram496_leftRows.map Grid.ofRows
private theorem box12112_10_gram496_left_eq : splitChild? row12112Orientation.signs box12112_10_gram495_left 0 0 2 3 (68376621243678) false = box12112_10_gram496_left := by decide +kernel

private def box12112_10_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram495_left 0 0 2 3 (68376621243678) true).map Grid.toRows)
private def box12112_10_gram496_right : Option (Grid 12) := box12112_10_gram496_rightRows.map Grid.ofRows
private theorem box12112_10_gram496_right_eq : splitChild? row12112Orientation.signs box12112_10_gram495_left 0 0 2 3 (68376621243678) true = box12112_10_gram496_right := by decide +kernel

private def box12112_10_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram496_left.bind (run row12112Orientation.signs 25 0xb321b387b1a5b873b863b563b2636532b1325132b3875386b873b863b372863272817283b263b16286526532813261322130))).map Grid.toRows)
private def box12112_10_gram497_run0 : Option (Grid 12) := box12112_10_gram497_run0Rows.map Grid.ofRows
private theorem box12112_10_gram497_run0_eq : (box12112_10_gram496_left.bind (run row12112Orientation.signs 25 0xb321b387b1a5b873b863b563b2636532b1325132b3875386b873b863b372863272817283b263b16286526532813261322130)) = box12112_10_gram497_run0 := by decide +kernel

private theorem box12112_10_gram497_run : box12112_10_gram496_left.bind (run row12112Orientation.signs 25 0xb321b387b1a5b873b863b563b2636532b1325132b3875386b873b863b372863272817283b263b16286526532813261322130) = box12112_10_gram497_run0 :=
  box12112_10_gram497_run0_eq

def box12112_10_gram497 : Tree 12 := .close 25 0xb321b387b1a5b873b863b563b2636532b1325132b3875386b873b863b372863272817283b263b16286526532813261322130
private theorem box12112_10_gram497_checked : box12112_10_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram496_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram497_run (by decide +kernel)

private def box12112_10_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram496_right.bind (run row12112Orientation.signs 12 0x927172859183936292717283b16286528132613251322130))).map Grid.toRows)
private def box12112_10_gram498_run0 : Option (Grid 12) := box12112_10_gram498_run0Rows.map Grid.ofRows
private theorem box12112_10_gram498_run0_eq : (box12112_10_gram496_right.bind (run row12112Orientation.signs 12 0x927172859183936292717283b16286528132613251322130)) = box12112_10_gram498_run0 := by decide +kernel

private theorem box12112_10_gram498_run : box12112_10_gram496_right.bind (run row12112Orientation.signs 12 0x927172859183936292717283b16286528132613251322130) = box12112_10_gram498_run0 :=
  box12112_10_gram498_run0_eq

private def box12112_10_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram498_run0 0 0 3 6 (25494626666839) false).map Grid.toRows)
private def box12112_10_gram498_left : Option (Grid 12) := box12112_10_gram498_leftRows.map Grid.ofRows
private theorem box12112_10_gram498_left_eq : splitChild? row12112Orientation.signs box12112_10_gram498_run0 0 0 3 6 (25494626666839) false = box12112_10_gram498_left := by decide +kernel

private def box12112_10_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram498_run0 0 0 3 6 (25494626666839) true).map Grid.toRows)
private def box12112_10_gram498_right : Option (Grid 12) := box12112_10_gram498_rightRows.map Grid.ofRows
private theorem box12112_10_gram498_right_eq : splitChild? row12112Orientation.signs box12112_10_gram498_run0 0 0 3 6 (25494626666839) true = box12112_10_gram498_right := by decide +kernel

private def box12112_10_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram498_left.bind (run row12112Orientation.signs 26 0x7263b37276b3b263b372b263726376b3b372b263b3728173b263b37271327283726376838690907170637683b263906265326032))).map Grid.toRows)
private def box12112_10_gram499_run0 : Option (Grid 12) := box12112_10_gram499_run0Rows.map Grid.ofRows
private theorem box12112_10_gram499_run0_eq : (box12112_10_gram498_left.bind (run row12112Orientation.signs 26 0x7263b37276b3b263b372b263726376b3b372b263b3728173b263b37271327283726376838690907170637683b263906265326032)) = box12112_10_gram499_run0 := by decide +kernel

private theorem box12112_10_gram499_run : box12112_10_gram498_left.bind (run row12112Orientation.signs 26 0x7263b37276b3b263b372b263726376b3b372b263b3728173b263b37271327283726376838690907170637683b263906265326032) = box12112_10_gram499_run0 :=
  box12112_10_gram499_run0_eq

private def box12112_10_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram499_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram499_left : Option (Grid 12) := box12112_10_gram499_leftRows.map Grid.ofRows
private theorem box12112_10_gram499_left_eq : splitChild? row12112Orientation.signs box12112_10_gram499_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram499_left := by decide +kernel

private def box12112_10_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram499_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram499_right : Option (Grid 12) := box12112_10_gram499_rightRows.map Grid.ofRows
private theorem box12112_10_gram499_right_eq : splitChild? row12112Orientation.signs box12112_10_gram499_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram499_right := by decide +kernel

private def box12112_10_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram499_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5635382918251828132))).map Grid.toRows)
private def box12112_10_gram500_run0 : Option (Grid 12) := box12112_10_gram500_run0Rows.map Grid.ofRows
private theorem box12112_10_gram500_run0_eq : (box12112_10_gram499_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5635382918251828132)) = box12112_10_gram500_run0 := by decide +kernel

private theorem box12112_10_gram500_run : box12112_10_gram499_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5635382918251828132) = box12112_10_gram500_run0 :=
  box12112_10_gram500_run0_eq

def box12112_10_gram500 : Tree 12 := .close 8 0x21b7b1a5a194b5635382918251828132
private theorem box12112_10_gram500_checked : box12112_10_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram499_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram500_run (by decide +kernel)

private def box12112_10_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram499_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3728632b1328132))).map Grid.toRows)
private def box12112_10_gram501_run0 : Option (Grid 12) := box12112_10_gram501_run0Rows.map Grid.ofRows
private theorem box12112_10_gram501_run0_eq : (box12112_10_gram499_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3728632b1328132)) = box12112_10_gram501_run0 := by decide +kernel

private theorem box12112_10_gram501_run : box12112_10_gram499_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3728632b1328132) = box12112_10_gram501_run0 :=
  box12112_10_gram501_run0_eq

def box12112_10_gram501 : Tree 12 := .close 11 0xb1a5a194b5636582538291825182b3728632b1328132
private theorem box12112_10_gram501_checked : box12112_10_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram499_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram501_run (by decide +kernel)

def box12112_10_gram499 : Tree 12 := .split 26 0x7263b37276b3b263b372b263726376b3b372b263b3728173b263b37271327283726376838690907170637683b263906265326032 2 8 (-100724403282856) box12112_10_gram500 box12112_10_gram501
private theorem box12112_10_gram499_checked : box12112_10_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram498_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram499_run box12112_10_gram499_left_eq box12112_10_gram499_right_eq box12112_10_gram500_checked box12112_10_gram501_checked

private def box12112_10_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram498_right.bind (run row12112Orientation.signs 19 0xb372b263b3728173b263b37271327283726376838690907170637683b2639162906261326032))).map Grid.toRows)
private def box12112_10_gram502_run0 : Option (Grid 12) := box12112_10_gram502_run0Rows.map Grid.ofRows
private theorem box12112_10_gram502_run0_eq : (box12112_10_gram498_right.bind (run row12112Orientation.signs 19 0xb372b263b3728173b263b37271327283726376838690907170637683b2639162906261326032)) = box12112_10_gram502_run0 := by decide +kernel

private theorem box12112_10_gram502_run : box12112_10_gram498_right.bind (run row12112Orientation.signs 19 0xb372b263b3728173b263b37271327283726376838690907170637683b2639162906261326032) = box12112_10_gram502_run0 :=
  box12112_10_gram502_run0_eq

private def box12112_10_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram502_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram502_left : Option (Grid 12) := box12112_10_gram502_leftRows.map Grid.ofRows
private theorem box12112_10_gram502_left_eq : splitChild? row12112Orientation.signs box12112_10_gram502_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram502_left := by decide +kernel

private def box12112_10_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram502_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram502_right : Option (Grid 12) := box12112_10_gram502_rightRows.map Grid.ofRows
private theorem box12112_10_gram502_right_eq : splitChild? row12112Orientation.signs box12112_10_gram502_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram502_right := by decide +kernel

private def box12112_10_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram502_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5639182518265328132))).map Grid.toRows)
private def box12112_10_gram503_run0 : Option (Grid 12) := box12112_10_gram503_run0Rows.map Grid.ofRows
private theorem box12112_10_gram503_run0_eq : (box12112_10_gram502_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5639182518265328132)) = box12112_10_gram503_run0 := by decide +kernel

private theorem box12112_10_gram503_run : box12112_10_gram502_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b5639182518265328132) = box12112_10_gram503_run0 :=
  box12112_10_gram503_run0_eq

def box12112_10_gram503 : Tree 12 := .close 8 0x21b7b1a5a194b5639182518265328132
private theorem box12112_10_gram503_checked : box12112_10_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram502_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram503_run (by decide +kernel)

private def box12112_10_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram502_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132))).map Grid.toRows)
private def box12112_10_gram504_run0 : Option (Grid 12) := box12112_10_gram504_run0Rows.map Grid.ofRows
private theorem box12112_10_gram504_run0_eq : (box12112_10_gram502_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132)) = box12112_10_gram504_run0 := by decide +kernel

private theorem box12112_10_gram504_run : box12112_10_gram502_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132) = box12112_10_gram504_run0 :=
  box12112_10_gram504_run0_eq

def box12112_10_gram504 : Tree 12 := .close 10 0xb1a5a194b56365825382918251828632b1328132
private theorem box12112_10_gram504_checked : box12112_10_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram502_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram504_run (by decide +kernel)

def box12112_10_gram502 : Tree 12 := .split 19 0xb372b263b3728173b263b37271327283726376838690907170637683b2639162906261326032 2 8 (-100724403282856) box12112_10_gram503 box12112_10_gram504
private theorem box12112_10_gram502_checked : box12112_10_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram498_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram502_run box12112_10_gram502_left_eq box12112_10_gram502_right_eq box12112_10_gram503_checked box12112_10_gram504_checked

def box12112_10_gram498 : Tree 12 := .split 12 0x927172859183936292717283b16286528132613251322130 3 6 (25494626666839) box12112_10_gram499 box12112_10_gram502
private theorem box12112_10_gram498_checked : box12112_10_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram498_run box12112_10_gram498_left_eq box12112_10_gram498_right_eq box12112_10_gram499_checked box12112_10_gram502_checked

def box12112_10_gram496 : Tree 12 := .split 0 0x0 2 3 (68376621243678) box12112_10_gram497 box12112_10_gram498
private theorem box12112_10_gram496_checked : box12112_10_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram496_run box12112_10_gram496_left_eq box12112_10_gram496_right_eq box12112_10_gram497_checked box12112_10_gram498_checked

private def box12112_10_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram495_right.bind (run row12112Orientation.signs 32 0x84524281846154614251213051bab187549695863286a186a8b5b1a5a6858465a19471836183b873b863b5638163658263829182618286326532813251322130b38754969586538692863286b873b86382638163658263826182b372b16286327281b26372638163618286528132))).map Grid.toRows)
private def box12112_10_gram505_run0 : Option (Grid 12) := box12112_10_gram505_run0Rows.map Grid.ofRows
private theorem box12112_10_gram505_run0_eq : (box12112_10_gram495_right.bind (run row12112Orientation.signs 32 0x84524281846154614251213051bab187549695863286a186a8b5b1a5a6858465a19471836183b873b863b5638163658263829182618286326532813251322130b38754969586538692863286b873b86382638163658263826182b372b16286327281b26372638163618286528132)) = box12112_10_gram505_run0 := by decide +kernel

private def box12112_10_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram505_run0.bind (run row12112Orientation.signs 23 0x84524281846154614251213051bab187549695863286a186a8b5b1a5a6858465a19471836183b873b863b5638163))).map Grid.toRows)
private def box12112_10_gram505_run32 : Option (Grid 12) := box12112_10_gram505_run32Rows.map Grid.ofRows
private theorem box12112_10_gram505_run32_eq : (box12112_10_gram505_run0.bind (run row12112Orientation.signs 23 0x84524281846154614251213051bab187549695863286a186a8b5b1a5a6858465a19471836183b873b863b5638163)) = box12112_10_gram505_run32 := by decide +kernel

private theorem box12112_10_gram505_run : box12112_10_gram495_right.bind (run row12112Orientation.signs 55 0x84524281846154614251213051bab187549695863286a186a8b5b1a5a6858465a19471836183b873b863b5638163658263829182618286326532813251322130b38754969586538692863286b873b86382638163658263826182b372b16286327281b26372638163618286528132) = box12112_10_gram505_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x84524281846154614251213051bab187549695863286a186a8b5b1a5a6858465a19471836183b873b863b5638163658263829182618286326532813251322130b38754969586538692863286b873b86382638163658263826182b372b16286327281b26372638163618286528132 box12112_10_gram505_run0_eq (box12112_10_gram505_run32_eq)

def box12112_10_gram505 : Tree 12 := .close 55 0x84524281846154614251213051bab187549695863286a186a8b5b1a5a6858465a19471836183b873b863b5638163658263829182618286326532813251322130b38754969586538692863286b873b86382638163658263826182b372b16286327281b26372638163618286528132
private theorem box12112_10_gram505_checked : box12112_10_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram505_run (by decide +kernel)

def box12112_10_gram495 : Tree 12 := .split 1 0x7683 2 8 (-89047139133546) box12112_10_gram496 box12112_10_gram505
private theorem box12112_10_gram495_checked : box12112_10_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram495_run box12112_10_gram495_left_eq box12112_10_gram495_right_eq box12112_10_gram496_checked box12112_10_gram505_checked

private def box12112_10_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram494_right.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_10_gram506_run0 : Option (Grid 12) := box12112_10_gram506_run0Rows.map Grid.ofRows
private theorem box12112_10_gram506_run0_eq : (box12112_10_gram494_right.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_10_gram506_run0 := by decide +kernel

private theorem box12112_10_gram506_run : box12112_10_gram494_right.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_10_gram506_run0 :=
  box12112_10_gram506_run0_eq

private def box12112_10_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram506_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram506_left : Option (Grid 12) := box12112_10_gram506_leftRows.map Grid.ofRows
private theorem box12112_10_gram506_left_eq : splitChild? row12112Orientation.signs box12112_10_gram506_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram506_left := by decide +kernel

private def box12112_10_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram506_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram506_right : Option (Grid 12) := box12112_10_gram506_rightRows.map Grid.ofRows
private theorem box12112_10_gram506_right_eq : splitChild? row12112Orientation.signs box12112_10_gram506_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram506_right := by decide +kernel

private def box12112_10_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram506_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_10_gram507_run0 : Option (Grid 12) := box12112_10_gram507_run0Rows.map Grid.ofRows
private theorem box12112_10_gram507_run0_eq : (box12112_10_gram506_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_10_gram507_run0 := by decide +kernel

private theorem box12112_10_gram507_run : box12112_10_gram506_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_10_gram507_run0 :=
  box12112_10_gram507_run0_eq

private def box12112_10_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram507_run0 0 0 2 3 (68376621243678) false).map Grid.toRows)
private def box12112_10_gram507_left : Option (Grid 12) := box12112_10_gram507_leftRows.map Grid.ofRows
private theorem box12112_10_gram507_left_eq : splitChild? row12112Orientation.signs box12112_10_gram507_run0 0 0 2 3 (68376621243678) false = box12112_10_gram507_left := by decide +kernel

private def box12112_10_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram507_run0 0 0 2 3 (68376621243678) true).map Grid.toRows)
private def box12112_10_gram507_right : Option (Grid 12) := box12112_10_gram507_rightRows.map Grid.ofRows
private theorem box12112_10_gram507_right_eq : splitChild? row12112Orientation.signs box12112_10_gram507_run0 0 0 2 3 (68376621243678) true = box12112_10_gram507_right := by decide +kernel

private def box12112_10_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram507_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a1947183b563b26372638163b372b172916261329271b16576837283b263726363829182865265328132613251322130))).map Grid.toRows)
private def box12112_10_gram508_run0 : Option (Grid 12) := box12112_10_gram508_run0Rows.map Grid.ofRows
private theorem box12112_10_gram508_run0_eq : (box12112_10_gram507_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a1947183b563b26372638163b372b172916261329271b16576837283b263726363829182865265328132613251322130)) = box12112_10_gram508_run0 := by decide +kernel

private theorem box12112_10_gram508_run : box12112_10_gram507_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a1947183b563b26372638163b372b172916261329271b16576837283b263726363829182865265328132613251322130) = box12112_10_gram508_run0 :=
  box12112_10_gram508_run0_eq

def box12112_10_gram508 : Tree 12 := .close 26 0x21b7b1a5a1947183b563b26372638163b372b172916261329271b16576837283b263726363829182865265328132613251322130
private theorem box12112_10_gram508_checked : box12112_10_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram508_run (by decide +kernel)

private def box12112_10_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram507_right.bind (run row12112Orientation.signs 11 0x9271728391639362b162865265326132513292712130))).map Grid.toRows)
private def box12112_10_gram509_run0 : Option (Grid 12) := box12112_10_gram509_run0Rows.map Grid.ofRows
private theorem box12112_10_gram509_run0_eq : (box12112_10_gram507_right.bind (run row12112Orientation.signs 11 0x9271728391639362b162865265326132513292712130)) = box12112_10_gram509_run0 := by decide +kernel

private theorem box12112_10_gram509_run : box12112_10_gram507_right.bind (run row12112Orientation.signs 11 0x9271728391639362b162865265326132513292712130) = box12112_10_gram509_run0 :=
  box12112_10_gram509_run0_eq

private def box12112_10_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram509_run0 0 0 3 6 (49537980528146) false).map Grid.toRows)
private def box12112_10_gram509_left : Option (Grid 12) := box12112_10_gram509_leftRows.map Grid.ofRows
private theorem box12112_10_gram509_left_eq : splitChild? row12112Orientation.signs box12112_10_gram509_run0 0 0 3 6 (49537980528146) false = box12112_10_gram509_left := by decide +kernel

private def box12112_10_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram509_run0 0 0 3 6 (49537980528146) true).map Grid.toRows)
private def box12112_10_gram509_right : Option (Grid 12) := box12112_10_gram509_rightRows.map Grid.ofRows
private theorem box12112_10_gram509_right_eq : splitChild? row12112Orientation.signs box12112_10_gram509_run0 0 0 3 6 (49537980528146) true = box12112_10_gram509_right := by decide +kernel

private def box12112_10_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram509_left.bind (run row12112Orientation.signs 3 0x728575637683))).map Grid.toRows)
private def box12112_10_gram510_run0 : Option (Grid 12) := box12112_10_gram510_run0Rows.map Grid.ofRows
private theorem box12112_10_gram510_run0_eq : (box12112_10_gram509_left.bind (run row12112Orientation.signs 3 0x728575637683)) = box12112_10_gram510_run0 := by decide +kernel

private theorem box12112_10_gram510_run : box12112_10_gram509_left.bind (run row12112Orientation.signs 3 0x728575637683) = box12112_10_gram510_run0 :=
  box12112_10_gram510_run0_eq

private def box12112_10_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram510_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram510_left : Option (Grid 12) := box12112_10_gram510_leftRows.map Grid.ofRows
private theorem box12112_10_gram510_left_eq : splitChild? row12112Orientation.signs box12112_10_gram510_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram510_left := by decide +kernel

private def box12112_10_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram510_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram510_right : Option (Grid 12) := box12112_10_gram510_rightRows.map Grid.ofRows
private theorem box12112_10_gram510_right_eq : splitChild? row12112Orientation.signs box12112_10_gram510_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram510_right := by decide +kernel

private def box12112_10_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram510_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b26391825182b37265328132b27676837283816353828632))).map Grid.toRows)
private def box12112_10_gram511_run0 : Option (Grid 12) := box12112_10_gram511_run0Rows.map Grid.ofRows
private theorem box12112_10_gram511_run0_eq : (box12112_10_gram510_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b26391825182b37265328132b27676837283816353828632)) = box12112_10_gram511_run0 := by decide +kernel

private theorem box12112_10_gram511_run : box12112_10_gram510_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b26391825182b37265328132b27676837283816353828632) = box12112_10_gram511_run0 :=
  box12112_10_gram511_run0_eq

def box12112_10_gram511 : Tree 12 := .close 16 0x21b7b1a5a194b563b26391825182b37265328132b27676837283816353828632
private theorem box12112_10_gram511_checked : box12112_10_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram510_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram511_run (by decide +kernel)

private def box12112_10_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram510_right.bind (run row12112Orientation.signs 11 0x61949184648343914381846193869182618286328132))).map Grid.toRows)
private def box12112_10_gram512_run0 : Option (Grid 12) := box12112_10_gram512_run0Rows.map Grid.ofRows
private theorem box12112_10_gram512_run0_eq : (box12112_10_gram510_right.bind (run row12112Orientation.signs 11 0x61949184648343914381846193869182618286328132)) = box12112_10_gram512_run0 := by decide +kernel

private theorem box12112_10_gram512_run : box12112_10_gram510_right.bind (run row12112Orientation.signs 11 0x61949184648343914381846193869182618286328132) = box12112_10_gram512_run0 :=
  box12112_10_gram512_run0_eq

def box12112_10_gram512 : Tree 12 := .close 11 0x61949184648343914381846193869182618286328132
private theorem box12112_10_gram512_checked : box12112_10_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram510_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram512_run (by decide +kernel)

def box12112_10_gram510 : Tree 12 := .split 3 0x728575637683 2 8 (-100724403282856) box12112_10_gram511 box12112_10_gram512
private theorem box12112_10_gram510_checked : box12112_10_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram510_run box12112_10_gram510_left_eq box12112_10_gram510_right_eq box12112_10_gram511_checked box12112_10_gram512_checked

private def box12112_10_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram509_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b2635182b37281328173b26371327283728575637263a1947683916265326132))).map Grid.toRows)
private def box12112_10_gram513_run0 : Option (Grid 12) := box12112_10_gram513_run0Rows.map Grid.ofRows
private theorem box12112_10_gram513_run0_eq : (box12112_10_gram509_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b2635182b37281328173b26371327283728575637263a1947683916265326132)) = box12112_10_gram513_run0 := by decide +kernel

private theorem box12112_10_gram513_run : box12112_10_gram509_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b2635182b37281328173b26371327283728575637263a1947683916265326132) = box12112_10_gram513_run0 :=
  box12112_10_gram513_run0_eq

def box12112_10_gram513 : Tree 12 := .close 19 0x21b7b1a5b563b2635182b37281328173b26371327283728575637263a1947683916265326132
private theorem box12112_10_gram513_checked : box12112_10_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram513_run (by decide +kernel)

def box12112_10_gram509 : Tree 12 := .split 11 0x9271728391639362b162865265326132513292712130 3 6 (49537980528146) box12112_10_gram510 box12112_10_gram513
private theorem box12112_10_gram509_checked : box12112_10_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram507_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram509_run box12112_10_gram509_left_eq box12112_10_gram509_right_eq box12112_10_gram510_checked box12112_10_gram513_checked

def box12112_10_gram507 : Tree 12 := .split 1 0x7285 2 3 (68376621243678) box12112_10_gram508 box12112_10_gram509
private theorem box12112_10_gram507_checked : box12112_10_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram507_run box12112_10_gram507_left_eq box12112_10_gram507_right_eq box12112_10_gram508_checked box12112_10_gram509_checked

private def box12112_10_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram506_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_10_gram514_run0 : Option (Grid 12) := box12112_10_gram514_run0Rows.map Grid.ofRows
private theorem box12112_10_gram514_run0_eq : (box12112_10_gram506_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_10_gram514_run0 := by decide +kernel

private theorem box12112_10_gram514_run : box12112_10_gram506_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_10_gram514_run0 :=
  box12112_10_gram514_run0_eq

def box12112_10_gram514 : Tree 12 := .close 2 0x86528632
private theorem box12112_10_gram514_checked : box12112_10_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram514_run (by decide +kernel)

def box12112_10_gram506 : Tree 12 := .split 3 0x756376836532 2 8 (-89047139133546) box12112_10_gram507 box12112_10_gram514
private theorem box12112_10_gram506_checked : box12112_10_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram506_run box12112_10_gram506_left_eq box12112_10_gram506_right_eq box12112_10_gram507_checked box12112_10_gram514_checked

def box12112_10_gram494 : Tree 12 := .split 4 0x5120506360322130 3 6 (37516303597493) box12112_10_gram495 box12112_10_gram506
private theorem box12112_10_gram494_checked : box12112_10_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram492_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram494_run box12112_10_gram494_left_eq box12112_10_gram494_right_eq box12112_10_gram495_checked box12112_10_gram506_checked

def box12112_10_gram492 : Tree 12 := .split 0 0x0 2 3 (51912265575014) box12112_10_gram493 box12112_10_gram494
private theorem box12112_10_gram492_checked : box12112_10_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram491_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram492_run box12112_10_gram492_left_eq box12112_10_gram492_right_eq box12112_10_gram493_checked box12112_10_gram494_checked

private def box12112_10_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram491_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_10_gram515_run0 : Option (Grid 12) := box12112_10_gram515_run0Rows.map Grid.ofRows
private theorem box12112_10_gram515_run0_eq : (box12112_10_gram491_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_10_gram515_run0 := by decide +kernel

private theorem box12112_10_gram515_run : box12112_10_gram491_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_10_gram515_run0 :=
  box12112_10_gram515_run0_eq

def box12112_10_gram515 : Tree 12 := .close 3 0x836286528632
private theorem box12112_10_gram515_checked : box12112_10_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram515_run (by decide +kernel)

def box12112_10_gram491 : Tree 12 := .split 3 0x613065326032 2 8 (-65692610834926) box12112_10_gram492 box12112_10_gram515
private theorem box12112_10_gram491_checked : box12112_10_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram490_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram491_run box12112_10_gram491_left_eq box12112_10_gram491_right_eq box12112_10_gram492_checked box12112_10_gram515_checked

private def box12112_10_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram490_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_10_gram516_run0 : Option (Grid 12) := box12112_10_gram516_run0Rows.map Grid.ofRows
private theorem box12112_10_gram516_run0_eq : (box12112_10_gram490_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_10_gram516_run0 := by decide +kernel

private theorem box12112_10_gram516_run : box12112_10_gram490_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_10_gram516_run0 :=
  box12112_10_gram516_run0_eq

private def box12112_10_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram516_run0 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram516_left : Option (Grid 12) := box12112_10_gram516_leftRows.map Grid.ofRows
private theorem box12112_10_gram516_left_eq : splitChild? row12112Orientation.signs box12112_10_gram516_run0 0 0 2 8 (-65692610834926) false = box12112_10_gram516_left := by decide +kernel

private def box12112_10_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram516_run0 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram516_right : Option (Grid 12) := box12112_10_gram516_rightRows.map Grid.ofRows
private theorem box12112_10_gram516_right_eq : splitChild? row12112Orientation.signs box12112_10_gram516_run0 0 0 2 8 (-65692610834926) true = box12112_10_gram516_right := by decide +kernel

private def box12112_10_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram516_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_10_gram517_run0 : Option (Grid 12) := box12112_10_gram517_run0Rows.map Grid.ofRows
private theorem box12112_10_gram517_run0_eq : (box12112_10_gram516_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_10_gram517_run0 := by decide +kernel

private theorem box12112_10_gram517_run : box12112_10_gram516_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_10_gram517_run0 :=
  box12112_10_gram517_run0_eq

private def box12112_10_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram517_run0 0 0 2 3 (51912265575014) false).map Grid.toRows)
private def box12112_10_gram517_left : Option (Grid 12) := box12112_10_gram517_leftRows.map Grid.ofRows
private theorem box12112_10_gram517_left_eq : splitChild? row12112Orientation.signs box12112_10_gram517_run0 0 0 2 3 (51912265575014) false = box12112_10_gram517_left := by decide +kernel

private def box12112_10_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram517_run0 0 0 2 3 (51912265575014) true).map Grid.toRows)
private def box12112_10_gram517_right : Option (Grid 12) := box12112_10_gram517_rightRows.map Grid.ofRows
private theorem box12112_10_gram517_right_eq : splitChild? row12112Orientation.signs box12112_10_gram517_run0 0 0 2 3 (51912265575014) true = box12112_10_gram517_right := by decide +kernel

private def box12112_10_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram517_left.bind (run row12112Orientation.signs 13 0x3276768372838263638286207285826580628652863265326032))).map Grid.toRows)
private def box12112_10_gram518_run0 : Option (Grid 12) := box12112_10_gram518_run0Rows.map Grid.ofRows
private theorem box12112_10_gram518_run0_eq : (box12112_10_gram517_left.bind (run row12112Orientation.signs 13 0x3276768372838263638286207285826580628652863265326032)) = box12112_10_gram518_run0 := by decide +kernel

private theorem box12112_10_gram518_run : box12112_10_gram517_left.bind (run row12112Orientation.signs 13 0x3276768372838263638286207285826580628652863265326032) = box12112_10_gram518_run0 :=
  box12112_10_gram518_run0_eq

def box12112_10_gram518 : Tree 12 := .close 13 0x3276768372838263638286207285826580628652863265326032
private theorem box12112_10_gram518_checked : box12112_10_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram517_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram518_run (by decide +kernel)

private def box12112_10_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram517_right.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_10_gram519_run0 : Option (Grid 12) := box12112_10_gram519_run0Rows.map Grid.ofRows
private theorem box12112_10_gram519_run0_eq : (box12112_10_gram517_right.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_10_gram519_run0 := by decide +kernel

private theorem box12112_10_gram519_run : box12112_10_gram517_right.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_10_gram519_run0 :=
  box12112_10_gram519_run0_eq

private def box12112_10_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram519_run0 0 0 3 6 (85603011320107) false).map Grid.toRows)
private def box12112_10_gram519_left : Option (Grid 12) := box12112_10_gram519_leftRows.map Grid.ofRows
private theorem box12112_10_gram519_left_eq : splitChild? row12112Orientation.signs box12112_10_gram519_run0 0 0 3 6 (85603011320107) false = box12112_10_gram519_left := by decide +kernel

private def box12112_10_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram519_run0 0 0 3 6 (85603011320107) true).map Grid.toRows)
private def box12112_10_gram519_right : Option (Grid 12) := box12112_10_gram519_rightRows.map Grid.ofRows
private theorem box12112_10_gram519_right_eq : splitChild? row12112Orientation.signs box12112_10_gram519_run0 0 0 3 6 (85603011320107) true = box12112_10_gram519_right := by decide +kernel

private def box12112_10_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram519_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_10_gram520_run0 : Option (Grid 12) := box12112_10_gram520_run0Rows.map Grid.ofRows
private theorem box12112_10_gram520_run0_eq : (box12112_10_gram519_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_10_gram520_run0 := by decide +kernel

private theorem box12112_10_gram520_run : box12112_10_gram519_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_10_gram520_run0 :=
  box12112_10_gram520_run0_eq

private def box12112_10_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram520_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram520_left : Option (Grid 12) := box12112_10_gram520_leftRows.map Grid.ofRows
private theorem box12112_10_gram520_left_eq : splitChild? row12112Orientation.signs box12112_10_gram520_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram520_left := by decide +kernel

private def box12112_10_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram520_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram520_right : Option (Grid 12) := box12112_10_gram520_rightRows.map Grid.ofRows
private theorem box12112_10_gram520_right_eq : splitChild? row12112Orientation.signs box12112_10_gram520_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram520_right := by decide +kernel

private theorem box12112_10_gram521_run : box12112_10_gram520_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram520_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram520_left

private def box12112_10_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram520_left 0 0 2 3 (68376621243678) false).map Grid.toRows)
private def box12112_10_gram521_left : Option (Grid 12) := box12112_10_gram521_leftRows.map Grid.ofRows
private theorem box12112_10_gram521_left_eq : splitChild? row12112Orientation.signs box12112_10_gram520_left 0 0 2 3 (68376621243678) false = box12112_10_gram521_left := by decide +kernel

private def box12112_10_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram520_left 0 0 2 3 (68376621243678) true).map Grid.toRows)
private def box12112_10_gram521_right : Option (Grid 12) := box12112_10_gram521_rightRows.map Grid.ofRows
private theorem box12112_10_gram521_right_eq : splitChild? row12112Orientation.signs box12112_10_gram520_left 0 0 2 3 (68376621243678) true = box12112_10_gram521_right := by decide +kernel

private def box12112_10_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram521_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_10_gram522_run0 : Option (Grid 12) := box12112_10_gram522_run0Rows.map Grid.ofRows
private theorem box12112_10_gram522_run0_eq : (box12112_10_gram521_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_10_gram522_run0 := by decide +kernel

private theorem box12112_10_gram522_run : box12112_10_gram521_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_10_gram522_run0 :=
  box12112_10_gram522_run0_eq

def box12112_10_gram522 : Tree 12 := .close 3 0x865286326532
private theorem box12112_10_gram522_checked : box12112_10_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram522_run (by decide +kernel)

private def box12112_10_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram521_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063513260322130))).map Grid.toRows)
private def box12112_10_gram523_run0 : Option (Grid 12) := box12112_10_gram523_run0Rows.map Grid.ofRows
private theorem box12112_10_gram523_run0_eq : (box12112_10_gram521_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063513260322130)) = box12112_10_gram523_run0 := by decide +kernel

private theorem box12112_10_gram523_run : box12112_10_gram521_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063513260322130) = box12112_10_gram523_run0 :=
  box12112_10_gram523_run0_eq

private def box12112_10_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram523_run0 0 0 3 6 (73581334389453) false).map Grid.toRows)
private def box12112_10_gram523_left : Option (Grid 12) := box12112_10_gram523_leftRows.map Grid.ofRows
private theorem box12112_10_gram523_left_eq : splitChild? row12112Orientation.signs box12112_10_gram523_run0 0 0 3 6 (73581334389453) false = box12112_10_gram523_left := by decide +kernel

private def box12112_10_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram523_run0 0 0 3 6 (73581334389453) true).map Grid.toRows)
private def box12112_10_gram523_right : Option (Grid 12) := box12112_10_gram523_rightRows.map Grid.ofRows
private theorem box12112_10_gram523_right_eq : splitChild? row12112Orientation.signs box12112_10_gram523_run0 0 0 3 6 (73581334389453) true = box12112_10_gram523_right := by decide +kernel

private def box12112_10_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram523_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271327283b26372637285a19476837563916265326132))).map Grid.toRows)
private def box12112_10_gram524_run0 : Option (Grid 12) := box12112_10_gram524_run0Rows.map Grid.ofRows
private theorem box12112_10_gram524_run0_eq : (box12112_10_gram523_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271327283b26372637285a19476837563916265326132)) = box12112_10_gram524_run0 := by decide +kernel

private theorem box12112_10_gram524_run : box12112_10_gram523_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271327283b26372637285a19476837563916265326132) = box12112_10_gram524_run0 :=
  box12112_10_gram524_run0_eq

def box12112_10_gram524 : Tree 12 := .close 16 0x21b7b1a5b563b263b37271327283b26372637285a19476837563916265326132
private theorem box12112_10_gram524_checked : box12112_10_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram523_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram524_run (by decide +kernel)

private def box12112_10_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram523_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b17271327283b26372637285a1947563916265326132))).map Grid.toRows)
private def box12112_10_gram525_run0 : Option (Grid 12) := box12112_10_gram525_run0Rows.map Grid.ofRows
private theorem box12112_10_gram525_run0_eq : (box12112_10_gram523_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b17271327283b26372637285a1947563916265326132)) = box12112_10_gram525_run0 := by decide +kernel

private theorem box12112_10_gram525_run : box12112_10_gram523_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b17271327283b26372637285a1947563916265326132) = box12112_10_gram525_run0 :=
  box12112_10_gram525_run0_eq

def box12112_10_gram525 : Tree 12 := .close 16 0x21b7b1a5b563b263b372b17271327283b26372637285a1947563916265326132
private theorem box12112_10_gram525_checked : box12112_10_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram523_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram525_run (by decide +kernel)

def box12112_10_gram523 : Tree 12 := .split 9 0x9271b160728575637263b063513260322130 3 6 (73581334389453) box12112_10_gram524 box12112_10_gram525
private theorem box12112_10_gram523_checked : box12112_10_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram521_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram523_run box12112_10_gram523_left_eq box12112_10_gram523_right_eq box12112_10_gram524_checked box12112_10_gram525_checked

def box12112_10_gram521 : Tree 12 := .split 0 0x0 2 3 (68376621243678) box12112_10_gram522 box12112_10_gram523
private theorem box12112_10_gram521_checked : box12112_10_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram520_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram521_run box12112_10_gram521_left_eq box12112_10_gram521_right_eq box12112_10_gram522_checked box12112_10_gram523_checked

private def box12112_10_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram520_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_10_gram526_run0 : Option (Grid 12) := box12112_10_gram526_run0Rows.map Grid.ofRows
private theorem box12112_10_gram526_run0_eq : (box12112_10_gram520_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_10_gram526_run0 := by decide +kernel

private theorem box12112_10_gram526_run : box12112_10_gram520_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_10_gram526_run0 :=
  box12112_10_gram526_run0_eq

def box12112_10_gram526 : Tree 12 := .close 2 0x86528632
private theorem box12112_10_gram526_checked : box12112_10_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram520_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram526_run (by decide +kernel)

def box12112_10_gram520 : Tree 12 := .split 1 0x7683 2 8 (-89047139133546) box12112_10_gram521 box12112_10_gram526
private theorem box12112_10_gram520_checked : box12112_10_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram519_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram520_run box12112_10_gram520_left_eq box12112_10_gram520_right_eq box12112_10_gram521_checked box12112_10_gram526_checked

private def box12112_10_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram519_right.bind (run row12112Orientation.signs 10 0xb387b87375637263b3627683b263865265326032))).map Grid.toRows)
private def box12112_10_gram527_run0 : Option (Grid 12) := box12112_10_gram527_run0Rows.map Grid.ofRows
private theorem box12112_10_gram527_run0_eq : (box12112_10_gram519_right.bind (run row12112Orientation.signs 10 0xb387b87375637263b3627683b263865265326032)) = box12112_10_gram527_run0 := by decide +kernel

private theorem box12112_10_gram527_run : box12112_10_gram519_right.bind (run row12112Orientation.signs 10 0xb387b87375637263b3627683b263865265326032) = box12112_10_gram527_run0 :=
  box12112_10_gram527_run0_eq

private def box12112_10_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram527_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram527_left : Option (Grid 12) := box12112_10_gram527_leftRows.map Grid.ofRows
private theorem box12112_10_gram527_left_eq : splitChild? row12112Orientation.signs box12112_10_gram527_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram527_left := by decide +kernel

private def box12112_10_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram527_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram527_right : Option (Grid 12) := box12112_10_gram527_rightRows.map Grid.ofRows
private theorem box12112_10_gram527_right_eq : splitChild? row12112Orientation.signs box12112_10_gram527_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram527_right := by decide +kernel

private def box12112_10_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram527_left.bind (run row12112Orientation.signs 13 0x32b6b283b873b372b362b263b372b3627283b263b3727285b263))).map Grid.toRows)
private def box12112_10_gram528_run0 : Option (Grid 12) := box12112_10_gram528_run0Rows.map Grid.ofRows
private theorem box12112_10_gram528_run0_eq : (box12112_10_gram527_left.bind (run row12112Orientation.signs 13 0x32b6b283b873b372b362b263b372b3627283b263b3727285b263)) = box12112_10_gram528_run0 := by decide +kernel

private theorem box12112_10_gram528_run : box12112_10_gram527_left.bind (run row12112Orientation.signs 13 0x32b6b283b873b372b362b263b372b3627283b263b3727285b263) = box12112_10_gram528_run0 :=
  box12112_10_gram528_run0_eq

def box12112_10_gram528 : Tree 12 := .close 13 0x32b6b283b873b372b362b263b372b3627283b263b3727285b263
private theorem box12112_10_gram528_checked : box12112_10_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram528_run (by decide +kernel)

private def box12112_10_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram527_right.bind (run row12112Orientation.signs 2 0x80628632))).map Grid.toRows)
private def box12112_10_gram529_run0 : Option (Grid 12) := box12112_10_gram529_run0Rows.map Grid.ofRows
private theorem box12112_10_gram529_run0_eq : (box12112_10_gram527_right.bind (run row12112Orientation.signs 2 0x80628632)) = box12112_10_gram529_run0 := by decide +kernel

private theorem box12112_10_gram529_run : box12112_10_gram527_right.bind (run row12112Orientation.signs 2 0x80628632) = box12112_10_gram529_run0 :=
  box12112_10_gram529_run0_eq

def box12112_10_gram529 : Tree 12 := .close 2 0x80628632
private theorem box12112_10_gram529_checked : box12112_10_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram529_run (by decide +kernel)

def box12112_10_gram527 : Tree 12 := .split 10 0xb387b87375637263b3627683b263865265326032 2 8 (-89047139133546) box12112_10_gram528 box12112_10_gram529
private theorem box12112_10_gram527_checked : box12112_10_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram519_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram527_run box12112_10_gram527_left_eq box12112_10_gram527_right_eq box12112_10_gram528_checked box12112_10_gram529_checked

def box12112_10_gram519 : Tree 12 := .split 4 0x5162653261322130 3 6 (85603011320107) box12112_10_gram520 box12112_10_gram527
private theorem box12112_10_gram519_checked : box12112_10_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram517_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram519_run box12112_10_gram519_left_eq box12112_10_gram519_right_eq box12112_10_gram520_checked box12112_10_gram527_checked

def box12112_10_gram517 : Tree 12 := .split 1 0x6582 2 3 (51912265575014) box12112_10_gram518 box12112_10_gram519
private theorem box12112_10_gram517_checked : box12112_10_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram516_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram517_run box12112_10_gram517_left_eq box12112_10_gram517_right_eq box12112_10_gram518_checked box12112_10_gram519_checked

private def box12112_10_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram516_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_10_gram530_run0 : Option (Grid 12) := box12112_10_gram530_run0Rows.map Grid.ofRows
private theorem box12112_10_gram530_run0_eq : (box12112_10_gram516_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_10_gram530_run0 := by decide +kernel

private theorem box12112_10_gram530_run : box12112_10_gram516_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_10_gram530_run0 :=
  box12112_10_gram530_run0_eq

private def box12112_10_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram530_run0 0 0 2 3 (51912265575014) false).map Grid.toRows)
private def box12112_10_gram530_left : Option (Grid 12) := box12112_10_gram530_leftRows.map Grid.ofRows
private theorem box12112_10_gram530_left_eq : splitChild? row12112Orientation.signs box12112_10_gram530_run0 0 0 2 3 (51912265575014) false = box12112_10_gram530_left := by decide +kernel

private def box12112_10_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram530_run0 0 0 2 3 (51912265575014) true).map Grid.toRows)
private def box12112_10_gram530_right : Option (Grid 12) := box12112_10_gram530_rightRows.map Grid.ofRows
private theorem box12112_10_gram530_right_eq : splitChild? row12112Orientation.signs box12112_10_gram530_run0 0 0 2 3 (51912265575014) true = box12112_10_gram530_right := by decide +kernel

private def box12112_10_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram530_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_10_gram531_run0 : Option (Grid 12) := box12112_10_gram531_run0Rows.map Grid.ofRows
private theorem box12112_10_gram531_run0_eq : (box12112_10_gram530_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_10_gram531_run0 := by decide +kernel

private theorem box12112_10_gram531_run : box12112_10_gram530_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_10_gram531_run0 :=
  box12112_10_gram531_run0_eq

def box12112_10_gram531 : Tree 12 := .close 2 0x63526532
private theorem box12112_10_gram531_checked : box12112_10_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram530_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram531_run (by decide +kernel)

private def box12112_10_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram530_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_10_gram532_run0 : Option (Grid 12) := box12112_10_gram532_run0Rows.map Grid.ofRows
private theorem box12112_10_gram532_run0_eq : (box12112_10_gram530_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_10_gram532_run0 := by decide +kernel

private theorem box12112_10_gram532_run : box12112_10_gram530_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_10_gram532_run0 :=
  box12112_10_gram532_run0_eq

def box12112_10_gram532 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_10_gram532_checked : box12112_10_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram530_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram532_run (by decide +kernel)

def box12112_10_gram530 : Tree 12 := .split 1 0x6582 2 3 (51912265575014) box12112_10_gram531 box12112_10_gram532
private theorem box12112_10_gram530_checked : box12112_10_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram516_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram530_run box12112_10_gram530_left_eq box12112_10_gram530_right_eq box12112_10_gram531_checked box12112_10_gram532_checked

def box12112_10_gram516 : Tree 12 := .split 2 0x61308673 2 8 (-65692610834926) box12112_10_gram517 box12112_10_gram530
private theorem box12112_10_gram516_checked : box12112_10_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram490_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram516_run box12112_10_gram516_left_eq box12112_10_gram516_right_eq box12112_10_gram517_checked box12112_10_gram530_checked

def box12112_10_gram490 : Tree 12 := .split 0 0x0 3 6 (61559657458800) box12112_10_gram491 box12112_10_gram516
theorem box12112_10_gram490_checked : box12112_10_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram489_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram490_run box12112_10_gram490_left_eq box12112_10_gram490_right_eq box12112_10_gram491_checked box12112_10_gram516_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

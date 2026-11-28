module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram491_left.bind (run row12112Orientation.signs 3 0x512072635063))).map Grid.toRows)
private def box12112_24_gram492_run0 : Option (Grid 12) := box12112_24_gram492_run0Rows.map Grid.ofRows
private theorem box12112_24_gram492_run0_eq : (box12112_24_gram491_left.bind (run row12112Orientation.signs 3 0x512072635063)) = box12112_24_gram492_run0 := by decide +kernel

private theorem box12112_24_gram492_run : box12112_24_gram491_left.bind (run row12112Orientation.signs 3 0x512072635063) = box12112_24_gram492_run0 :=
  box12112_24_gram492_run0_eq

private def box12112_24_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram492_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram492_left : Option (Grid 12) := box12112_24_gram492_leftRows.map Grid.ofRows
private theorem box12112_24_gram492_left_eq : splitChild? row12112Orientation.signs box12112_24_gram492_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram492_left := by decide +kernel

private def box12112_24_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram492_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram492_right : Option (Grid 12) := box12112_24_gram492_rightRows.map Grid.ofRows
private theorem box12112_24_gram492_right_eq : splitChild? row12112Orientation.signs box12112_24_gram492_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram492_right := by decide +kernel

private theorem box12112_24_gram493_run : box12112_24_gram492_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram492_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram492_left

private def box12112_24_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram492_left 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram493_left : Option (Grid 12) := box12112_24_gram493_leftRows.map Grid.ofRows
private theorem box12112_24_gram493_left_eq : splitChild? row12112Orientation.signs box12112_24_gram492_left 0 0 2 3 (74430653756800) false = box12112_24_gram493_left := by decide +kernel

private def box12112_24_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram492_left 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram493_right : Option (Grid 12) := box12112_24_gram493_rightRows.map Grid.ofRows
private theorem box12112_24_gram493_right_eq : splitChild? row12112Orientation.signs box12112_24_gram492_left 0 0 2 3 (74430653756800) true = box12112_24_gram493_right := by decide +kernel

private def box12112_24_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram493_left.bind (run row12112Orientation.signs 3 0x7283b1622130))).map Grid.toRows)
private def box12112_24_gram494_run0 : Option (Grid 12) := box12112_24_gram494_run0Rows.map Grid.ofRows
private theorem box12112_24_gram494_run0_eq : (box12112_24_gram493_left.bind (run row12112Orientation.signs 3 0x7283b1622130)) = box12112_24_gram494_run0 := by decide +kernel

private theorem box12112_24_gram494_run : box12112_24_gram493_left.bind (run row12112Orientation.signs 3 0x7283b1622130) = box12112_24_gram494_run0 :=
  box12112_24_gram494_run0_eq

private def box12112_24_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram494_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram494_left : Option (Grid 12) := box12112_24_gram494_leftRows.map Grid.ofRows
private theorem box12112_24_gram494_left_eq : splitChild? row12112Orientation.signs box12112_24_gram494_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram494_left := by decide +kernel

private def box12112_24_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram494_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram494_right : Option (Grid 12) := box12112_24_gram494_rightRows.map Grid.ofRows
private theorem box12112_24_gram494_right_eq : splitChild? row12112Orientation.signs box12112_24_gram494_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram494_right := by decide +kernel

private def box12112_24_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram494_left.bind (run row12112Orientation.signs 6 0x816386328673763261326032))).map Grid.toRows)
private def box12112_24_gram495_run0 : Option (Grid 12) := box12112_24_gram495_run0Rows.map Grid.ofRows
private theorem box12112_24_gram495_run0_eq : (box12112_24_gram494_left.bind (run row12112Orientation.signs 6 0x816386328673763261326032)) = box12112_24_gram495_run0 := by decide +kernel

private theorem box12112_24_gram495_run : box12112_24_gram494_left.bind (run row12112Orientation.signs 6 0x816386328673763261326032) = box12112_24_gram495_run0 :=
  box12112_24_gram495_run0_eq

private def box12112_24_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram495_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram495_left : Option (Grid 12) := box12112_24_gram495_leftRows.map Grid.ofRows
private theorem box12112_24_gram495_left_eq : splitChild? row12112Orientation.signs box12112_24_gram495_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram495_left := by decide +kernel

private def box12112_24_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram495_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram495_right : Option (Grid 12) := box12112_24_gram495_rightRows.map Grid.ofRows
private theorem box12112_24_gram495_right_eq : splitChild? row12112Orientation.signs box12112_24_gram495_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram495_right := by decide +kernel

private def box12112_24_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram495_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b26395829182713292719286b3767683728371838063538286328132))).map Grid.toRows)
private def box12112_24_gram496_run0 : Option (Grid 12) := box12112_24_gram496_run0Rows.map Grid.ofRows
private theorem box12112_24_gram496_run0_eq : (box12112_24_gram495_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b26395829182713292719286b3767683728371838063538286328132)) = box12112_24_gram496_run0 := by decide +kernel

private theorem box12112_24_gram496_run : box12112_24_gram495_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b26395829182713292719286b3767683728371838063538286328132) = box12112_24_gram496_run0 :=
  box12112_24_gram496_run0_eq

private def box12112_24_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram496_run0 0 0 2 3 (66456905044743) false).map Grid.toRows)
private def box12112_24_gram496_left : Option (Grid 12) := box12112_24_gram496_leftRows.map Grid.ofRows
private theorem box12112_24_gram496_left_eq : splitChild? row12112Orientation.signs box12112_24_gram496_run0 0 0 2 3 (66456905044743) false = box12112_24_gram496_left := by decide +kernel

private def box12112_24_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram496_run0 0 0 2 3 (66456905044743) true).map Grid.toRows)
private def box12112_24_gram496_right : Option (Grid 12) := box12112_24_gram496_rightRows.map Grid.ofRows
private theorem box12112_24_gram496_right_eq : splitChild? row12112Orientation.signs box12112_24_gram496_run0 0 0 2 3 (66456905044743) true = box12112_24_gram496_right := by decide +kernel

private def box12112_24_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram496_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263658291825182b372863265328132713251322130))).map Grid.toRows)
private def box12112_24_gram497_run0 : Option (Grid 12) := box12112_24_gram497_run0Rows.map Grid.ofRows
private theorem box12112_24_gram497_run0_eq : (box12112_24_gram496_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263658291825182b372863265328132713251322130)) = box12112_24_gram497_run0 := by decide +kernel

private theorem box12112_24_gram497_run : box12112_24_gram496_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263658291825182b372863265328132713251322130) = box12112_24_gram497_run0 :=
  box12112_24_gram497_run0_eq

def box12112_24_gram497 : Tree 12 := .close 16 0x21b7b1a5a1947283b563b263658291825182b372863265328132713251322130
private theorem box12112_24_gram497_checked : box12112_24_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram496_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram497_run (by decide +kernel)

private def box12112_24_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram496_right.bind (run row12112Orientation.signs 18 0x849184618690918061988196908691829082905286328132613280326032503292712130))).map Grid.toRows)
private def box12112_24_gram498_run0 : Option (Grid 12) := box12112_24_gram498_run0Rows.map Grid.ofRows
private theorem box12112_24_gram498_run0_eq : (box12112_24_gram496_right.bind (run row12112Orientation.signs 18 0x849184618690918061988196908691829082905286328132613280326032503292712130)) = box12112_24_gram498_run0 := by decide +kernel

private theorem box12112_24_gram498_run : box12112_24_gram496_right.bind (run row12112Orientation.signs 18 0x849184618690918061988196908691829082905286328132613280326032503292712130) = box12112_24_gram498_run0 :=
  box12112_24_gram498_run0_eq

def box12112_24_gram498 : Tree 12 := .close 18 0x849184618690918061988196908691829082905286328132613280326032503292712130
private theorem box12112_24_gram498_checked : box12112_24_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram496_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram498_run (by decide +kernel)

def box12112_24_gram496 : Tree 12 := .split 20 0xb263b372b263b372b263b372b26395829182713292719286b3767683728371838063538286328132 2 3 (66456905044743) box12112_24_gram497 box12112_24_gram498
private theorem box12112_24_gram496_checked : box12112_24_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram496_run box12112_24_gram496_left_eq box12112_24_gram496_right_eq box12112_24_gram497_checked box12112_24_gram498_checked

private def box12112_24_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram495_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276768372838632))).map Grid.toRows)
private def box12112_24_gram499_run0 : Option (Grid 12) := box12112_24_gram499_run0Rows.map Grid.ofRows
private theorem box12112_24_gram499_run0_eq : (box12112_24_gram495_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276768372838632)) = box12112_24_gram499_run0 := by decide +kernel

private theorem box12112_24_gram499_run : box12112_24_gram495_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276768372838632) = box12112_24_gram499_run0 :=
  box12112_24_gram499_run0_eq

private def box12112_24_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram499_run0 0 0 2 3 (66456905044743) false).map Grid.toRows)
private def box12112_24_gram499_left : Option (Grid 12) := box12112_24_gram499_leftRows.map Grid.ofRows
private theorem box12112_24_gram499_left_eq : splitChild? row12112Orientation.signs box12112_24_gram499_run0 0 0 2 3 (66456905044743) false = box12112_24_gram499_left := by decide +kernel

private def box12112_24_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram499_run0 0 0 2 3 (66456905044743) true).map Grid.toRows)
private def box12112_24_gram499_right : Option (Grid 12) := box12112_24_gram499_rightRows.map Grid.ofRows
private theorem box12112_24_gram499_right_eq : splitChild? row12112Orientation.signs box12112_24_gram499_run0 0 0 2 3 (66456905044743) true = box12112_24_gram499_right := by decide +kernel

private def box12112_24_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram499_left.bind (run row12112Orientation.signs 23 0x107371b27132703272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130))).map Grid.toRows)
private def box12112_24_gram500_run0 : Option (Grid 12) := box12112_24_gram500_run0Rows.map Grid.ofRows
private theorem box12112_24_gram500_run0_eq : (box12112_24_gram499_left.bind (run row12112Orientation.signs 23 0x107371b27132703272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130)) = box12112_24_gram500_run0 := by decide +kernel

private theorem box12112_24_gram500_run : box12112_24_gram499_left.bind (run row12112Orientation.signs 23 0x107371b27132703272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130) = box12112_24_gram500_run0 :=
  box12112_24_gram500_run0_eq

def box12112_24_gram500 : Tree 12 := .close 23 0x107371b27132703272b1b271b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130
private theorem box12112_24_gram500_checked : box12112_24_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram499_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram500_run (by decide +kernel)

private def box12112_24_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram499_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_24_gram501_run0 : Option (Grid 12) := box12112_24_gram501_run0Rows.map Grid.ofRows
private theorem box12112_24_gram501_run0_eq : (box12112_24_gram499_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_24_gram501_run0 := by decide +kernel

private theorem box12112_24_gram501_run : box12112_24_gram499_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_24_gram501_run0 :=
  box12112_24_gram501_run0_eq

def box12112_24_gram501 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_24_gram501_checked : box12112_24_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram499_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram501_run (by decide +kernel)

def box12112_24_gram499 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b276768372838632 2 3 (66456905044743) box12112_24_gram500 box12112_24_gram501
private theorem box12112_24_gram499_checked : box12112_24_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram499_run box12112_24_gram499_left_eq box12112_24_gram499_right_eq box12112_24_gram500_checked box12112_24_gram501_checked

def box12112_24_gram495 : Tree 12 := .split 6 0x816386328673763261326032 2 8 (-106133392324147) box12112_24_gram496 box12112_24_gram499
private theorem box12112_24_gram495_checked : box12112_24_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram495_run box12112_24_gram495_left_eq box12112_24_gram495_right_eq box12112_24_gram496_checked box12112_24_gram499_checked

private def box12112_24_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram494_right.bind (run row12112Orientation.signs 7 0xb276768381638632867376326132))).map Grid.toRows)
private def box12112_24_gram502_run0 : Option (Grid 12) := box12112_24_gram502_run0Rows.map Grid.ofRows
private theorem box12112_24_gram502_run0_eq : (box12112_24_gram494_right.bind (run row12112Orientation.signs 7 0xb276768381638632867376326132)) = box12112_24_gram502_run0 := by decide +kernel

private theorem box12112_24_gram502_run : box12112_24_gram494_right.bind (run row12112Orientation.signs 7 0xb276768381638632867376326132) = box12112_24_gram502_run0 :=
  box12112_24_gram502_run0_eq

private def box12112_24_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram502_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram502_left : Option (Grid 12) := box12112_24_gram502_leftRows.map Grid.ofRows
private theorem box12112_24_gram502_left_eq : splitChild? row12112Orientation.signs box12112_24_gram502_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram502_left := by decide +kernel

private def box12112_24_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram502_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram502_right : Option (Grid 12) := box12112_24_gram502_rightRows.map Grid.ofRows
private theorem box12112_24_gram502_right_eq : splitChild? row12112Orientation.signs box12112_24_gram502_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram502_right := by decide +kernel

private def box12112_24_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram502_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727283))).map Grid.toRows)
private def box12112_24_gram503_run0 : Option (Grid 12) := box12112_24_gram503_run0Rows.map Grid.ofRows
private theorem box12112_24_gram503_run0_eq : (box12112_24_gram502_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727283)) = box12112_24_gram503_run0 := by decide +kernel

private theorem box12112_24_gram503_run : box12112_24_gram502_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727283) = box12112_24_gram503_run0 :=
  box12112_24_gram503_run0_eq

private def box12112_24_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram503_run0 0 0 2 3 (66456905044743) false).map Grid.toRows)
private def box12112_24_gram503_left : Option (Grid 12) := box12112_24_gram503_leftRows.map Grid.ofRows
private theorem box12112_24_gram503_left_eq : splitChild? row12112Orientation.signs box12112_24_gram503_run0 0 0 2 3 (66456905044743) false = box12112_24_gram503_left := by decide +kernel

private def box12112_24_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram503_run0 0 0 2 3 (66456905044743) true).map Grid.toRows)
private def box12112_24_gram503_right : Option (Grid 12) := box12112_24_gram503_rightRows.map Grid.ofRows
private theorem box12112_24_gram503_right_eq : splitChild? row12112Orientation.signs box12112_24_gram503_run0 0 0 2 3 (66456905044743) true = box12112_24_gram503_right := by decide +kernel

private def box12112_24_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram503_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130))).map Grid.toRows)
private def box12112_24_gram504_run0 : Option (Grid 12) := box12112_24_gram504_run0Rows.map Grid.ofRows
private theorem box12112_24_gram504_run0_eq : (box12112_24_gram503_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130)) = box12112_24_gram504_run0 := by decide +kernel

private theorem box12112_24_gram504_run : box12112_24_gram503_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130) = box12112_24_gram504_run0 :=
  box12112_24_gram504_run0_eq

def box12112_24_gram504 : Tree 12 := .close 17 0x21b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130
private theorem box12112_24_gram504_checked : box12112_24_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram503_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram504_run (by decide +kernel)

private def box12112_24_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram503_right.bind (run row12112Orientation.signs 23 0x217371b272b1b271b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130))).map Grid.toRows)
private def box12112_24_gram505_run0 : Option (Grid 12) := box12112_24_gram505_run0Rows.map Grid.ofRows
private theorem box12112_24_gram505_run0_eq : (box12112_24_gram503_right.bind (run row12112Orientation.signs 23 0x217371b272b1b271b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130)) = box12112_24_gram505_run0 := by decide +kernel

private theorem box12112_24_gram505_run : box12112_24_gram503_right.bind (run row12112Orientation.signs 23 0x217371b272b1b271b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130) = box12112_24_gram505_run0 :=
  box12112_24_gram505_run0_eq

def box12112_24_gram505 : Tree 12 := .close 23 0x217371b272b1b271b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130
private theorem box12112_24_gram505_checked : box12112_24_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram505_run (by decide +kernel)

def box12112_24_gram503 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727283 2 3 (66456905044743) box12112_24_gram504 box12112_24_gram505
private theorem box12112_24_gram503_checked : box12112_24_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram502_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram503_run box12112_24_gram503_left_eq box12112_24_gram503_right_eq box12112_24_gram504_checked box12112_24_gram505_checked

private def box12112_24_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram502_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b37272835382))).map Grid.toRows)
private def box12112_24_gram506_run0 : Option (Grid 12) := box12112_24_gram506_run0Rows.map Grid.ofRows
private theorem box12112_24_gram506_run0_eq : (box12112_24_gram502_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b37272835382)) = box12112_24_gram506_run0 := by decide +kernel

private theorem box12112_24_gram506_run : box12112_24_gram502_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b37272835382) = box12112_24_gram506_run0 :=
  box12112_24_gram506_run0_eq

private def box12112_24_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram506_run0 0 0 2 3 (66456905044743) false).map Grid.toRows)
private def box12112_24_gram506_left : Option (Grid 12) := box12112_24_gram506_leftRows.map Grid.ofRows
private theorem box12112_24_gram506_left_eq : splitChild? row12112Orientation.signs box12112_24_gram506_run0 0 0 2 3 (66456905044743) false = box12112_24_gram506_left := by decide +kernel

private def box12112_24_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram506_run0 0 0 2 3 (66456905044743) true).map Grid.toRows)
private def box12112_24_gram506_right : Option (Grid 12) := box12112_24_gram506_rightRows.map Grid.ofRows
private theorem box12112_24_gram506_right_eq : splitChild? row12112Orientation.signs box12112_24_gram506_run0 0 0 2 3 (66456905044743) true = box12112_24_gram506_right := by decide +kernel

private def box12112_24_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram506_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b26353829182518265328132713251322130))).map Grid.toRows)
private def box12112_24_gram507_run0 : Option (Grid 12) := box12112_24_gram507_run0Rows.map Grid.ofRows
private theorem box12112_24_gram507_run0_eq : (box12112_24_gram506_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b26353829182518265328132713251322130)) = box12112_24_gram507_run0 := by decide +kernel

private theorem box12112_24_gram507_run : box12112_24_gram506_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b26353829182518265328132713251322130) = box12112_24_gram507_run0 :=
  box12112_24_gram507_run0_eq

def box12112_24_gram507 : Tree 12 := .close 13 0x21b7b1a5a194b563b26353829182518265328132713251322130
private theorem box12112_24_gram507_checked : box12112_24_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram506_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram507_run (by decide +kernel)

private def box12112_24_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram506_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563538291825182b3726532813251322130))).map Grid.toRows)
private def box12112_24_gram508_run0 : Option (Grid 12) := box12112_24_gram508_run0Rows.map Grid.ofRows
private theorem box12112_24_gram508_run0_eq : (box12112_24_gram506_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563538291825182b3726532813251322130)) = box12112_24_gram508_run0 := by decide +kernel

private theorem box12112_24_gram508_run : box12112_24_gram506_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563538291825182b3726532813251322130) = box12112_24_gram508_run0 :=
  box12112_24_gram508_run0_eq

def box12112_24_gram508 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563538291825182b3726532813251322130
private theorem box12112_24_gram508_checked : box12112_24_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram508_run (by decide +kernel)

def box12112_24_gram506 : Tree 12 := .split 8 0xb263b372b263b372b263b37272835382 2 3 (66456905044743) box12112_24_gram507 box12112_24_gram508
private theorem box12112_24_gram506_checked : box12112_24_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram502_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram506_run box12112_24_gram506_left_eq box12112_24_gram506_right_eq box12112_24_gram507_checked box12112_24_gram508_checked

def box12112_24_gram502 : Tree 12 := .split 7 0xb276768381638632867376326132 2 8 (-106133392324147) box12112_24_gram503 box12112_24_gram506
private theorem box12112_24_gram502_checked : box12112_24_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram502_run box12112_24_gram502_left_eq box12112_24_gram502_right_eq box12112_24_gram503_checked box12112_24_gram506_checked

def box12112_24_gram494 : Tree 12 := .split 3 0x7283b1622130 3 6 (-16201502563272) box12112_24_gram495 box12112_24_gram502
private theorem box12112_24_gram494_checked : box12112_24_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram494_run box12112_24_gram494_left_eq box12112_24_gram494_right_eq box12112_24_gram495_checked box12112_24_gram502_checked

private def box12112_24_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram493_right.bind (run row12112Orientation.signs 5 0x90219271728381322130))).map Grid.toRows)
private def box12112_24_gram509_run0 : Option (Grid 12) := box12112_24_gram509_run0Rows.map Grid.ofRows
private theorem box12112_24_gram509_run0_eq : (box12112_24_gram493_right.bind (run row12112Orientation.signs 5 0x90219271728381322130)) = box12112_24_gram509_run0 := by decide +kernel

private theorem box12112_24_gram509_run : box12112_24_gram493_right.bind (run row12112Orientation.signs 5 0x90219271728381322130) = box12112_24_gram509_run0 :=
  box12112_24_gram509_run0_eq

private def box12112_24_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram509_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram509_left : Option (Grid 12) := box12112_24_gram509_leftRows.map Grid.ofRows
private theorem box12112_24_gram509_left_eq : splitChild? row12112Orientation.signs box12112_24_gram509_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram509_left := by decide +kernel

private def box12112_24_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram509_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram509_right : Option (Grid 12) := box12112_24_gram509_rightRows.map Grid.ofRows
private theorem box12112_24_gram509_right_eq : splitChild? row12112Orientation.signs box12112_24_gram509_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram509_right := by decide +kernel

private def box12112_24_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram509_left.bind (run row12112Orientation.signs 7 0x9271918386737263936286326132))).map Grid.toRows)
private def box12112_24_gram510_run0 : Option (Grid 12) := box12112_24_gram510_run0Rows.map Grid.ofRows
private theorem box12112_24_gram510_run0_eq : (box12112_24_gram509_left.bind (run row12112Orientation.signs 7 0x9271918386737263936286326132)) = box12112_24_gram510_run0 := by decide +kernel

private theorem box12112_24_gram510_run : box12112_24_gram509_left.bind (run row12112Orientation.signs 7 0x9271918386737263936286326132) = box12112_24_gram510_run0 :=
  box12112_24_gram510_run0_eq

private def box12112_24_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram510_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram510_left : Option (Grid 12) := box12112_24_gram510_leftRows.map Grid.ofRows
private theorem box12112_24_gram510_left_eq : splitChild? row12112Orientation.signs box12112_24_gram510_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram510_left := by decide +kernel

private def box12112_24_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram510_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram510_right : Option (Grid 12) := box12112_24_gram510_rightRows.map Grid.ofRows
private theorem box12112_24_gram510_right_eq : splitChild? row12112Orientation.signs box12112_24_gram510_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram510_right := by decide +kernel

private def box12112_24_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram510_left.bind (run row12112Orientation.signs 14 0x81969183816386929362863281329271829692867283918386328132))).map Grid.toRows)
private def box12112_24_gram511_run0 : Option (Grid 12) := box12112_24_gram511_run0Rows.map Grid.ofRows
private theorem box12112_24_gram511_run0_eq : (box12112_24_gram510_left.bind (run row12112Orientation.signs 14 0x81969183816386929362863281329271829692867283918386328132)) = box12112_24_gram511_run0 := by decide +kernel

private theorem box12112_24_gram511_run : box12112_24_gram510_left.bind (run row12112Orientation.signs 14 0x81969183816386929362863281329271829692867283918386328132) = box12112_24_gram511_run0 :=
  box12112_24_gram511_run0_eq

def box12112_24_gram511 : Tree 12 := .close 14 0x81969183816386929362863281329271829692867283918386328132
private theorem box12112_24_gram511_checked : box12112_24_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram510_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram511_run (by decide +kernel)

private def box12112_24_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram510_right.bind (run row12112Orientation.signs 7 0x9071928686737632713270327283))).map Grid.toRows)
private def box12112_24_gram512_run0 : Option (Grid 12) := box12112_24_gram512_run0Rows.map Grid.ofRows
private theorem box12112_24_gram512_run0_eq : (box12112_24_gram510_right.bind (run row12112Orientation.signs 7 0x9071928686737632713270327283)) = box12112_24_gram512_run0 := by decide +kernel

private theorem box12112_24_gram512_run : box12112_24_gram510_right.bind (run row12112Orientation.signs 7 0x9071928686737632713270327283) = box12112_24_gram512_run0 :=
  box12112_24_gram512_run0_eq

private def box12112_24_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram512_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram512_left : Option (Grid 12) := box12112_24_gram512_leftRows.map Grid.ofRows
private theorem box12112_24_gram512_left_eq : splitChild? row12112Orientation.signs box12112_24_gram512_run0 0 0 2 3 (82404402468857) false = box12112_24_gram512_left := by decide +kernel

private def box12112_24_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram512_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram512_right : Option (Grid 12) := box12112_24_gram512_rightRows.map Grid.ofRows
private theorem box12112_24_gram512_right_eq : splitChild? row12112Orientation.signs box12112_24_gram512_run0 0 0 2 3 (82404402468857) true = box12112_24_gram512_right := by decide +kernel

private def box12112_24_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram512_left.bind (run row12112Orientation.signs 19 0x9184846186906198906591839063958265825082956293628632653281326132803260322130))).map Grid.toRows)
private def box12112_24_gram513_run0 : Option (Grid 12) := box12112_24_gram513_run0Rows.map Grid.ofRows
private theorem box12112_24_gram513_run0_eq : (box12112_24_gram512_left.bind (run row12112Orientation.signs 19 0x9184846186906198906591839063958265825082956293628632653281326132803260322130)) = box12112_24_gram513_run0 := by decide +kernel

private theorem box12112_24_gram513_run : box12112_24_gram512_left.bind (run row12112Orientation.signs 19 0x9184846186906198906591839063958265825082956293628632653281326132803260322130) = box12112_24_gram513_run0 :=
  box12112_24_gram513_run0_eq

def box12112_24_gram513 : Tree 12 := .close 19 0x9184846186906198906591839063958265825082956293628632653281326132803260322130
private theorem box12112_24_gram513_checked : box12112_24_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram512_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram513_run (by decide +kernel)

private def box12112_24_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram512_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_24_gram514_run0 : Option (Grid 12) := box12112_24_gram514_run0Rows.map Grid.ofRows
private theorem box12112_24_gram514_run0_eq : (box12112_24_gram512_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_24_gram514_run0 := by decide +kernel

private theorem box12112_24_gram514_run : box12112_24_gram512_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_24_gram514_run0 :=
  box12112_24_gram514_run0_eq

def box12112_24_gram514 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_24_gram514_checked : box12112_24_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram514_run (by decide +kernel)

def box12112_24_gram512 : Tree 12 := .split 7 0x9071928686737632713270327283 2 3 (82404402468857) box12112_24_gram513 box12112_24_gram514
private theorem box12112_24_gram512_checked : box12112_24_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram512_run box12112_24_gram512_left_eq box12112_24_gram512_right_eq box12112_24_gram513_checked box12112_24_gram514_checked

def box12112_24_gram510 : Tree 12 := .split 7 0x9271918386737263936286326132 2 8 (-106133392324147) box12112_24_gram511 box12112_24_gram512
private theorem box12112_24_gram510_checked : box12112_24_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram510_run box12112_24_gram510_left_eq box12112_24_gram510_right_eq box12112_24_gram511_checked box12112_24_gram512_checked

private def box12112_24_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram509_right.bind (run row12112Orientation.signs 3 0x867372636032))).map Grid.toRows)
private def box12112_24_gram515_run0 : Option (Grid 12) := box12112_24_gram515_run0Rows.map Grid.ofRows
private theorem box12112_24_gram515_run0_eq : (box12112_24_gram509_right.bind (run row12112Orientation.signs 3 0x867372636032)) = box12112_24_gram515_run0 := by decide +kernel

private theorem box12112_24_gram515_run : box12112_24_gram509_right.bind (run row12112Orientation.signs 3 0x867372636032) = box12112_24_gram515_run0 :=
  box12112_24_gram515_run0_eq

private def box12112_24_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram515_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram515_left : Option (Grid 12) := box12112_24_gram515_leftRows.map Grid.ofRows
private theorem box12112_24_gram515_left_eq : splitChild? row12112Orientation.signs box12112_24_gram515_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram515_left := by decide +kernel

private def box12112_24_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram515_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram515_right : Option (Grid 12) := box12112_24_gram515_rightRows.map Grid.ofRows
private theorem box12112_24_gram515_right_eq : splitChild? row12112Orientation.signs box12112_24_gram515_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram515_right := by decide +kernel

private def box12112_24_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram515_left.bind (run row12112Orientation.signs 6 0x907191837063936276838632))).map Grid.toRows)
private def box12112_24_gram516_run0 : Option (Grid 12) := box12112_24_gram516_run0Rows.map Grid.ofRows
private theorem box12112_24_gram516_run0_eq : (box12112_24_gram515_left.bind (run row12112Orientation.signs 6 0x907191837063936276838632)) = box12112_24_gram516_run0 := by decide +kernel

private theorem box12112_24_gram516_run : box12112_24_gram515_left.bind (run row12112Orientation.signs 6 0x907191837063936276838632) = box12112_24_gram516_run0 :=
  box12112_24_gram516_run0_eq

private def box12112_24_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram516_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram516_left : Option (Grid 12) := box12112_24_gram516_leftRows.map Grid.ofRows
private theorem box12112_24_gram516_left_eq : splitChild? row12112Orientation.signs box12112_24_gram516_run0 0 0 2 3 (82404402468857) false = box12112_24_gram516_left := by decide +kernel

private def box12112_24_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram516_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram516_right : Option (Grid 12) := box12112_24_gram516_rightRows.map Grid.ofRows
private theorem box12112_24_gram516_right_eq : splitChild? row12112Orientation.signs box12112_24_gram516_run0 0 0 2 3 (82404402468857) true = box12112_24_gram516_right := by decide +kernel

private def box12112_24_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram516_left.bind (run row12112Orientation.signs 15 0x986286328690829692869271903186907283918393629062813260322130))).map Grid.toRows)
private def box12112_24_gram517_run0 : Option (Grid 12) := box12112_24_gram517_run0Rows.map Grid.ofRows
private theorem box12112_24_gram517_run0_eq : (box12112_24_gram516_left.bind (run row12112Orientation.signs 15 0x986286328690829692869271903186907283918393629062813260322130)) = box12112_24_gram517_run0 := by decide +kernel

private theorem box12112_24_gram517_run : box12112_24_gram516_left.bind (run row12112Orientation.signs 15 0x986286328690829692869271903186907283918393629062813260322130) = box12112_24_gram517_run0 :=
  box12112_24_gram517_run0_eq

def box12112_24_gram517 : Tree 12 := .close 15 0x986286328690829692869271903186907283918393629062813260322130
private theorem box12112_24_gram517_checked : box12112_24_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram516_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram517_run (by decide +kernel)

private def box12112_24_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram516_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_24_gram518_run0 : Option (Grid 12) := box12112_24_gram518_run0Rows.map Grid.ofRows
private theorem box12112_24_gram518_run0_eq : (box12112_24_gram516_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_24_gram518_run0 := by decide +kernel

private theorem box12112_24_gram518_run : box12112_24_gram516_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_24_gram518_run0 :=
  box12112_24_gram518_run0_eq

def box12112_24_gram518 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_24_gram518_checked : box12112_24_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram516_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram518_run (by decide +kernel)

def box12112_24_gram516 : Tree 12 := .split 6 0x907191837063936276838632 2 3 (82404402468857) box12112_24_gram517 box12112_24_gram518
private theorem box12112_24_gram516_checked : box12112_24_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram516_run box12112_24_gram516_left_eq box12112_24_gram516_right_eq box12112_24_gram517_checked box12112_24_gram518_checked

private def box12112_24_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram515_right.bind (run row12112Orientation.signs 7 0x9182813286738173763271327283))).map Grid.toRows)
private def box12112_24_gram519_run0 : Option (Grid 12) := box12112_24_gram519_run0Rows.map Grid.ofRows
private theorem box12112_24_gram519_run0_eq : (box12112_24_gram515_right.bind (run row12112Orientation.signs 7 0x9182813286738173763271327283)) = box12112_24_gram519_run0 := by decide +kernel

private theorem box12112_24_gram519_run : box12112_24_gram515_right.bind (run row12112Orientation.signs 7 0x9182813286738173763271327283) = box12112_24_gram519_run0 :=
  box12112_24_gram519_run0_eq

private def box12112_24_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram519_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram519_left : Option (Grid 12) := box12112_24_gram519_leftRows.map Grid.ofRows
private theorem box12112_24_gram519_left_eq : splitChild? row12112Orientation.signs box12112_24_gram519_run0 0 0 2 3 (82404402468857) false = box12112_24_gram519_left := by decide +kernel

private def box12112_24_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram519_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram519_right : Option (Grid 12) := box12112_24_gram519_rightRows.map Grid.ofRows
private theorem box12112_24_gram519_right_eq : splitChild? row12112Orientation.signs box12112_24_gram519_run0 0 0 2 3 (82404402468857) true = box12112_24_gram519_right := by decide +kernel

private def box12112_24_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram519_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286b276b165a1947683728371835382918251828632813251322130))).map Grid.toRows)
private def box12112_24_gram520_run0 : Option (Grid 12) := box12112_24_gram520_run0Rows.map Grid.ofRows
private theorem box12112_24_gram520_run0_eq : (box12112_24_gram519_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286b276b165a1947683728371835382918251828632813251322130)) = box12112_24_gram520_run0 := by decide +kernel

private theorem box12112_24_gram520_run : box12112_24_gram519_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286b276b165a1947683728371835382918251828632813251322130) = box12112_24_gram520_run0 :=
  box12112_24_gram520_run0_eq

def box12112_24_gram520 : Tree 12 := .close 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286b276b165a1947683728371835382918251828632813251322130
private theorem box12112_24_gram520_checked : box12112_24_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram519_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram520_run (by decide +kernel)

private def box12112_24_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram519_right.bind (run row12112Orientation.signs 20 0x80968032603290713261603163219021619892869183718393829362863281326132703292712130))).map Grid.toRows)
private def box12112_24_gram521_run0 : Option (Grid 12) := box12112_24_gram521_run0Rows.map Grid.ofRows
private theorem box12112_24_gram521_run0_eq : (box12112_24_gram519_right.bind (run row12112Orientation.signs 20 0x80968032603290713261603163219021619892869183718393829362863281326132703292712130)) = box12112_24_gram521_run0 := by decide +kernel

private theorem box12112_24_gram521_run : box12112_24_gram519_right.bind (run row12112Orientation.signs 20 0x80968032603290713261603163219021619892869183718393829362863281326132703292712130) = box12112_24_gram521_run0 :=
  box12112_24_gram521_run0_eq

def box12112_24_gram521 : Tree 12 := .close 20 0x80968032603290713261603163219021619892869183718393829362863281326132703292712130
private theorem box12112_24_gram521_checked : box12112_24_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram519_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram521_run (by decide +kernel)

def box12112_24_gram519 : Tree 12 := .split 7 0x9182813286738173763271327283 2 3 (82404402468857) box12112_24_gram520 box12112_24_gram521
private theorem box12112_24_gram519_checked : box12112_24_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram519_run box12112_24_gram519_left_eq box12112_24_gram519_right_eq box12112_24_gram520_checked box12112_24_gram521_checked

def box12112_24_gram515 : Tree 12 := .split 3 0x867372636032 2 8 (-106133392324147) box12112_24_gram516 box12112_24_gram519
private theorem box12112_24_gram515_checked : box12112_24_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram509_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram515_run box12112_24_gram515_left_eq box12112_24_gram515_right_eq box12112_24_gram516_checked box12112_24_gram519_checked

def box12112_24_gram509 : Tree 12 := .split 5 0x90219271728381322130 3 6 (-16201502563272) box12112_24_gram510 box12112_24_gram515
private theorem box12112_24_gram509_checked : box12112_24_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram493_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram509_run box12112_24_gram509_left_eq box12112_24_gram509_right_eq box12112_24_gram510_checked box12112_24_gram515_checked

def box12112_24_gram493 : Tree 12 := .split 0 0x0 2 3 (74430653756800) box12112_24_gram494 box12112_24_gram509
private theorem box12112_24_gram493_checked : box12112_24_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram492_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram493_run box12112_24_gram493_left_eq box12112_24_gram493_right_eq box12112_24_gram494_checked box12112_24_gram509_checked

private theorem box12112_24_gram522_run : box12112_24_gram492_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram492_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram492_right

private def box12112_24_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram492_right 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram522_left : Option (Grid 12) := box12112_24_gram522_leftRows.map Grid.ofRows
private theorem box12112_24_gram522_left_eq : splitChild? row12112Orientation.signs box12112_24_gram492_right 0 0 2 3 (74430653756800) false = box12112_24_gram522_left := by decide +kernel

private def box12112_24_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram492_right 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram522_right : Option (Grid 12) := box12112_24_gram522_rightRows.map Grid.ofRows
private theorem box12112_24_gram522_right_eq : splitChild? row12112Orientation.signs box12112_24_gram492_right 0 0 2 3 (74430653756800) true = box12112_24_gram522_right := by decide +kernel

private def box12112_24_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram522_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b2767683863272835382b1628652653281322130))).map Grid.toRows)
private def box12112_24_gram523_run0 : Option (Grid 12) := box12112_24_gram523_run0Rows.map Grid.ofRows
private theorem box12112_24_gram523_run0_eq : (box12112_24_gram522_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b2767683863272835382b1628652653281322130)) = box12112_24_gram523_run0 := by decide +kernel

private def box12112_24_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram523_run0.bind (run row12112Orientation.signs 16 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_24_gram523_run32 : Option (Grid 12) := box12112_24_gram523_run32Rows.map Grid.ofRows
private theorem box12112_24_gram523_run32_eq : (box12112_24_gram523_run0.bind (run row12112Orientation.signs 16 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832)) = box12112_24_gram523_run32 := by decide +kernel

private theorem box12112_24_gram523_run : box12112_24_gram522_left.bind (run row12112Orientation.signs 48 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b2767683863272835382b1628652653281322130) = box12112_24_gram523_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b2767683863272835382b1628652653281322130 box12112_24_gram523_run0_eq (box12112_24_gram523_run32_eq)

private def box12112_24_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram523_run32 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram523_left : Option (Grid 12) := box12112_24_gram523_leftRows.map Grid.ofRows
private theorem box12112_24_gram523_left_eq : splitChild? row12112Orientation.signs box12112_24_gram523_run32 0 0 3 6 (-16201502563272) false = box12112_24_gram523_left := by decide +kernel

private def box12112_24_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram523_run32 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram523_right : Option (Grid 12) := box12112_24_gram523_rightRows.map Grid.ofRows
private theorem box12112_24_gram523_right_eq : splitChild? row12112Orientation.signs box12112_24_gram523_run32 0 0 3 6 (-16201502563272) true = box12112_24_gram523_right := by decide +kernel

private def box12112_24_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram523_left.bind (run row12112Orientation.signs 26 0x51bab1a5a194b5639182a1526532b1325132a2b853869286a8b586b3b8738163b5326532b387538686b3b873b263b83265326132))).map Grid.toRows)
private def box12112_24_gram524_run0 : Option (Grid 12) := box12112_24_gram524_run0Rows.map Grid.ofRows
private theorem box12112_24_gram524_run0_eq : (box12112_24_gram523_left.bind (run row12112Orientation.signs 26 0x51bab1a5a194b5639182a1526532b1325132a2b853869286a8b586b3b8738163b5326532b387538686b3b873b263b83265326132)) = box12112_24_gram524_run0 := by decide +kernel

private theorem box12112_24_gram524_run : box12112_24_gram523_left.bind (run row12112Orientation.signs 26 0x51bab1a5a194b5639182a1526532b1325132a2b853869286a8b586b3b8738163b5326532b387538686b3b873b263b83265326132) = box12112_24_gram524_run0 :=
  box12112_24_gram524_run0_eq

def box12112_24_gram524 : Tree 12 := .close 26 0x51bab1a5a194b5639182a1526532b1325132a2b853869286a8b586b3b8738163b5326532b387538686b3b873b263b83265326132
private theorem box12112_24_gram524_checked : box12112_24_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram523_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram524_run (by decide +kernel)

private def box12112_24_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram523_right.bind (run row12112Orientation.signs 8 0x819491828461928686b3b87386326132))).map Grid.toRows)
private def box12112_24_gram525_run0 : Option (Grid 12) := box12112_24_gram525_run0Rows.map Grid.ofRows
private theorem box12112_24_gram525_run0_eq : (box12112_24_gram523_right.bind (run row12112Orientation.signs 8 0x819491828461928686b3b87386326132)) = box12112_24_gram525_run0 := by decide +kernel

private theorem box12112_24_gram525_run : box12112_24_gram523_right.bind (run row12112Orientation.signs 8 0x819491828461928686b3b87386326132) = box12112_24_gram525_run0 :=
  box12112_24_gram525_run0_eq

def box12112_24_gram525 : Tree 12 := .close 8 0x819491828461928686b3b87386326132
private theorem box12112_24_gram525_checked : box12112_24_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram523_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram525_run (by decide +kernel)

def box12112_24_gram523 : Tree 12 := .split 48 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b372b263b372b2767683863272835382b1628652653281322130 3 6 (-16201502563272) box12112_24_gram524 box12112_24_gram525
private theorem box12112_24_gram523_checked : box12112_24_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram522_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram523_run box12112_24_gram523_left_eq box12112_24_gram523_right_eq box12112_24_gram524_checked box12112_24_gram525_checked

private def box12112_24_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram522_right.bind (run row12112Orientation.signs 5 0x42107283b16286522130))).map Grid.toRows)
private def box12112_24_gram526_run0 : Option (Grid 12) := box12112_24_gram526_run0Rows.map Grid.ofRows
private theorem box12112_24_gram526_run0_eq : (box12112_24_gram522_right.bind (run row12112Orientation.signs 5 0x42107283b16286522130)) = box12112_24_gram526_run0 := by decide +kernel

private theorem box12112_24_gram526_run : box12112_24_gram522_right.bind (run row12112Orientation.signs 5 0x42107283b16286522130) = box12112_24_gram526_run0 :=
  box12112_24_gram526_run0_eq

private def box12112_24_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram526_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram526_left : Option (Grid 12) := box12112_24_gram526_leftRows.map Grid.ofRows
private theorem box12112_24_gram526_left_eq : splitChild? row12112Orientation.signs box12112_24_gram526_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram526_left := by decide +kernel

private def box12112_24_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram526_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram526_right : Option (Grid 12) := box12112_24_gram526_rightRows.map Grid.ofRows
private theorem box12112_24_gram526_right_eq : splitChild? row12112Orientation.signs box12112_24_gram526_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram526_right := by decide +kernel

private theorem box12112_24_gram527_run : box12112_24_gram526_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram526_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram526_left

private def box12112_24_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram526_left 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram527_left : Option (Grid 12) := box12112_24_gram527_leftRows.map Grid.ofRows
private theorem box12112_24_gram527_left_eq : splitChild? row12112Orientation.signs box12112_24_gram526_left 0 0 2 8 (-83406183512807) false = box12112_24_gram527_left := by decide +kernel

private def box12112_24_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram526_left 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram527_right : Option (Grid 12) := box12112_24_gram527_rightRows.map Grid.ofRows
private theorem box12112_24_gram527_right_eq : splitChild? row12112Orientation.signs box12112_24_gram526_left 0 0 2 8 (-83406183512807) true = box12112_24_gram527_right := by decide +kernel

private def box12112_24_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram527_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_24_gram528_run0 : Option (Grid 12) := box12112_24_gram528_run0Rows.map Grid.ofRows
private theorem box12112_24_gram528_run0_eq : (box12112_24_gram527_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_24_gram528_run0 := by decide +kernel

private theorem box12112_24_gram528_run : box12112_24_gram527_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_24_gram528_run0 :=
  box12112_24_gram528_run0_eq

private def box12112_24_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram528_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram528_left : Option (Grid 12) := box12112_24_gram528_leftRows.map Grid.ofRows
private theorem box12112_24_gram528_left_eq : splitChild? row12112Orientation.signs box12112_24_gram528_run0 0 0 2 3 (82404402468857) false = box12112_24_gram528_left := by decide +kernel

private def box12112_24_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram528_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram528_right : Option (Grid 12) := box12112_24_gram528_rightRows.map Grid.ofRows
private theorem box12112_24_gram528_right_eq : splitChild? row12112Orientation.signs box12112_24_gram528_run0 0 0 2 3 (82404402468857) true = box12112_24_gram528_right := by decide +kernel

private def box12112_24_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram528_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132))).map Grid.toRows)
private def box12112_24_gram529_run0 : Option (Grid 12) := box12112_24_gram529_run0Rows.map Grid.ofRows
private theorem box12112_24_gram529_run0_eq : (box12112_24_gram528_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132)) = box12112_24_gram529_run0 := by decide +kernel

private theorem box12112_24_gram529_run : box12112_24_gram528_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132) = box12112_24_gram529_run0 :=
  box12112_24_gram529_run0_eq

def box12112_24_gram529 : Tree 12 := .close 7 0x9184918284619286863281326132
private theorem box12112_24_gram529_checked : box12112_24_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram528_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram529_run (by decide +kernel)

private def box12112_24_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram528_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130))).map Grid.toRows)
private def box12112_24_gram530_run0 : Option (Grid 12) := box12112_24_gram530_run0Rows.map Grid.ofRows
private theorem box12112_24_gram530_run0_eq : (box12112_24_gram528_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130)) = box12112_24_gram530_run0 := by decide +kernel

private theorem box12112_24_gram530_run : box12112_24_gram528_right.bind (run row12112Orientation.signs 11 0x81646483849143818461619891828632813261322130) = box12112_24_gram530_run0 :=
  box12112_24_gram530_run0_eq

def box12112_24_gram530 : Tree 12 := .close 11 0x81646483849143818461619891828632813261322130
private theorem box12112_24_gram530_checked : box12112_24_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram530_run (by decide +kernel)

def box12112_24_gram528 : Tree 12 := .split 2 0x92868632 2 3 (82404402468857) box12112_24_gram529 box12112_24_gram530
private theorem box12112_24_gram528_checked : box12112_24_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram527_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram528_run box12112_24_gram528_left_eq box12112_24_gram528_right_eq box12112_24_gram529_checked box12112_24_gram530_checked

private def box12112_24_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram527_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_24_gram531_run0 : Option (Grid 12) := box12112_24_gram531_run0Rows.map Grid.ofRows
private theorem box12112_24_gram531_run0_eq : (box12112_24_gram527_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_24_gram531_run0 := by decide +kernel

private theorem box12112_24_gram531_run : box12112_24_gram527_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_24_gram531_run0 :=
  box12112_24_gram531_run0_eq

def box12112_24_gram531 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_24_gram531_checked : box12112_24_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram531_run (by decide +kernel)

def box12112_24_gram527 : Tree 12 := .split 0 0x0 2 8 (-83406183512807) box12112_24_gram528 box12112_24_gram531
private theorem box12112_24_gram527_checked : box12112_24_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram526_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram527_run box12112_24_gram527_left_eq box12112_24_gram527_right_eq box12112_24_gram528_checked box12112_24_gram531_checked

private def box12112_24_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram526_right.bind (run row12112Orientation.signs 4 0xb276768386737632))).map Grid.toRows)
private def box12112_24_gram532_run0 : Option (Grid 12) := box12112_24_gram532_run0Rows.map Grid.ofRows
private theorem box12112_24_gram532_run0_eq : (box12112_24_gram526_right.bind (run row12112Orientation.signs 4 0xb276768386737632)) = box12112_24_gram532_run0 := by decide +kernel

private theorem box12112_24_gram532_run : box12112_24_gram526_right.bind (run row12112Orientation.signs 4 0xb276768386737632) = box12112_24_gram532_run0 :=
  box12112_24_gram532_run0_eq

private def box12112_24_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram532_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram532_left : Option (Grid 12) := box12112_24_gram532_leftRows.map Grid.ofRows
private theorem box12112_24_gram532_left_eq : splitChild? row12112Orientation.signs box12112_24_gram532_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram532_left := by decide +kernel

private def box12112_24_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram532_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram532_right : Option (Grid 12) := box12112_24_gram532_rightRows.map Grid.ofRows
private theorem box12112_24_gram532_right_eq : splitChild? row12112Orientation.signs box12112_24_gram532_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram532_right := by decide +kernel

private def box12112_24_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram532_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b37292867283b2638632))).map Grid.toRows)
private def box12112_24_gram533_run0 : Option (Grid 12) := box12112_24_gram533_run0Rows.map Grid.ofRows
private theorem box12112_24_gram533_run0_eq : (box12112_24_gram532_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b37292867283b2638632)) = box12112_24_gram533_run0 := by decide +kernel

private theorem box12112_24_gram533_run : box12112_24_gram532_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b37292867283b2638632) = box12112_24_gram533_run0 :=
  box12112_24_gram533_run0_eq

private def box12112_24_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram533_run0 0 0 2 3 (82404402468857) false).map Grid.toRows)
private def box12112_24_gram533_left : Option (Grid 12) := box12112_24_gram533_leftRows.map Grid.ofRows
private theorem box12112_24_gram533_left_eq : splitChild? row12112Orientation.signs box12112_24_gram533_run0 0 0 2 3 (82404402468857) false = box12112_24_gram533_left := by decide +kernel

private def box12112_24_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram533_run0 0 0 2 3 (82404402468857) true).map Grid.toRows)
private def box12112_24_gram533_right : Option (Grid 12) := box12112_24_gram533_rightRows.map Grid.ofRows
private theorem box12112_24_gram533_right_eq : splitChild? row12112Orientation.signs box12112_24_gram533_run0 0 0 2 3 (82404402468857) true = box12112_24_gram533_right := by decide +kernel

private def box12112_24_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram533_left.bind (run row12112Orientation.signs 11 0x91848453918243818461928653828632813261322130))).map Grid.toRows)
private def box12112_24_gram534_run0 : Option (Grid 12) := box12112_24_gram534_run0Rows.map Grid.ofRows
private theorem box12112_24_gram534_run0_eq : (box12112_24_gram533_left.bind (run row12112Orientation.signs 11 0x91848453918243818461928653828632813261322130)) = box12112_24_gram534_run0 := by decide +kernel

private theorem box12112_24_gram534_run : box12112_24_gram533_left.bind (run row12112Orientation.signs 11 0x91848453918243818461928653828632813261322130) = box12112_24_gram534_run0 :=
  box12112_24_gram534_run0_eq

def box12112_24_gram534 : Tree 12 := .close 11 0x91848453918243818461928653828632813261322130
private theorem box12112_24_gram534_checked : box12112_24_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram533_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram534_run (by decide +kernel)

private def box12112_24_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram533_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_24_gram535_run0 : Option (Grid 12) := box12112_24_gram535_run0Rows.map Grid.ofRows
private theorem box12112_24_gram535_run0_eq : (box12112_24_gram533_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_24_gram535_run0 := by decide +kernel

private theorem box12112_24_gram535_run : box12112_24_gram533_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_24_gram535_run0 :=
  box12112_24_gram535_run0_eq

def box12112_24_gram535 : Tree 12 := .close 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_24_gram535_checked : box12112_24_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram533_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram535_run (by decide +kernel)

def box12112_24_gram533 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b37292867283b2638632 2 3 (82404402468857) box12112_24_gram534 box12112_24_gram535
private theorem box12112_24_gram533_checked : box12112_24_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram532_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram533_run box12112_24_gram533_left_eq box12112_24_gram533_right_eq box12112_24_gram534_checked box12112_24_gram535_checked

private def box12112_24_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram532_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_24_gram536_run0 : Option (Grid 12) := box12112_24_gram536_run0Rows.map Grid.ofRows
private theorem box12112_24_gram536_run0_eq : (box12112_24_gram532_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_24_gram536_run0 := by decide +kernel

private theorem box12112_24_gram536_run : box12112_24_gram532_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_24_gram536_run0 :=
  box12112_24_gram536_run0_eq

def box12112_24_gram536 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_24_gram536_checked : box12112_24_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram532_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram536_run (by decide +kernel)

def box12112_24_gram532 : Tree 12 := .split 4 0xb276768386737632 2 8 (-83406183512807) box12112_24_gram533 box12112_24_gram536
private theorem box12112_24_gram532_checked : box12112_24_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram526_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram532_run box12112_24_gram532_left_eq box12112_24_gram532_right_eq box12112_24_gram533_checked box12112_24_gram536_checked

def box12112_24_gram526 : Tree 12 := .split 5 0x42107283b16286522130 3 6 (-16201502563272) box12112_24_gram527 box12112_24_gram532
private theorem box12112_24_gram526_checked : box12112_24_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram522_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram526_run box12112_24_gram526_left_eq box12112_24_gram526_right_eq box12112_24_gram527_checked box12112_24_gram532_checked

def box12112_24_gram522 : Tree 12 := .split 0 0x0 2 3 (74430653756800) box12112_24_gram523 box12112_24_gram526
private theorem box12112_24_gram522_checked : box12112_24_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram492_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram522_run box12112_24_gram522_left_eq box12112_24_gram522_right_eq box12112_24_gram523_checked box12112_24_gram526_checked

def box12112_24_gram492 : Tree 12 := .split 3 0x512072635063 2 8 (-94769787918477) box12112_24_gram493 box12112_24_gram522
theorem box12112_24_gram492_checked : box12112_24_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram491_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram492_run box12112_24_gram492_left_eq box12112_24_gram492_right_eq box12112_24_gram493_checked box12112_24_gram522_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

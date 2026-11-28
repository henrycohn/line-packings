module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

/-! # Gram checks for row 27136 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram2_left.bind (run row27136Orientation.signs 5 0x73a575b375bab7a3b783))).map Grid.toRows)
private def box27136_6_gram3_run0 : Option (Grid 12) := box27136_6_gram3_run0Rows.map Grid.ofRows
private theorem box27136_6_gram3_run0_eq : (box27136_6_gram2_left.bind (run row27136Orientation.signs 5 0x73a575b375bab7a3b783)) = box27136_6_gram3_run0 := by decide +kernel

private theorem box27136_6_gram3_run : box27136_6_gram2_left.bind (run row27136Orientation.signs 5 0x73a575b375bab7a3b783) = box27136_6_gram3_run0 :=
  box27136_6_gram3_run0_eq

private def box27136_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram3_run0 0 0 4 7 (-66123293454217) false).map Grid.toRows)
private def box27136_6_gram3_left : Option (Grid 12) := box27136_6_gram3_leftRows.map Grid.ofRows
private theorem box27136_6_gram3_left_eq : splitChild? row27136Orientation.signs box27136_6_gram3_run0 0 0 4 7 (-66123293454217) false = box27136_6_gram3_left := by decide +kernel

private def box27136_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram3_run0 0 0 4 7 (-66123293454217) true).map Grid.toRows)
private def box27136_6_gram3_right : Option (Grid 12) := box27136_6_gram3_rightRows.map Grid.ofRows
private theorem box27136_6_gram3_right_eq : splitChild? row27136Orientation.signs box27136_6_gram3_run0 0 0 4 7 (-66123293454217) true = box27136_6_gram3_right := by decide +kernel

private def box27136_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram3_left.bind (run row27136Orientation.signs 6 0xb9a393ba71a4a1947194a974))).map Grid.toRows)
private def box27136_6_gram4_run0 : Option (Grid 12) := box27136_6_gram4_run0Rows.map Grid.ofRows
private theorem box27136_6_gram4_run0_eq : (box27136_6_gram3_left.bind (run row27136Orientation.signs 6 0xb9a393ba71a4a1947194a974)) = box27136_6_gram4_run0 := by decide +kernel

private theorem box27136_6_gram4_run : box27136_6_gram3_left.bind (run row27136Orientation.signs 6 0xb9a393ba71a4a1947194a974) = box27136_6_gram4_run0 :=
  box27136_6_gram4_run0_eq

private def box27136_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram4_run0 0 0 3 7 (86064098404624) false).map Grid.toRows)
private def box27136_6_gram4_left : Option (Grid 12) := box27136_6_gram4_leftRows.map Grid.ofRows
private theorem box27136_6_gram4_left_eq : splitChild? row27136Orientation.signs box27136_6_gram4_run0 0 0 3 7 (86064098404624) false = box27136_6_gram4_left := by decide +kernel

private def box27136_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram4_run0 0 0 3 7 (86064098404624) true).map Grid.toRows)
private def box27136_6_gram4_right : Option (Grid 12) := box27136_6_gram4_rightRows.map Grid.ofRows
private theorem box27136_6_gram4_right_eq : splitChild? row27136Orientation.signs box27136_6_gram4_run0 0 0 3 7 (86064098404624) true = box27136_6_gram4_right := by decide +kernel

private def box27136_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram4_left.bind (run row27136Orientation.signs 2 0x97a4a973))).map Grid.toRows)
private def box27136_6_gram5_run0 : Option (Grid 12) := box27136_6_gram5_run0Rows.map Grid.ofRows
private theorem box27136_6_gram5_run0_eq : (box27136_6_gram4_left.bind (run row27136Orientation.signs 2 0x97a4a973)) = box27136_6_gram5_run0 := by decide +kernel

private theorem box27136_6_gram5_run : box27136_6_gram4_left.bind (run row27136Orientation.signs 2 0x97a4a973) = box27136_6_gram5_run0 :=
  box27136_6_gram5_run0_eq

def box27136_6_gram5 : Tree 12 := .close 2 0x97a4a973
private theorem box27136_6_gram5_checked : box27136_6_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram5_run (by decide +kernel)

private def box27136_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3))).map Grid.toRows)
private def box27136_6_gram6_run0 : Option (Grid 12) := box27136_6_gram6_run0Rows.map Grid.ofRows
private theorem box27136_6_gram6_run0_eq : (box27136_6_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3)) = box27136_6_gram6_run0 := by decide +kernel

private theorem box27136_6_gram6_run : box27136_6_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3) = box27136_6_gram6_run0 :=
  box27136_6_gram6_run0_eq

private def box27136_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram6_run0 0 0 4 7 (-89152886138337) false).map Grid.toRows)
private def box27136_6_gram6_left : Option (Grid 12) := box27136_6_gram6_leftRows.map Grid.ofRows
private theorem box27136_6_gram6_left_eq : splitChild? row27136Orientation.signs box27136_6_gram6_run0 0 0 4 7 (-89152886138337) false = box27136_6_gram6_left := by decide +kernel

private def box27136_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram6_run0 0 0 4 7 (-89152886138337) true).map Grid.toRows)
private def box27136_6_gram6_right : Option (Grid 12) := box27136_6_gram6_rightRows.map Grid.ofRows
private theorem box27136_6_gram6_right_eq : splitChild? row27136Orientation.signs box27136_6_gram6_run0 0 0 4 7 (-89152886138337) true = box27136_6_gram6_right := by decide +kernel

private def box27136_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram6_left.bind (run row27136Orientation.signs 26 0x71b5b7a5b1a5b7a475a4a17475b354b3ba53b453b47154715341b7a9b198b4a754a7b7a5b1a597a475a471a4a1947194a9749174))).map Grid.toRows)
private def box27136_6_gram7_run0 : Option (Grid 12) := box27136_6_gram7_run0Rows.map Grid.ofRows
private theorem box27136_6_gram7_run0_eq : (box27136_6_gram6_left.bind (run row27136Orientation.signs 26 0x71b5b7a5b1a5b7a475a4a17475b354b3ba53b453b47154715341b7a9b198b4a754a7b7a5b1a597a475a471a4a1947194a9749174)) = box27136_6_gram7_run0 := by decide +kernel

private theorem box27136_6_gram7_run : box27136_6_gram6_left.bind (run row27136Orientation.signs 26 0x71b5b7a5b1a5b7a475a4a17475b354b3ba53b453b47154715341b7a9b198b4a754a7b7a5b1a597a475a471a4a1947194a9749174) = box27136_6_gram7_run0 :=
  box27136_6_gram7_run0_eq

def box27136_6_gram7 : Tree 12 := .close 26 0x71b5b7a5b1a5b7a475a4a17475b354b3ba53b453b47154715341b7a9b198b4a754a7b7a5b1a597a475a471a4a1947194a9749174
private theorem box27136_6_gram7_checked : box27136_6_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram7_run (by decide +kernel)

private def box27136_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram6_right.bind (run row27136Orientation.signs 15 0x54a775a475b39043b051a041b7a9b19854a7b9a3704193ba71a4a094a974))).map Grid.toRows)
private def box27136_6_gram8_run0 : Option (Grid 12) := box27136_6_gram8_run0Rows.map Grid.ofRows
private theorem box27136_6_gram8_run0_eq : (box27136_6_gram6_right.bind (run row27136Orientation.signs 15 0x54a775a475b39043b051a041b7a9b19854a7b9a3704193ba71a4a094a974)) = box27136_6_gram8_run0 := by decide +kernel

private theorem box27136_6_gram8_run : box27136_6_gram6_right.bind (run row27136Orientation.signs 15 0x54a775a475b39043b051a041b7a9b19854a7b9a3704193ba71a4a094a974) = box27136_6_gram8_run0 :=
  box27136_6_gram8_run0_eq

private def box27136_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram8_run0 0 0 3 7 (100755739644791) false).map Grid.toRows)
private def box27136_6_gram8_left : Option (Grid 12) := box27136_6_gram8_leftRows.map Grid.ofRows
private theorem box27136_6_gram8_left_eq : splitChild? row27136Orientation.signs box27136_6_gram8_run0 0 0 3 7 (100755739644791) false = box27136_6_gram8_left := by decide +kernel

private def box27136_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram8_run0 0 0 3 7 (100755739644791) true).map Grid.toRows)
private def box27136_6_gram8_right : Option (Grid 12) := box27136_6_gram8_rightRows.map Grid.ofRows
private theorem box27136_6_gram8_right_eq : splitChild? row27136Orientation.signs box27136_6_gram8_run0 0 0 3 7 (100755739644791) true = box27136_6_gram8_right := by decide +kernel

private def box27136_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram8_left.bind (run row27136Orientation.signs 1 0x7143))).map Grid.toRows)
private def box27136_6_gram9_run0 : Option (Grid 12) := box27136_6_gram9_run0Rows.map Grid.ofRows
private theorem box27136_6_gram9_run0_eq : (box27136_6_gram8_left.bind (run row27136Orientation.signs 1 0x7143)) = box27136_6_gram9_run0 := by decide +kernel

private theorem box27136_6_gram9_run : box27136_6_gram8_left.bind (run row27136Orientation.signs 1 0x7143) = box27136_6_gram9_run0 :=
  box27136_6_gram9_run0_eq

def box27136_6_gram9 : Tree 12 := .close 1 0x7143
private theorem box27136_6_gram9_checked : box27136_6_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram9_run (by decide +kernel)

private theorem box27136_6_gram10_run : box27136_6_gram8_right.bind (run row27136Orientation.signs 0 0x0) = box27136_6_gram8_right :=
  run_from_zero row27136Orientation.signs 0 box27136_6_gram8_right

private def box27136_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram8_right 0 0 4 7 (-77638089796277) false).map Grid.toRows)
private def box27136_6_gram10_left : Option (Grid 12) := box27136_6_gram10_leftRows.map Grid.ofRows
private theorem box27136_6_gram10_left_eq : splitChild? row27136Orientation.signs box27136_6_gram8_right 0 0 4 7 (-77638089796277) false = box27136_6_gram10_left := by decide +kernel

private def box27136_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram8_right 0 0 4 7 (-77638089796277) true).map Grid.toRows)
private def box27136_6_gram10_right : Option (Grid 12) := box27136_6_gram10_rightRows.map Grid.ofRows
private theorem box27136_6_gram10_right_eq : splitChild? row27136Orientation.signs box27136_6_gram8_right 0 0 4 7 (-77638089796277) true = box27136_6_gram10_right := by decide +kernel

private def box27136_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram10_left.bind (run row27136Orientation.signs 30 0xb1a5ba75b7a475a4a17475b354b3ba53b453b4715341b740b7a9b0a997b8b198b4a754a7b7a5b1a575a471a470a47194a094a974a174917490747041))).map Grid.toRows)
private def box27136_6_gram11_run0 : Option (Grid 12) := box27136_6_gram11_run0Rows.map Grid.ofRows
private theorem box27136_6_gram11_run0_eq : (box27136_6_gram10_left.bind (run row27136Orientation.signs 30 0xb1a5ba75b7a475a4a17475b354b3ba53b453b4715341b740b7a9b0a997b8b198b4a754a7b7a5b1a575a471a470a47194a094a974a174917490747041)) = box27136_6_gram11_run0 := by decide +kernel

private theorem box27136_6_gram11_run : box27136_6_gram10_left.bind (run row27136Orientation.signs 30 0xb1a5ba75b7a475a4a17475b354b3ba53b453b4715341b740b7a9b0a997b8b198b4a754a7b7a5b1a575a471a470a47194a094a974a174917490747041) = box27136_6_gram11_run0 :=
  box27136_6_gram11_run0_eq

def box27136_6_gram11 : Tree 12 := .close 30 0xb1a5ba75b7a475a4a17475b354b3ba53b453b4715341b740b7a9b0a997b8b198b4a754a7b7a5b1a575a471a470a47194a094a974a174917490747041
private theorem box27136_6_gram11_checked : box27136_6_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram11_run (by decide +kernel)

private def box27136_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram10_right.bind (run row27136Orientation.signs 4 0x30a4a374a0747043))).map Grid.toRows)
private def box27136_6_gram12_run0 : Option (Grid 12) := box27136_6_gram12_run0Rows.map Grid.ofRows
private theorem box27136_6_gram12_run0_eq : (box27136_6_gram10_right.bind (run row27136Orientation.signs 4 0x30a4a374a0747043)) = box27136_6_gram12_run0 := by decide +kernel

private theorem box27136_6_gram12_run : box27136_6_gram10_right.bind (run row27136Orientation.signs 4 0x30a4a374a0747043) = box27136_6_gram12_run0 :=
  box27136_6_gram12_run0_eq

def box27136_6_gram12 : Tree 12 := .close 4 0x30a4a374a0747043
private theorem box27136_6_gram12_checked : box27136_6_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram12_run (by decide +kernel)

def box27136_6_gram10 : Tree 12 := .split 0 0x0 4 7 (-77638089796277) box27136_6_gram11 box27136_6_gram12
private theorem box27136_6_gram10_checked : box27136_6_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram10_run box27136_6_gram10_left_eq box27136_6_gram10_right_eq box27136_6_gram11_checked box27136_6_gram12_checked

def box27136_6_gram8 : Tree 12 := .split 15 0x54a775a475b39043b051a041b7a9b19854a7b9a3704193ba71a4a094a974 3 7 (100755739644791) box27136_6_gram9 box27136_6_gram10
private theorem box27136_6_gram8_checked : box27136_6_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram8_run box27136_6_gram8_left_eq box27136_6_gram8_right_eq box27136_6_gram9_checked box27136_6_gram10_checked

def box27136_6_gram6 : Tree 12 := .split 3 0x54a775b3b7a3 4 7 (-89152886138337) box27136_6_gram7 box27136_6_gram8
private theorem box27136_6_gram6_checked : box27136_6_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram6_run box27136_6_gram6_left_eq box27136_6_gram6_right_eq box27136_6_gram7_checked box27136_6_gram8_checked

def box27136_6_gram4 : Tree 12 := .split 6 0xb9a393ba71a4a1947194a974 3 7 (86064098404624) box27136_6_gram5 box27136_6_gram6
private theorem box27136_6_gram4_checked : box27136_6_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram4_run box27136_6_gram4_left_eq box27136_6_gram4_right_eq box27136_6_gram5_checked box27136_6_gram6_checked

private def box27136_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram3_right.bind (run row27136Orientation.signs 2 0xa194a974))).map Grid.toRows)
private def box27136_6_gram13_run0 : Option (Grid 12) := box27136_6_gram13_run0Rows.map Grid.ofRows
private theorem box27136_6_gram13_run0_eq : (box27136_6_gram3_right.bind (run row27136Orientation.signs 2 0xa194a974)) = box27136_6_gram13_run0 := by decide +kernel

private theorem box27136_6_gram13_run : box27136_6_gram3_right.bind (run row27136Orientation.signs 2 0xa194a974) = box27136_6_gram13_run0 :=
  box27136_6_gram13_run0_eq

private def box27136_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram13_run0 0 0 3 7 (86064098404624) false).map Grid.toRows)
private def box27136_6_gram13_left : Option (Grid 12) := box27136_6_gram13_leftRows.map Grid.ofRows
private theorem box27136_6_gram13_left_eq : splitChild? row27136Orientation.signs box27136_6_gram13_run0 0 0 3 7 (86064098404624) false = box27136_6_gram13_left := by decide +kernel

private def box27136_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram13_run0 0 0 3 7 (86064098404624) true).map Grid.toRows)
private def box27136_6_gram13_right : Option (Grid 12) := box27136_6_gram13_rightRows.map Grid.ofRows
private theorem box27136_6_gram13_right_eq : splitChild? row27136Orientation.signs box27136_6_gram13_run0 0 0 3 7 (86064098404624) true = box27136_6_gram13_right := by decide +kernel

private def box27136_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram13_left.bind (run row27136Orientation.signs 5 0xa175a17475a371437130))).map Grid.toRows)
private def box27136_6_gram14_run0 : Option (Grid 12) := box27136_6_gram14_run0Rows.map Grid.ofRows
private theorem box27136_6_gram14_run0_eq : (box27136_6_gram13_left.bind (run row27136Orientation.signs 5 0xa175a17475a371437130)) = box27136_6_gram14_run0 := by decide +kernel

private theorem box27136_6_gram14_run : box27136_6_gram13_left.bind (run row27136Orientation.signs 5 0xa175a17475a371437130) = box27136_6_gram14_run0 :=
  box27136_6_gram14_run0_eq

def box27136_6_gram14 : Tree 12 := .close 5 0xa175a17475a371437130
private theorem box27136_6_gram14_checked : box27136_6_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram14_run (by decide +kernel)

private def box27136_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram13_right.bind (run row27136Orientation.signs 11 0x8073704370417143b9a3719371a5937475b3b7a37130))).map Grid.toRows)
private def box27136_6_gram15_run0 : Option (Grid 12) := box27136_6_gram15_run0Rows.map Grid.ofRows
private theorem box27136_6_gram15_run0_eq : (box27136_6_gram13_right.bind (run row27136Orientation.signs 11 0x8073704370417143b9a3719371a5937475b3b7a37130)) = box27136_6_gram15_run0 := by decide +kernel

private theorem box27136_6_gram15_run : box27136_6_gram13_right.bind (run row27136Orientation.signs 11 0x8073704370417143b9a3719371a5937475b3b7a37130) = box27136_6_gram15_run0 :=
  box27136_6_gram15_run0_eq

private def box27136_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram15_run0 0 0 4 7 (-43093700770098) false).map Grid.toRows)
private def box27136_6_gram15_left : Option (Grid 12) := box27136_6_gram15_leftRows.map Grid.ofRows
private theorem box27136_6_gram15_left_eq : splitChild? row27136Orientation.signs box27136_6_gram15_run0 0 0 4 7 (-43093700770098) false = box27136_6_gram15_left := by decide +kernel

private def box27136_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram15_run0 0 0 4 7 (-43093700770098) true).map Grid.toRows)
private def box27136_6_gram15_right : Option (Grid 12) := box27136_6_gram15_rightRows.map Grid.ofRows
private theorem box27136_6_gram15_right_eq : splitChild? row27136Orientation.signs box27136_6_gram15_run0 0 0 4 7 (-43093700770098) true = box27136_6_gram15_right := by decide +kernel

private def box27136_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram15_left.bind (run row27136Orientation.signs 4 0x417371a4a194a974))).map Grid.toRows)
private def box27136_6_gram16_run0 : Option (Grid 12) := box27136_6_gram16_run0Rows.map Grid.ofRows
private theorem box27136_6_gram16_run0_eq : (box27136_6_gram15_left.bind (run row27136Orientation.signs 4 0x417371a4a194a974)) = box27136_6_gram16_run0 := by decide +kernel

private theorem box27136_6_gram16_run : box27136_6_gram15_left.bind (run row27136Orientation.signs 4 0x417371a4a194a974) = box27136_6_gram16_run0 :=
  box27136_6_gram16_run0_eq

def box27136_6_gram16 : Tree 12 := .close 4 0x417371a4a194a974
private theorem box27136_6_gram16_checked : box27136_6_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram16_run (by decide +kernel)

private def box27136_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram15_right.bind (run row27136Orientation.signs 20 0x417371b5b1a5a17575a3b7937541b7a8b19871a593a4a394a974a8749374a1749174847371438470))).map Grid.toRows)
private def box27136_6_gram17_run0 : Option (Grid 12) := box27136_6_gram17_run0Rows.map Grid.ofRows
private theorem box27136_6_gram17_run0_eq : (box27136_6_gram15_right.bind (run row27136Orientation.signs 20 0x417371b5b1a5a17575a3b7937541b7a8b19871a593a4a394a974a8749374a1749174847371438470)) = box27136_6_gram17_run0 := by decide +kernel

private theorem box27136_6_gram17_run : box27136_6_gram15_right.bind (run row27136Orientation.signs 20 0x417371b5b1a5a17575a3b7937541b7a8b19871a593a4a394a974a8749374a1749174847371438470) = box27136_6_gram17_run0 :=
  box27136_6_gram17_run0_eq

def box27136_6_gram17 : Tree 12 := .close 20 0x417371b5b1a5a17575a3b7937541b7a8b19871a593a4a394a974a8749374a1749174847371438470
private theorem box27136_6_gram17_checked : box27136_6_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram17_run (by decide +kernel)

def box27136_6_gram15 : Tree 12 := .split 11 0x8073704370417143b9a3719371a5937475b3b7a37130 4 7 (-43093700770098) box27136_6_gram16 box27136_6_gram17
private theorem box27136_6_gram15_checked : box27136_6_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram15_run box27136_6_gram15_left_eq box27136_6_gram15_right_eq box27136_6_gram16_checked box27136_6_gram17_checked

def box27136_6_gram13 : Tree 12 := .split 2 0xa194a974 3 7 (86064098404624) box27136_6_gram14 box27136_6_gram15
private theorem box27136_6_gram13_checked : box27136_6_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram13_run box27136_6_gram13_left_eq box27136_6_gram13_right_eq box27136_6_gram14_checked box27136_6_gram15_checked

def box27136_6_gram3 : Tree 12 := .split 5 0x73a575b375bab7a3b783 4 7 (-66123293454217) box27136_6_gram4 box27136_6_gram13
theorem box27136_6_gram3_checked : box27136_6_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram3_run box27136_6_gram3_left_eq box27136_6_gram3_right_eq box27136_6_gram4_checked box27136_6_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

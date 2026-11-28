module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box07.Bounds

/-! # Gram checks for row 27136 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram2_left.bind (run row27136Orientation.signs 4 0x75bab7a3b7837183))).map Grid.toRows)
private def box27136_7_gram3_run0 : Option (Grid 12) := box27136_7_gram3_run0Rows.map Grid.ofRows
private theorem box27136_7_gram3_run0_eq : (box27136_7_gram2_left.bind (run row27136Orientation.signs 4 0x75bab7a3b7837183)) = box27136_7_gram3_run0 := by decide +kernel

private theorem box27136_7_gram3_run : box27136_7_gram2_left.bind (run row27136Orientation.signs 4 0x75bab7a3b7837183) = box27136_7_gram3_run0 :=
  box27136_7_gram3_run0_eq

private def box27136_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram3_run0 0 0 4 7 (-66845539726901) false).map Grid.toRows)
private def box27136_7_gram3_left : Option (Grid 12) := box27136_7_gram3_leftRows.map Grid.ofRows
private theorem box27136_7_gram3_left_eq : splitChild? row27136Orientation.signs box27136_7_gram3_run0 0 0 4 7 (-66845539726901) false = box27136_7_gram3_left := by decide +kernel

private def box27136_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram3_run0 0 0 4 7 (-66845539726901) true).map Grid.toRows)
private def box27136_7_gram3_right : Option (Grid 12) := box27136_7_gram3_rightRows.map Grid.ofRows
private theorem box27136_7_gram3_right_eq : splitChild? row27136Orientation.signs box27136_7_gram3_run0 0 0 4 7 (-66845539726901) true = box27136_7_gram3_right := by decide +kernel

private def box27136_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram3_left.bind (run row27136Orientation.signs 5 0xb9a371a4a1947194a974))).map Grid.toRows)
private def box27136_7_gram4_run0 : Option (Grid 12) := box27136_7_gram4_run0Rows.map Grid.ofRows
private theorem box27136_7_gram4_run0_eq : (box27136_7_gram3_left.bind (run row27136Orientation.signs 5 0xb9a371a4a1947194a974)) = box27136_7_gram4_run0 := by decide +kernel

private theorem box27136_7_gram4_run : box27136_7_gram3_left.bind (run row27136Orientation.signs 5 0xb9a371a4a1947194a974) = box27136_7_gram4_run0 :=
  box27136_7_gram4_run0_eq

private def box27136_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram4_run0 0 0 3 7 (80124368103722) false).map Grid.toRows)
private def box27136_7_gram4_left : Option (Grid 12) := box27136_7_gram4_leftRows.map Grid.ofRows
private theorem box27136_7_gram4_left_eq : splitChild? row27136Orientation.signs box27136_7_gram4_run0 0 0 3 7 (80124368103722) false = box27136_7_gram4_left := by decide +kernel

private def box27136_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram4_run0 0 0 3 7 (80124368103722) true).map Grid.toRows)
private def box27136_7_gram4_right : Option (Grid 12) := box27136_7_gram4_rightRows.map Grid.ofRows
private theorem box27136_7_gram4_right_eq : splitChild? row27136Orientation.signs box27136_7_gram4_run0 0 0 3 7 (80124368103722) true = box27136_7_gram4_right := by decide +kernel

private def box27136_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram4_left.bind (run row27136Orientation.signs 4 0x97a497a3a9739371))).map Grid.toRows)
private def box27136_7_gram5_run0 : Option (Grid 12) := box27136_7_gram5_run0Rows.map Grid.ofRows
private theorem box27136_7_gram5_run0_eq : (box27136_7_gram4_left.bind (run row27136Orientation.signs 4 0x97a497a3a9739371)) = box27136_7_gram5_run0 := by decide +kernel

private theorem box27136_7_gram5_run : box27136_7_gram4_left.bind (run row27136Orientation.signs 4 0x97a497a3a9739371) = box27136_7_gram5_run0 :=
  box27136_7_gram5_run0_eq

def box27136_7_gram5 : Tree 12 := .close 4 0x97a497a3a9739371
private theorem box27136_7_gram5_checked : box27136_7_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram5_run (by decide +kernel)

private def box27136_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3))).map Grid.toRows)
private def box27136_7_gram6_run0 : Option (Grid 12) := box27136_7_gram6_run0Rows.map Grid.ofRows
private theorem box27136_7_gram6_run0_eq : (box27136_7_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3)) = box27136_7_gram6_run0 := by decide +kernel

private theorem box27136_7_gram6_run : box27136_7_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3) = box27136_7_gram6_run0 :=
  box27136_7_gram6_run0_eq

private def box27136_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram6_run0 0 0 4 7 (-89695008853962) false).map Grid.toRows)
private def box27136_7_gram6_left : Option (Grid 12) := box27136_7_gram6_leftRows.map Grid.ofRows
private theorem box27136_7_gram6_left_eq : splitChild? row27136Orientation.signs box27136_7_gram6_run0 0 0 4 7 (-89695008853962) false = box27136_7_gram6_left := by decide +kernel

private def box27136_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram6_run0 0 0 4 7 (-89695008853962) true).map Grid.toRows)
private def box27136_7_gram6_right : Option (Grid 12) := box27136_7_gram6_rightRows.map Grid.ofRows
private theorem box27136_7_gram6_right_eq : splitChild? row27136Orientation.signs box27136_7_gram6_run0 0 0 4 7 (-89695008853962) true = box27136_7_gram6_right := by decide +kernel

private def box27136_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram6_left.bind (run row27136Orientation.signs 32 0xb751b740b7a9b0a9b198b4a771b5b7a5b1a575a470a4a974a1749174a0749074b9a35471b051a041b7a9b19854a7a19797a475a471a470a47194a0947094a97493749174))).map Grid.toRows)
private def box27136_7_gram7_run0 : Option (Grid 12) := box27136_7_gram7_run0Rows.map Grid.ofRows
private theorem box27136_7_gram7_run0_eq : (box27136_7_gram6_left.bind (run row27136Orientation.signs 32 0xb751b740b7a9b0a9b198b4a771b5b7a5b1a575a470a4a974a1749174a0749074b9a35471b051a041b7a9b19854a7a19797a475a471a470a47194a0947094a97493749174)) = box27136_7_gram7_run0 := by decide +kernel

private def box27136_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram7_run0.bind (run row27136Orientation.signs 2 0xb751b740))).map Grid.toRows)
private def box27136_7_gram7_run32 : Option (Grid 12) := box27136_7_gram7_run32Rows.map Grid.ofRows
private theorem box27136_7_gram7_run32_eq : (box27136_7_gram7_run0.bind (run row27136Orientation.signs 2 0xb751b740)) = box27136_7_gram7_run32 := by decide +kernel

private theorem box27136_7_gram7_run : box27136_7_gram6_left.bind (run row27136Orientation.signs 34 0xb751b740b7a9b0a9b198b4a771b5b7a5b1a575a470a4a974a1749174a0749074b9a35471b051a041b7a9b19854a7a19797a475a471a470a47194a0947094a97493749174) = box27136_7_gram7_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0xb751b740b7a9b0a9b198b4a771b5b7a5b1a575a470a4a974a1749174a0749074b9a35471b051a041b7a9b19854a7a19797a475a471a470a47194a0947094a97493749174 box27136_7_gram7_run0_eq (box27136_7_gram7_run32_eq)

def box27136_7_gram7 : Tree 12 := .close 34 0xb751b740b7a9b0a9b198b4a771b5b7a5b1a575a470a4a974a1749174a0749074b9a35471b051a041b7a9b19854a7a19797a475a471a470a47194a0947094a97493749174
private theorem box27136_7_gram7_checked : box27136_7_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram7_run (by decide +kernel)

private def box27136_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram6_right.bind (run row27136Orientation.signs 4 0xb9a393ba71a4a974))).map Grid.toRows)
private def box27136_7_gram8_run0 : Option (Grid 12) := box27136_7_gram8_run0Rows.map Grid.ofRows
private theorem box27136_7_gram8_run0_eq : (box27136_7_gram6_right.bind (run row27136Orientation.signs 4 0xb9a393ba71a4a974)) = box27136_7_gram8_run0 := by decide +kernel

private theorem box27136_7_gram8_run : box27136_7_gram6_right.bind (run row27136Orientation.signs 4 0xb9a393ba71a4a974) = box27136_7_gram8_run0 :=
  box27136_7_gram8_run0_eq

private def box27136_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram8_run0 0 0 3 7 (98132080491358) false).map Grid.toRows)
private def box27136_7_gram8_left : Option (Grid 12) := box27136_7_gram8_leftRows.map Grid.ofRows
private theorem box27136_7_gram8_left_eq : splitChild? row27136Orientation.signs box27136_7_gram8_run0 0 0 3 7 (98132080491358) false = box27136_7_gram8_left := by decide +kernel

private def box27136_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram8_run0 0 0 3 7 (98132080491358) true).map Grid.toRows)
private def box27136_7_gram8_right : Option (Grid 12) := box27136_7_gram8_rightRows.map Grid.ofRows
private theorem box27136_7_gram8_right_eq : splitChild? row27136Orientation.signs box27136_7_gram8_run0 0 0 3 7 (98132080491358) true = box27136_7_gram8_right := by decide +kernel

private def box27136_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram8_left.bind (run row27136Orientation.signs 1 0x7143))).map Grid.toRows)
private def box27136_7_gram9_run0 : Option (Grid 12) := box27136_7_gram9_run0Rows.map Grid.ofRows
private theorem box27136_7_gram9_run0_eq : (box27136_7_gram8_left.bind (run row27136Orientation.signs 1 0x7143)) = box27136_7_gram9_run0 := by decide +kernel

private theorem box27136_7_gram9_run : box27136_7_gram8_left.bind (run row27136Orientation.signs 1 0x7143) = box27136_7_gram9_run0 :=
  box27136_7_gram9_run0_eq

def box27136_7_gram9 : Tree 12 := .close 1 0x7143
private theorem box27136_7_gram9_checked : box27136_7_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram9_run (by decide +kernel)

private def box27136_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram8_right.bind (run row27136Orientation.signs 8 0x54a775a454a775a475b3b7a954a7b7a3))).map Grid.toRows)
private def box27136_7_gram10_run0 : Option (Grid 12) := box27136_7_gram10_run0Rows.map Grid.ofRows
private theorem box27136_7_gram10_run0_eq : (box27136_7_gram8_right.bind (run row27136Orientation.signs 8 0x54a775a454a775a475b3b7a954a7b7a3)) = box27136_7_gram10_run0 := by decide +kernel

private theorem box27136_7_gram10_run : box27136_7_gram8_right.bind (run row27136Orientation.signs 8 0x54a775a454a775a475b3b7a954a7b7a3) = box27136_7_gram10_run0 :=
  box27136_7_gram10_run0_eq

private def box27136_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram10_run0 0 0 4 7 (-78270274290432) false).map Grid.toRows)
private def box27136_7_gram10_left : Option (Grid 12) := box27136_7_gram10_leftRows.map Grid.ofRows
private theorem box27136_7_gram10_left_eq : splitChild? row27136Orientation.signs box27136_7_gram10_run0 0 0 4 7 (-78270274290432) false = box27136_7_gram10_left := by decide +kernel

private def box27136_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram10_run0 0 0 4 7 (-78270274290432) true).map Grid.toRows)
private def box27136_7_gram10_right : Option (Grid 12) := box27136_7_gram10_rightRows.map Grid.ofRows
private theorem box27136_7_gram10_right_eq : splitChild? row27136Orientation.signs box27136_7_gram10_run0 0 0 4 7 (-78270274290432) true = box27136_7_gram10_right := by decide +kernel

private def box27136_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram10_left.bind (run row27136Orientation.signs 31 0xb8a9a9b8b9a8ba98a8b7ba87b7a575a4a97454b397a3ba53b453a8919781b47193715341b7a9b198b4a754a7b7a5b1a597a475a471a47194a974a1749174))).map Grid.toRows)
private def box27136_7_gram11_run0 : Option (Grid 12) := box27136_7_gram11_run0Rows.map Grid.ofRows
private theorem box27136_7_gram11_run0_eq : (box27136_7_gram10_left.bind (run row27136Orientation.signs 31 0xb8a9a9b8b9a8ba98a8b7ba87b7a575a4a97454b397a3ba53b453a8919781b47193715341b7a9b198b4a754a7b7a5b1a597a475a471a47194a974a1749174)) = box27136_7_gram11_run0 := by decide +kernel

private theorem box27136_7_gram11_run : box27136_7_gram10_left.bind (run row27136Orientation.signs 31 0xb8a9a9b8b9a8ba98a8b7ba87b7a575a4a97454b397a3ba53b453a8919781b47193715341b7a9b198b4a754a7b7a5b1a597a475a471a47194a974a1749174) = box27136_7_gram11_run0 :=
  box27136_7_gram11_run0_eq

def box27136_7_gram11 : Tree 12 := .close 31 0xb8a9a9b8b9a8ba98a8b7ba87b7a575a4a97454b397a3ba53b453a8919781b47193715341b7a9b198b4a754a7b7a5b1a597a475a471a47194a974a1749174
private theorem box27136_7_gram11_checked : box27136_7_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram11_run (by decide +kernel)

private def box27136_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram10_right.bind (run row27136Orientation.signs 10 0xba71ba51b7a9b198b1a571a4a974a17481737143))).map Grid.toRows)
private def box27136_7_gram12_run0 : Option (Grid 12) := box27136_7_gram12_run0Rows.map Grid.ofRows
private theorem box27136_7_gram12_run0_eq : (box27136_7_gram10_right.bind (run row27136Orientation.signs 10 0xba71ba51b7a9b198b1a571a4a974a17481737143)) = box27136_7_gram12_run0 := by decide +kernel

private theorem box27136_7_gram12_run : box27136_7_gram10_right.bind (run row27136Orientation.signs 10 0xba71ba51b7a9b198b1a571a4a974a17481737143) = box27136_7_gram12_run0 :=
  box27136_7_gram12_run0_eq

def box27136_7_gram12 : Tree 12 := .close 10 0xba71ba51b7a9b198b1a571a4a974a17481737143
private theorem box27136_7_gram12_checked : box27136_7_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27136_7_gram12_run (by decide +kernel)

def box27136_7_gram10 : Tree 12 := .split 8 0x54a775a454a775a475b3b7a954a7b7a3 4 7 (-78270274290432) box27136_7_gram11 box27136_7_gram12
private theorem box27136_7_gram10_checked : box27136_7_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram10_run box27136_7_gram10_left_eq box27136_7_gram10_right_eq box27136_7_gram11_checked box27136_7_gram12_checked

def box27136_7_gram8 : Tree 12 := .split 4 0xb9a393ba71a4a974 3 7 (98132080491358) box27136_7_gram9 box27136_7_gram10
private theorem box27136_7_gram8_checked : box27136_7_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram8_run box27136_7_gram8_left_eq box27136_7_gram8_right_eq box27136_7_gram9_checked box27136_7_gram10_checked

def box27136_7_gram6 : Tree 12 := .split 3 0x54a775b3b7a3 4 7 (-89695008853962) box27136_7_gram7 box27136_7_gram8
private theorem box27136_7_gram6_checked : box27136_7_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram6_run box27136_7_gram6_left_eq box27136_7_gram6_right_eq box27136_7_gram7_checked box27136_7_gram8_checked

def box27136_7_gram4 : Tree 12 := .split 5 0xb9a371a4a1947194a974 3 7 (80124368103722) box27136_7_gram5 box27136_7_gram6
private theorem box27136_7_gram4_checked : box27136_7_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_7_gram4_run box27136_7_gram4_left_eq box27136_7_gram4_right_eq box27136_7_gram5_checked box27136_7_gram6_checked

private def box27136_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram3_right.bind (run row27136Orientation.signs 1 0x93a4))).map Grid.toRows)
private def box27136_7_gram13_run0 : Option (Grid 12) := box27136_7_gram13_run0Rows.map Grid.ofRows
private theorem box27136_7_gram13_run0_eq : (box27136_7_gram3_right.bind (run row27136Orientation.signs 1 0x93a4)) = box27136_7_gram13_run0 := by decide +kernel

private theorem box27136_7_gram13_run : box27136_7_gram3_right.bind (run row27136Orientation.signs 1 0x93a4) = box27136_7_gram13_run0 :=
  box27136_7_gram13_run0_eq

private def box27136_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram13_run0 0 0 3 7 (80124368103722) false).map Grid.toRows)
private def box27136_7_gram13_left : Option (Grid 12) := box27136_7_gram13_leftRows.map Grid.ofRows
private theorem box27136_7_gram13_left_eq : splitChild? row27136Orientation.signs box27136_7_gram13_run0 0 0 3 7 (80124368103722) false = box27136_7_gram13_left := by decide +kernel

private def box27136_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram13_run0 0 0 3 7 (80124368103722) true).map Grid.toRows)
private def box27136_7_gram13_right : Option (Grid 12) := box27136_7_gram13_rightRows.map Grid.ofRows
private theorem box27136_7_gram13_right_eq : splitChild? row27136Orientation.signs box27136_7_gram13_run0 0 0 3 7 (80124368103722) true = box27136_7_gram13_right := by decide +kernel

private def box27136_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram13_left.bind (run row27136Orientation.signs 2 0xa37575a3))).map Grid.toRows)
private def box27136_7_gram14_run0 : Option (Grid 12) := box27136_7_gram14_run0Rows.map Grid.ofRows
private theorem box27136_7_gram14_run0_eq : (box27136_7_gram13_left.bind (run row27136Orientation.signs 2 0xa37575a3)) = box27136_7_gram14_run0 := by decide +kernel

private theorem box27136_7_gram14_run : box27136_7_gram13_left.bind (run row27136Orientation.signs 2 0xa37575a3) = box27136_7_gram14_run0 :=
  box27136_7_gram14_run0_eq

def box27136_7_gram14 : Tree 12 := .close 2 0xa37575a3
private theorem box27136_7_gram14_checked : box27136_7_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram14_run (by decide +kernel)

private def box27136_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram13_right.bind (run row27136Orientation.signs 10 0x704370417143b051b198b9a37193a8b7937475b3))).map Grid.toRows)
private def box27136_7_gram15_run0 : Option (Grid 12) := box27136_7_gram15_run0Rows.map Grid.ofRows
private theorem box27136_7_gram15_run0_eq : (box27136_7_gram13_right.bind (run row27136Orientation.signs 10 0x704370417143b051b198b9a37193a8b7937475b3)) = box27136_7_gram15_run0 := by decide +kernel

private theorem box27136_7_gram15_run : box27136_7_gram13_right.bind (run row27136Orientation.signs 10 0x704370417143b051b198b9a37193a8b7937475b3) = box27136_7_gram15_run0 :=
  box27136_7_gram15_run0_eq

private def box27136_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram15_run0 0 0 4 7 (-43996070599841) false).map Grid.toRows)
private def box27136_7_gram15_left : Option (Grid 12) := box27136_7_gram15_leftRows.map Grid.ofRows
private theorem box27136_7_gram15_left_eq : splitChild? row27136Orientation.signs box27136_7_gram15_run0 0 0 4 7 (-43996070599841) false = box27136_7_gram15_left := by decide +kernel

private def box27136_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram15_run0 0 0 4 7 (-43996070599841) true).map Grid.toRows)
private def box27136_7_gram15_right : Option (Grid 12) := box27136_7_gram15_rightRows.map Grid.ofRows
private theorem box27136_7_gram15_right_eq : splitChild? row27136Orientation.signs box27136_7_gram15_run0 0 0 4 7 (-43996070599841) true = box27136_7_gram15_right := by decide +kernel

private def box27136_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram15_left.bind (run row27136Orientation.signs 12 0xa074a07373417041a09771a490a4a194a094a97490747143))).map Grid.toRows)
private def box27136_7_gram16_run0 : Option (Grid 12) := box27136_7_gram16_run0Rows.map Grid.ofRows
private theorem box27136_7_gram16_run0_eq : (box27136_7_gram15_left.bind (run row27136Orientation.signs 12 0xa074a07373417041a09771a490a4a194a094a97490747143)) = box27136_7_gram16_run0 := by decide +kernel

private theorem box27136_7_gram16_run : box27136_7_gram15_left.bind (run row27136Orientation.signs 12 0xa074a07373417041a09771a490a4a194a094a97490747143) = box27136_7_gram16_run0 :=
  box27136_7_gram16_run0_eq

def box27136_7_gram16 : Tree 12 := .close 12 0xa074a07373417041a09771a490a4a194a094a97490747143
private theorem box27136_7_gram16_checked : box27136_7_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram16_run (by decide +kernel)

private def box27136_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram15_right.bind (run row27136Orientation.signs 32 0xb3203210b296b0966074b9a3ba536492b0929062764292314231932121303210b29693749174907492712130321097b8b7a8b0a871a591746074b9a3b7937541a87042703270219771a593a4a394a094a9749374a1749074807371437043))).map Grid.toRows)
private def box27136_7_gram17_run0 : Option (Grid 12) := box27136_7_gram17_run0Rows.map Grid.ofRows
private theorem box27136_7_gram17_run0_eq : (box27136_7_gram15_right.bind (run row27136Orientation.signs 32 0xb3203210b296b0966074b9a3ba536492b0929062764292314231932121303210b29693749174907492712130321097b8b7a8b0a871a591746074b9a3b7937541a87042703270219771a593a4a394a094a9749374a1749074807371437043)) = box27136_7_gram17_run0 := by decide +kernel

private def box27136_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram17_run0.bind (run row27136Orientation.signs 15 0xb3203210b296b0966074b9a3ba536492b092906276429231423193212130))).map Grid.toRows)
private def box27136_7_gram17_run32 : Option (Grid 12) := box27136_7_gram17_run32Rows.map Grid.ofRows
private theorem box27136_7_gram17_run32_eq : (box27136_7_gram17_run0.bind (run row27136Orientation.signs 15 0xb3203210b296b0966074b9a3ba536492b092906276429231423193212130)) = box27136_7_gram17_run32 := by decide +kernel

private theorem box27136_7_gram17_run : box27136_7_gram15_right.bind (run row27136Orientation.signs 47 0xb3203210b296b0966074b9a3ba536492b0929062764292314231932121303210b29693749174907492712130321097b8b7a8b0a871a591746074b9a3b7937541a87042703270219771a593a4a394a094a9749374a1749074807371437043) = box27136_7_gram17_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0xb3203210b296b0966074b9a3ba536492b0929062764292314231932121303210b29693749174907492712130321097b8b7a8b0a871a591746074b9a3b7937541a87042703270219771a593a4a394a094a9749374a1749074807371437043 box27136_7_gram17_run0_eq (box27136_7_gram17_run32_eq)

def box27136_7_gram17 : Tree 12 := .close 47 0xb3203210b296b0966074b9a3ba536492b0929062764292314231932121303210b29693749174907492712130321097b8b7a8b0a871a591746074b9a3b7937541a87042703270219771a593a4a394a094a9749374a1749074807371437043
private theorem box27136_7_gram17_checked : box27136_7_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_7_gram17_run (by decide +kernel)

def box27136_7_gram15 : Tree 12 := .split 10 0x704370417143b051b198b9a37193a8b7937475b3 4 7 (-43996070599841) box27136_7_gram16 box27136_7_gram17
private theorem box27136_7_gram15_checked : box27136_7_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram15_run box27136_7_gram15_left_eq box27136_7_gram15_right_eq box27136_7_gram16_checked box27136_7_gram17_checked

def box27136_7_gram13 : Tree 12 := .split 1 0x93a4 3 7 (80124368103722) box27136_7_gram14 box27136_7_gram15
private theorem box27136_7_gram13_checked : box27136_7_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram13_run box27136_7_gram13_left_eq box27136_7_gram13_right_eq box27136_7_gram14_checked box27136_7_gram15_checked

def box27136_7_gram3 : Tree 12 := .split 4 0x75bab7a3b7837183 4 7 (-66845539726901) box27136_7_gram4 box27136_7_gram13
theorem box27136_7_gram3_checked : box27136_7_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27136_7_gram3_run box27136_7_gram3_left_eq box27136_7_gram3_right_eq box27136_7_gram4_checked box27136_7_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

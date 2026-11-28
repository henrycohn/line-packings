module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.Bounds

/-! # Gram checks for row 27136 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram2_left.bind (run row27136Orientation.signs 3 0x73a575bab7a3))).map Grid.toRows)
private def box27136_5_gram3_run0 : Option (Grid 12) := box27136_5_gram3_run0Rows.map Grid.ofRows
private theorem box27136_5_gram3_run0_eq : (box27136_5_gram2_left.bind (run row27136Orientation.signs 3 0x73a575bab7a3)) = box27136_5_gram3_run0 := by decide +kernel

private theorem box27136_5_gram3_run : box27136_5_gram2_left.bind (run row27136Orientation.signs 3 0x73a575bab7a3) = box27136_5_gram3_run0 :=
  box27136_5_gram3_run0_eq

private def box27136_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram3_run0 0 0 4 7 (-65397079532511) false).map Grid.toRows)
private def box27136_5_gram3_left : Option (Grid 12) := box27136_5_gram3_leftRows.map Grid.ofRows
private theorem box27136_5_gram3_left_eq : splitChild? row27136Orientation.signs box27136_5_gram3_run0 0 0 4 7 (-65397079532511) false = box27136_5_gram3_left := by decide +kernel

private def box27136_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram3_run0 0 0 4 7 (-65397079532511) true).map Grid.toRows)
private def box27136_5_gram3_right : Option (Grid 12) := box27136_5_gram3_rightRows.map Grid.ofRows
private theorem box27136_5_gram3_right_eq : splitChild? row27136Orientation.signs box27136_5_gram3_run0 0 0 4 7 (-65397079532511) true = box27136_5_gram3_right := by decide +kernel

private def box27136_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram3_left.bind (run row27136Orientation.signs 3 0x71a4a1947194))).map Grid.toRows)
private def box27136_5_gram4_run0 : Option (Grid 12) := box27136_5_gram4_run0Rows.map Grid.ofRows
private theorem box27136_5_gram4_run0_eq : (box27136_5_gram3_left.bind (run row27136Orientation.signs 3 0x71a4a1947194)) = box27136_5_gram4_run0 := by decide +kernel

private theorem box27136_5_gram4_run : box27136_5_gram3_left.bind (run row27136Orientation.signs 3 0x71a4a1947194) = box27136_5_gram4_run0 :=
  box27136_5_gram4_run0_eq

private def box27136_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram4_run0 0 0 3 7 (87398808040019) false).map Grid.toRows)
private def box27136_5_gram4_left : Option (Grid 12) := box27136_5_gram4_leftRows.map Grid.ofRows
private theorem box27136_5_gram4_left_eq : splitChild? row27136Orientation.signs box27136_5_gram4_run0 0 0 3 7 (87398808040019) false = box27136_5_gram4_left := by decide +kernel

private def box27136_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram4_run0 0 0 3 7 (87398808040019) true).map Grid.toRows)
private def box27136_5_gram4_right : Option (Grid 12) := box27136_5_gram4_rightRows.map Grid.ofRows
private theorem box27136_5_gram4_right_eq : splitChild? row27136Orientation.signs box27136_5_gram4_run0 0 0 3 7 (87398808040019) true = box27136_5_gram4_right := by decide +kernel

private def box27136_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram4_left.bind (run row27136Orientation.signs 3 0x97a4a9739371))).map Grid.toRows)
private def box27136_5_gram5_run0 : Option (Grid 12) := box27136_5_gram5_run0Rows.map Grid.ofRows
private theorem box27136_5_gram5_run0_eq : (box27136_5_gram4_left.bind (run row27136Orientation.signs 3 0x97a4a9739371)) = box27136_5_gram5_run0 := by decide +kernel

private theorem box27136_5_gram5_run : box27136_5_gram4_left.bind (run row27136Orientation.signs 3 0x97a4a9739371) = box27136_5_gram5_run0 :=
  box27136_5_gram5_run0_eq

def box27136_5_gram5 : Tree 12 := .close 3 0x97a4a9739371
private theorem box27136_5_gram5_checked : box27136_5_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram5_run (by decide +kernel)

private def box27136_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3))).map Grid.toRows)
private def box27136_5_gram6_run0 : Option (Grid 12) := box27136_5_gram6_run0Rows.map Grid.ofRows
private theorem box27136_5_gram6_run0_eq : (box27136_5_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3)) = box27136_5_gram6_run0 := by decide +kernel

private theorem box27136_5_gram6_run : box27136_5_gram4_right.bind (run row27136Orientation.signs 3 0x54a775b3b7a3) = box27136_5_gram6_run0 :=
  box27136_5_gram6_run0_eq

private def box27136_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram6_run0 0 0 4 7 (-88603842179923) false).map Grid.toRows)
private def box27136_5_gram6_left : Option (Grid 12) := box27136_5_gram6_leftRows.map Grid.ofRows
private theorem box27136_5_gram6_left_eq : splitChild? row27136Orientation.signs box27136_5_gram6_run0 0 0 4 7 (-88603842179923) false = box27136_5_gram6_left := by decide +kernel

private def box27136_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram6_run0 0 0 4 7 (-88603842179923) true).map Grid.toRows)
private def box27136_5_gram6_right : Option (Grid 12) := box27136_5_gram6_rightRows.map Grid.ofRows
private theorem box27136_5_gram6_right_eq : splitChild? row27136Orientation.signs box27136_5_gram6_run0 0 0 4 7 (-88603842179923) true = box27136_5_gram6_right := by decide +kernel

private def box27136_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram6_left.bind (run row27136Orientation.signs 10 0x75b375a37541534154a7b7a575a471a4a194a974))).map Grid.toRows)
private def box27136_5_gram7_run0 : Option (Grid 12) := box27136_5_gram7_run0Rows.map Grid.ofRows
private theorem box27136_5_gram7_run0_eq : (box27136_5_gram6_left.bind (run row27136Orientation.signs 10 0x75b375a37541534154a7b7a575a471a4a194a974)) = box27136_5_gram7_run0 := by decide +kernel

private theorem box27136_5_gram7_run : box27136_5_gram6_left.bind (run row27136Orientation.signs 10 0x75b375a37541534154a7b7a575a471a4a194a974) = box27136_5_gram7_run0 :=
  box27136_5_gram7_run0_eq

def box27136_5_gram7 : Tree 12 := .close 10 0x75b375a37541534154a7b7a575a471a4a194a974
private theorem box27136_5_gram7_checked : box27136_5_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram7_run (by decide +kernel)

private def box27136_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram6_right.bind (run row27136Orientation.signs 32 0x503153a775a475b3b740b7a997b854a775a4a97475b3b453b0515041b740b7a997b854a775a475b3b453b0515041b740b7a954a775a470a475b3b9a3b453b051a041504193bab7a9b19854a7b4a575a4a1749174b9a3703193ba54a775a471a4a194a974))).map Grid.toRows)
private def box27136_5_gram8_run0 : Option (Grid 12) := box27136_5_gram8_run0Rows.map Grid.ofRows
private theorem box27136_5_gram8_run0_eq : (box27136_5_gram6_right.bind (run row27136Orientation.signs 32 0x503153a775a475b3b740b7a997b854a775a4a97475b3b453b0515041b740b7a997b854a775a475b3b453b0515041b740b7a954a775a470a475b3b9a3b453b051a041504193bab7a9b19854a7b4a575a4a1749174b9a3703193ba54a775a471a4a194a974)) = box27136_5_gram8_run0 := by decide +kernel

private def box27136_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram8_run0.bind (run row27136Orientation.signs 18 0x503153a775a475b3b740b7a997b854a775a4a97475b3b453b0515041b740b7a997b854a7))).map Grid.toRows)
private def box27136_5_gram8_run32 : Option (Grid 12) := box27136_5_gram8_run32Rows.map Grid.ofRows
private theorem box27136_5_gram8_run32_eq : (box27136_5_gram8_run0.bind (run row27136Orientation.signs 18 0x503153a775a475b3b740b7a997b854a775a4a97475b3b453b0515041b740b7a997b854a7)) = box27136_5_gram8_run32 := by decide +kernel

private theorem box27136_5_gram8_run : box27136_5_gram6_right.bind (run row27136Orientation.signs 50 0x503153a775a475b3b740b7a997b854a775a4a97475b3b453b0515041b740b7a997b854a775a475b3b453b0515041b740b7a954a775a470a475b3b9a3b453b051a041504193bab7a9b19854a7b4a575a4a1749174b9a3703193ba54a775a471a4a194a974) = box27136_5_gram8_run32 :=
  run_from_eq row27136Orientation.signs 32 18 0x503153a775a475b3b740b7a997b854a775a4a97475b3b453b0515041b740b7a997b854a775a475b3b453b0515041b740b7a954a775a470a475b3b9a3b453b051a041504193bab7a9b19854a7b4a575a4a1749174b9a3703193ba54a775a471a4a194a974 box27136_5_gram8_run0_eq (box27136_5_gram8_run32_eq)

def box27136_5_gram8 : Tree 12 := .close 50 0x503153a775a475b3b740b7a997b854a775a4a97475b3b453b0515041b740b7a997b854a775a475b3b453b0515041b740b7a954a775a470a475b3b9a3b453b051a041504193bab7a9b19854a7b4a575a4a1749174b9a3703193ba54a775a471a4a194a974
private theorem box27136_5_gram8_checked : box27136_5_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram8_run (by decide +kernel)

def box27136_5_gram6 : Tree 12 := .split 3 0x54a775b3b7a3 4 7 (-88603842179923) box27136_5_gram7 box27136_5_gram8
private theorem box27136_5_gram6_checked : box27136_5_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram6_run box27136_5_gram6_left_eq box27136_5_gram6_right_eq box27136_5_gram7_checked box27136_5_gram8_checked

def box27136_5_gram4 : Tree 12 := .split 3 0x71a4a1947194 3 7 (87398808040019) box27136_5_gram5 box27136_5_gram6
private theorem box27136_5_gram4_checked : box27136_5_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram4_run box27136_5_gram4_left_eq box27136_5_gram4_right_eq box27136_5_gram5_checked box27136_5_gram6_checked

private def box27136_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram3_right.bind (run row27136Orientation.signs 4 0xb9a393a4a9749374))).map Grid.toRows)
private def box27136_5_gram9_run0 : Option (Grid 12) := box27136_5_gram9_run0Rows.map Grid.ofRows
private theorem box27136_5_gram9_run0_eq : (box27136_5_gram3_right.bind (run row27136Orientation.signs 4 0xb9a393a4a9749374)) = box27136_5_gram9_run0 := by decide +kernel

private theorem box27136_5_gram9_run : box27136_5_gram3_right.bind (run row27136Orientation.signs 4 0xb9a393a4a9749374) = box27136_5_gram9_run0 :=
  box27136_5_gram9_run0_eq

private def box27136_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram9_run0 0 0 3 7 (87398808040019) false).map Grid.toRows)
private def box27136_5_gram9_left : Option (Grid 12) := box27136_5_gram9_leftRows.map Grid.ofRows
private theorem box27136_5_gram9_left_eq : splitChild? row27136Orientation.signs box27136_5_gram9_run0 0 0 3 7 (87398808040019) false = box27136_5_gram9_left := by decide +kernel

private def box27136_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram9_run0 0 0 3 7 (87398808040019) true).map Grid.toRows)
private def box27136_5_gram9_right : Option (Grid 12) := box27136_5_gram9_rightRows.map Grid.ofRows
private theorem box27136_5_gram9_right_eq : splitChild? row27136Orientation.signs box27136_5_gram9_run0 0 0 3 7 (87398808040019) true = box27136_5_gram9_right := by decide +kernel

private def box27136_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram9_left.bind (run row27136Orientation.signs 5 0xa175a17475a371437130))).map Grid.toRows)
private def box27136_5_gram10_run0 : Option (Grid 12) := box27136_5_gram10_run0Rows.map Grid.ofRows
private theorem box27136_5_gram10_run0_eq : (box27136_5_gram9_left.bind (run row27136Orientation.signs 5 0xa175a17475a371437130)) = box27136_5_gram10_run0 := by decide +kernel

private theorem box27136_5_gram10_run : box27136_5_gram9_left.bind (run row27136Orientation.signs 5 0xa175a17475a371437130) = box27136_5_gram10_run0 :=
  box27136_5_gram10_run0_eq

def box27136_5_gram10 : Tree 12 := .close 5 0xa175a17475a371437130
private theorem box27136_5_gram10_checked : box27136_5_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram10_run (by decide +kernel)

private def box27136_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram9_right.bind (run row27136Orientation.signs 16 0x213032102130321071a521303270807370437041a17475b37143b7a371937130))).map Grid.toRows)
private def box27136_5_gram11_run0 : Option (Grid 12) := box27136_5_gram11_run0Rows.map Grid.ofRows
private theorem box27136_5_gram11_run0_eq : (box27136_5_gram9_right.bind (run row27136Orientation.signs 16 0x213032102130321071a521303270807370437041a17475b37143b7a371937130)) = box27136_5_gram11_run0 := by decide +kernel

private theorem box27136_5_gram11_run : box27136_5_gram9_right.bind (run row27136Orientation.signs 16 0x213032102130321071a521303270807370437041a17475b37143b7a371937130) = box27136_5_gram11_run0 :=
  box27136_5_gram11_run0_eq

private def box27136_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram11_run0 0 0 4 7 (-42190316885099) false).map Grid.toRows)
private def box27136_5_gram11_left : Option (Grid 12) := box27136_5_gram11_leftRows.map Grid.ofRows
private theorem box27136_5_gram11_left_eq : splitChild? row27136Orientation.signs box27136_5_gram11_run0 0 0 4 7 (-42190316885099) false = box27136_5_gram11_left := by decide +kernel

private def box27136_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram11_run0 0 0 4 7 (-42190316885099) true).map Grid.toRows)
private def box27136_5_gram11_right : Option (Grid 12) := box27136_5_gram11_rightRows.map Grid.ofRows
private theorem box27136_5_gram11_right_eq : splitChild? row27136Orientation.signs box27136_5_gram11_run0 0 0 4 7 (-42190316885099) true = box27136_5_gram11_right := by decide +kernel

private def box27136_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram11_left.bind (run row27136Orientation.signs 4 0x307171a4a194a974))).map Grid.toRows)
private def box27136_5_gram12_run0 : Option (Grid 12) := box27136_5_gram12_run0Rows.map Grid.ofRows
private theorem box27136_5_gram12_run0_eq : (box27136_5_gram11_left.bind (run row27136Orientation.signs 4 0x307171a4a194a974)) = box27136_5_gram12_run0 := by decide +kernel

private theorem box27136_5_gram12_run : box27136_5_gram11_left.bind (run row27136Orientation.signs 4 0x307171a4a194a974) = box27136_5_gram12_run0 :=
  box27136_5_gram12_run0_eq

def box27136_5_gram12 : Tree 12 := .close 4 0x307171a4a194a974
private theorem box27136_5_gram12_checked : box27136_5_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram12_run (by decide +kernel)

private def box27136_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram11_right.bind (run row27136Orientation.signs 32 0xb210b296b096b1a5a17590746074b9a375a376926492b0929062754192314270321097b8b7a8b0a8b29671a5a094a974a87493749274a1749174217490746074847342738073714370434271423184703210))).map Grid.toRows)
private def box27136_5_gram13_run0 : Option (Grid 12) := box27136_5_gram13_run0Rows.map Grid.ofRows
private theorem box27136_5_gram13_run0_eq : (box27136_5_gram11_right.bind (run row27136Orientation.signs 32 0xb210b296b096b1a5a17590746074b9a375a376926492b0929062754192314270321097b8b7a8b0a8b29671a5a094a974a87493749274a1749174217490746074847342738073714370434271423184703210)) = box27136_5_gram13_run0 := by decide +kernel

private def box27136_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram13_run0.bind (run row27136Orientation.signs 9 0xb210b296b096b1a5a17590746074b9a375a3))).map Grid.toRows)
private def box27136_5_gram13_run32 : Option (Grid 12) := box27136_5_gram13_run32Rows.map Grid.ofRows
private theorem box27136_5_gram13_run32_eq : (box27136_5_gram13_run0.bind (run row27136Orientation.signs 9 0xb210b296b096b1a5a17590746074b9a375a3)) = box27136_5_gram13_run32 := by decide +kernel

private theorem box27136_5_gram13_run : box27136_5_gram11_right.bind (run row27136Orientation.signs 41 0xb210b296b096b1a5a17590746074b9a375a376926492b0929062754192314270321097b8b7a8b0a8b29671a5a094a974a87493749274a1749174217490746074847342738073714370434271423184703210) = box27136_5_gram13_run32 :=
  run_from_eq row27136Orientation.signs 32 9 0xb210b296b096b1a5a17590746074b9a375a376926492b0929062754192314270321097b8b7a8b0a8b29671a5a094a974a87493749274a1749174217490746074847342738073714370434271423184703210 box27136_5_gram13_run0_eq (box27136_5_gram13_run32_eq)

def box27136_5_gram13 : Tree 12 := .close 41 0xb210b296b096b1a5a17590746074b9a375a376926492b0929062754192314270321097b8b7a8b0a8b29671a5a094a974a87493749274a1749174217490746074847342738073714370434271423184703210
private theorem box27136_5_gram13_checked : box27136_5_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram13_run (by decide +kernel)

def box27136_5_gram11 : Tree 12 := .split 16 0x213032102130321071a521303270807370437041a17475b37143b7a371937130 4 7 (-42190316885099) box27136_5_gram12 box27136_5_gram13
private theorem box27136_5_gram11_checked : box27136_5_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram11_run box27136_5_gram11_left_eq box27136_5_gram11_right_eq box27136_5_gram12_checked box27136_5_gram13_checked

def box27136_5_gram9 : Tree 12 := .split 4 0xb9a393a4a9749374 3 7 (87398808040019) box27136_5_gram10 box27136_5_gram11
private theorem box27136_5_gram9_checked : box27136_5_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram9_run box27136_5_gram9_left_eq box27136_5_gram9_right_eq box27136_5_gram10_checked box27136_5_gram11_checked

def box27136_5_gram3 : Tree 12 := .split 3 0x73a575bab7a3 4 7 (-65397079532511) box27136_5_gram4 box27136_5_gram9
theorem box27136_5_gram3_checked : box27136_5_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram3_run box27136_5_gram3_left_eq box27136_5_gram3_right_eq box27136_5_gram4_checked box27136_5_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

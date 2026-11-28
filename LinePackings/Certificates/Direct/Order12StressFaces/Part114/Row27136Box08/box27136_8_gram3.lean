module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

/-! # Gram checks for row 27136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram2_left.bind (run row27136Orientation.signs 4 0x73a575bab7a3b783))).map Grid.toRows)
private def box27136_8_gram3_run0 : Option (Grid 12) := box27136_8_gram3_run0Rows.map Grid.ofRows
private theorem box27136_8_gram3_run0_eq : (box27136_8_gram2_left.bind (run row27136Orientation.signs 4 0x73a575bab7a3b783)) = box27136_8_gram3_run0 := by decide +kernel

private theorem box27136_8_gram3_run : box27136_8_gram2_left.bind (run row27136Orientation.signs 4 0x73a575bab7a3b783) = box27136_8_gram3_run0 :=
  box27136_8_gram3_run0_eq

private def box27136_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram3_run0 0 0 4 7 (-67563580767369) false).map Grid.toRows)
private def box27136_8_gram3_left : Option (Grid 12) := box27136_8_gram3_leftRows.map Grid.ofRows
private theorem box27136_8_gram3_left_eq : splitChild? row27136Orientation.signs box27136_8_gram3_run0 0 0 4 7 (-67563580767369) false = box27136_8_gram3_left := by decide +kernel

private def box27136_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram3_run0 0 0 4 7 (-67563580767369) true).map Grid.toRows)
private def box27136_8_gram3_right : Option (Grid 12) := box27136_8_gram3_rightRows.map Grid.ofRows
private theorem box27136_8_gram3_right_eq : splitChild? row27136Orientation.signs box27136_8_gram3_run0 0 0 4 7 (-67563580767369) true = box27136_8_gram3_right := by decide +kernel

private def box27136_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram3_left.bind (run row27136Orientation.signs 4 0xb9a3b0517194a974))).map Grid.toRows)
private def box27136_8_gram4_run0 : Option (Grid 12) := box27136_8_gram4_run0Rows.map Grid.ofRows
private theorem box27136_8_gram4_run0_eq : (box27136_8_gram3_left.bind (run row27136Orientation.signs 4 0xb9a3b0517194a974)) = box27136_8_gram4_run0 := by decide +kernel

private theorem box27136_8_gram4_run : box27136_8_gram3_left.bind (run row27136Orientation.signs 4 0xb9a3b0517194a974) = box27136_8_gram4_run0 :=
  box27136_8_gram4_run0_eq

private def box27136_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram4_run0 0 0 3 7 (76456876357629) false).map Grid.toRows)
private def box27136_8_gram4_left : Option (Grid 12) := box27136_8_gram4_leftRows.map Grid.ofRows
private theorem box27136_8_gram4_left_eq : splitChild? row27136Orientation.signs box27136_8_gram4_run0 0 0 3 7 (76456876357629) false = box27136_8_gram4_left := by decide +kernel

private def box27136_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram4_run0 0 0 3 7 (76456876357629) true).map Grid.toRows)
private def box27136_8_gram4_right : Option (Grid 12) := box27136_8_gram4_rightRows.map Grid.ofRows
private theorem box27136_8_gram4_right_eq : splitChild? row27136Orientation.signs box27136_8_gram4_run0 0 0 3 7 (76456876357629) true = box27136_8_gram4_right := by decide +kernel

private def box27136_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram4_left.bind (run row27136Orientation.signs 2 0x75b375a3))).map Grid.toRows)
private def box27136_8_gram5_run0 : Option (Grid 12) := box27136_8_gram5_run0Rows.map Grid.ofRows
private theorem box27136_8_gram5_run0_eq : (box27136_8_gram4_left.bind (run row27136Orientation.signs 2 0x75b375a3)) = box27136_8_gram5_run0 := by decide +kernel

private theorem box27136_8_gram5_run : box27136_8_gram4_left.bind (run row27136Orientation.signs 2 0x75b375a3) = box27136_8_gram5_run0 :=
  box27136_8_gram5_run0_eq

def box27136_8_gram5 : Tree 12 := .close 2 0x75b375a3
private theorem box27136_8_gram5_checked : box27136_8_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram5_run (by decide +kernel)

private def box27136_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram4_right.bind (run row27136Orientation.signs 3 0x54a775bab7a3))).map Grid.toRows)
private def box27136_8_gram6_run0 : Option (Grid 12) := box27136_8_gram6_run0Rows.map Grid.ofRows
private theorem box27136_8_gram6_run0_eq : (box27136_8_gram4_right.bind (run row27136Orientation.signs 3 0x54a775bab7a3)) = box27136_8_gram6_run0 := by decide +kernel

private theorem box27136_8_gram6_run : box27136_8_gram4_right.bind (run row27136Orientation.signs 3 0x54a775bab7a3) = box27136_8_gram6_run0 :=
  box27136_8_gram6_run0_eq

private def box27136_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram6_run0 0 0 4 7 (-90229853952007) false).map Grid.toRows)
private def box27136_8_gram6_left : Option (Grid 12) := box27136_8_gram6_leftRows.map Grid.ofRows
private theorem box27136_8_gram6_left_eq : splitChild? row27136Orientation.signs box27136_8_gram6_run0 0 0 4 7 (-90229853952007) false = box27136_8_gram6_left := by decide +kernel

private def box27136_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram6_run0 0 0 4 7 (-90229853952007) true).map Grid.toRows)
private def box27136_8_gram6_right : Option (Grid 12) := box27136_8_gram6_rightRows.map Grid.ofRows
private theorem box27136_8_gram6_right_eq : splitChild? row27136Orientation.signs box27136_8_gram6_run0 0 0 4 7 (-90229853952007) true = box27136_8_gram6_right := by decide +kernel

private def box27136_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram6_left.bind (run row27136Orientation.signs 32 0xb753534154b0b470b74070bab7a9b0a9b4a754a7b0a7b7a575a470a4a974a074907475b3b9a3b073a0417041504175bab7a954a7a19797a475a471a4a19471947094a9749374))).map Grid.toRows)
private def box27136_8_gram7_run0 : Option (Grid 12) := box27136_8_gram7_run0Rows.map Grid.ofRows
private theorem box27136_8_gram7_run0_eq : (box27136_8_gram6_left.bind (run row27136Orientation.signs 32 0xb753534154b0b470b74070bab7a9b0a9b4a754a7b0a7b7a575a470a4a974a074907475b3b9a3b073a0417041504175bab7a954a7a19797a475a471a4a19471947094a9749374)) = box27136_8_gram7_run0 := by decide +kernel

private def box27136_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram7_run0.bind (run row27136Orientation.signs 3 0xb753534154b0))).map Grid.toRows)
private def box27136_8_gram7_run32 : Option (Grid 12) := box27136_8_gram7_run32Rows.map Grid.ofRows
private theorem box27136_8_gram7_run32_eq : (box27136_8_gram7_run0.bind (run row27136Orientation.signs 3 0xb753534154b0)) = box27136_8_gram7_run32 := by decide +kernel

private theorem box27136_8_gram7_run : box27136_8_gram6_left.bind (run row27136Orientation.signs 35 0xb753534154b0b470b74070bab7a9b0a9b4a754a7b0a7b7a575a470a4a974a074907475b3b9a3b073a0417041504175bab7a954a7a19797a475a471a4a19471947094a9749374) = box27136_8_gram7_run32 :=
  run_from_eq row27136Orientation.signs 32 3 0xb753534154b0b470b74070bab7a9b0a9b4a754a7b0a7b7a575a470a4a974a074907475b3b9a3b073a0417041504175bab7a954a7a19797a475a471a4a19471947094a9749374 box27136_8_gram7_run0_eq (box27136_8_gram7_run32_eq)

def box27136_8_gram7 : Tree 12 := .close 35 0xb753534154b0b470b74070bab7a9b0a9b4a754a7b0a7b7a575a470a4a974a074907475b3b9a3b073a0417041504175bab7a954a7a19797a475a471a4a19471947094a9749374
private theorem box27136_8_gram7_checked : box27136_8_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram7_run (by decide +kernel)

private def box27136_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram6_right.bind (run row27136Orientation.signs 3 0x71a4a194a974))).map Grid.toRows)
private def box27136_8_gram8_run0 : Option (Grid 12) := box27136_8_gram8_run0Rows.map Grid.ofRows
private theorem box27136_8_gram8_run0_eq : (box27136_8_gram6_right.bind (run row27136Orientation.signs 3 0x71a4a194a974)) = box27136_8_gram8_run0 := by decide +kernel

private theorem box27136_8_gram8_run : box27136_8_gram6_right.bind (run row27136Orientation.signs 3 0x71a4a194a974) = box27136_8_gram8_run0 :=
  box27136_8_gram8_run0_eq

private def box27136_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram8_run0 0 0 3 7 (96645199653522) false).map Grid.toRows)
private def box27136_8_gram8_left : Option (Grid 12) := box27136_8_gram8_leftRows.map Grid.ofRows
private theorem box27136_8_gram8_left_eq : splitChild? row27136Orientation.signs box27136_8_gram8_run0 0 0 3 7 (96645199653522) false = box27136_8_gram8_left := by decide +kernel

private def box27136_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram8_run0 0 0 3 7 (96645199653522) true).map Grid.toRows)
private def box27136_8_gram8_right : Option (Grid 12) := box27136_8_gram8_rightRows.map Grid.ofRows
private theorem box27136_8_gram8_right_eq : splitChild? row27136Orientation.signs box27136_8_gram8_run0 0 0 3 7 (96645199653522) true = box27136_8_gram8_right := by decide +kernel

private def box27136_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram8_left.bind (run row27136Orientation.signs 1 0x7143))).map Grid.toRows)
private def box27136_8_gram9_run0 : Option (Grid 12) := box27136_8_gram9_run0Rows.map Grid.ofRows
private theorem box27136_8_gram9_run0_eq : (box27136_8_gram8_left.bind (run row27136Orientation.signs 1 0x7143)) = box27136_8_gram9_run0 := by decide +kernel

private theorem box27136_8_gram9_run : box27136_8_gram8_left.bind (run row27136Orientation.signs 1 0x7143) = box27136_8_gram9_run0 :=
  box27136_8_gram9_run0_eq

def box27136_8_gram9 : Tree 12 := .close 1 0x7143
private theorem box27136_8_gram9_checked : box27136_8_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram9_run (by decide +kernel)

private def box27136_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram8_right.bind (run row27136Orientation.signs 5 0x54a775b3b9a3b7a39371))).map Grid.toRows)
private def box27136_8_gram10_run0 : Option (Grid 12) := box27136_8_gram10_run0Rows.map Grid.ofRows
private theorem box27136_8_gram10_run0_eq : (box27136_8_gram8_right.bind (run row27136Orientation.signs 5 0x54a775b3b9a3b7a39371)) = box27136_8_gram10_run0 := by decide +kernel

private theorem box27136_8_gram10_run : box27136_8_gram8_right.bind (run row27136Orientation.signs 5 0x54a775b3b9a3b7a39371) = box27136_8_gram10_run0 :=
  box27136_8_gram10_run0_eq

private def box27136_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram10_run0 0 0 4 7 (-78896717359688) false).map Grid.toRows)
private def box27136_8_gram10_left : Option (Grid 12) := box27136_8_gram10_leftRows.map Grid.ofRows
private theorem box27136_8_gram10_left_eq : splitChild? row27136Orientation.signs box27136_8_gram10_run0 0 0 4 7 (-78896717359688) false = box27136_8_gram10_left := by decide +kernel

private def box27136_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram10_run0 0 0 4 7 (-78896717359688) true).map Grid.toRows)
private def box27136_8_gram10_right : Option (Grid 12) := box27136_8_gram10_rightRows.map Grid.ofRows
private theorem box27136_8_gram10_right_eq : splitChild? row27136Orientation.signs box27136_8_gram10_run0 0 0 4 7 (-78896717359688) true = box27136_8_gram10_right := by decide +kernel

private def box27136_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram10_left.bind (run row27136Orientation.signs 31 0xb7535341b740b7a9b0a997b8b4a754a7b7a575a4a974a074907475b3b07397815471a041704175bab7a954a7b7a597a475a471a471947094a974a1749174))).map Grid.toRows)
private def box27136_8_gram11_run0 : Option (Grid 12) := box27136_8_gram11_run0Rows.map Grid.ofRows
private theorem box27136_8_gram11_run0_eq : (box27136_8_gram10_left.bind (run row27136Orientation.signs 31 0xb7535341b740b7a9b0a997b8b4a754a7b7a575a4a974a074907475b3b07397815471a041704175bab7a954a7b7a597a475a471a471947094a974a1749174)) = box27136_8_gram11_run0 := by decide +kernel

private theorem box27136_8_gram11_run : box27136_8_gram10_left.bind (run row27136Orientation.signs 31 0xb7535341b740b7a9b0a997b8b4a754a7b7a575a4a974a074907475b3b07397815471a041704175bab7a954a7b7a597a475a471a471947094a974a1749174) = box27136_8_gram11_run0 :=
  box27136_8_gram11_run0_eq

def box27136_8_gram11 : Tree 12 := .close 31 0xb7535341b740b7a9b0a997b8b4a754a7b7a575a4a974a074907475b3b07397815471a041704175bab7a954a7b7a597a475a471a471947094a974a1749174
private theorem box27136_8_gram11_checked : box27136_8_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram11_run (by decide +kernel)

private def box27136_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram10_right.bind (run row27136Orientation.signs 22 0xb754b7a375a3b4a354a375b1b7a154a1ba71b471ba51b451a341b7a9b198b1a575a471a4a974a17481737143))).map Grid.toRows)
private def box27136_8_gram12_run0 : Option (Grid 12) := box27136_8_gram12_run0Rows.map Grid.ofRows
private theorem box27136_8_gram12_run0_eq : (box27136_8_gram10_right.bind (run row27136Orientation.signs 22 0xb754b7a375a3b4a354a375b1b7a154a1ba71b471ba51b451a341b7a9b198b1a575a471a4a974a17481737143)) = box27136_8_gram12_run0 := by decide +kernel

private theorem box27136_8_gram12_run : box27136_8_gram10_right.bind (run row27136Orientation.signs 22 0xb754b7a375a3b4a354a375b1b7a154a1ba71b471ba51b451a341b7a9b198b1a575a471a4a974a17481737143) = box27136_8_gram12_run0 :=
  box27136_8_gram12_run0_eq

def box27136_8_gram12 : Tree 12 := .close 22 0xb754b7a375a3b4a354a375b1b7a154a1ba71b471ba51b451a341b7a9b198b1a575a471a4a974a17481737143
private theorem box27136_8_gram12_checked : box27136_8_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram12_run (by decide +kernel)

def box27136_8_gram10 : Tree 12 := .split 5 0x54a775b3b9a3b7a39371 4 7 (-78896717359688) box27136_8_gram11 box27136_8_gram12
private theorem box27136_8_gram10_checked : box27136_8_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram10_run box27136_8_gram10_left_eq box27136_8_gram10_right_eq box27136_8_gram11_checked box27136_8_gram12_checked

def box27136_8_gram8 : Tree 12 := .split 3 0x71a4a194a974 3 7 (96645199653522) box27136_8_gram9 box27136_8_gram10
private theorem box27136_8_gram8_checked : box27136_8_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram8_run box27136_8_gram8_left_eq box27136_8_gram8_right_eq box27136_8_gram9_checked box27136_8_gram10_checked

def box27136_8_gram6 : Tree 12 := .split 3 0x54a775bab7a3 4 7 (-90229853952007) box27136_8_gram7 box27136_8_gram8
private theorem box27136_8_gram6_checked : box27136_8_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram6_run box27136_8_gram6_left_eq box27136_8_gram6_right_eq box27136_8_gram7_checked box27136_8_gram8_checked

def box27136_8_gram4 : Tree 12 := .split 4 0xb9a3b0517194a974 3 7 (76456876357629) box27136_8_gram5 box27136_8_gram6
private theorem box27136_8_gram4_checked : box27136_8_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram4_run box27136_8_gram4_left_eq box27136_8_gram4_right_eq box27136_8_gram5_checked box27136_8_gram6_checked

private theorem box27136_8_gram13_run : box27136_8_gram3_right.bind (run row27136Orientation.signs 0 0x0) = box27136_8_gram3_right :=
  run_from_zero row27136Orientation.signs 0 box27136_8_gram3_right

private def box27136_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram3_right 0 0 3 7 (76456876357629) false).map Grid.toRows)
private def box27136_8_gram13_left : Option (Grid 12) := box27136_8_gram13_leftRows.map Grid.ofRows
private theorem box27136_8_gram13_left_eq : splitChild? row27136Orientation.signs box27136_8_gram3_right 0 0 3 7 (76456876357629) false = box27136_8_gram13_left := by decide +kernel

private def box27136_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram3_right 0 0 3 7 (76456876357629) true).map Grid.toRows)
private def box27136_8_gram13_right : Option (Grid 12) := box27136_8_gram13_rightRows.map Grid.ofRows
private theorem box27136_8_gram13_right_eq : splitChild? row27136Orientation.signs box27136_8_gram3_right 0 0 3 7 (76456876357629) true = box27136_8_gram13_right := by decide +kernel

private def box27136_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram13_left.bind (run row27136Orientation.signs 2 0x75b375a3))).map Grid.toRows)
private def box27136_8_gram14_run0 : Option (Grid 12) := box27136_8_gram14_run0Rows.map Grid.ofRows
private theorem box27136_8_gram14_run0_eq : (box27136_8_gram13_left.bind (run row27136Orientation.signs 2 0x75b375a3)) = box27136_8_gram14_run0 := by decide +kernel

private theorem box27136_8_gram14_run : box27136_8_gram13_left.bind (run row27136Orientation.signs 2 0x75b375a3) = box27136_8_gram14_run0 :=
  box27136_8_gram14_run0_eq

def box27136_8_gram14 : Tree 12 := .close 2 0x75b375a3
private theorem box27136_8_gram14_checked : box27136_8_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram14_run (by decide +kernel)

private theorem box27136_8_gram15_run : box27136_8_gram13_right.bind (run row27136Orientation.signs 0 0x0) = box27136_8_gram13_right :=
  run_from_zero row27136Orientation.signs 0 box27136_8_gram13_right

private def box27136_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram13_right 0 0 4 7 (-44897307582731) false).map Grid.toRows)
private def box27136_8_gram15_left : Option (Grid 12) := box27136_8_gram15_leftRows.map Grid.ofRows
private theorem box27136_8_gram15_left_eq : splitChild? row27136Orientation.signs box27136_8_gram13_right 0 0 4 7 (-44897307582731) false = box27136_8_gram15_left := by decide +kernel

private def box27136_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram13_right 0 0 4 7 (-44897307582731) true).map Grid.toRows)
private def box27136_8_gram15_right : Option (Grid 12) := box27136_8_gram15_rightRows.map Grid.ofRows
private theorem box27136_8_gram15_right_eq : splitChild? row27136Orientation.signs box27136_8_gram13_right 0 0 4 7 (-44897307582731) true = box27136_8_gram15_right := by decide +kernel

private def box27136_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram15_left.bind (run row27136Orientation.signs 16 0xa073a341a041a1747143704373417041a1977143719371a4a1947194a9749374))).map Grid.toRows)
private def box27136_8_gram16_run0 : Option (Grid 12) := box27136_8_gram16_run0Rows.map Grid.ofRows
private theorem box27136_8_gram16_run0_eq : (box27136_8_gram15_left.bind (run row27136Orientation.signs 16 0xa073a341a041a1747143704373417041a1977143719371a4a1947194a9749374)) = box27136_8_gram16_run0 := by decide +kernel

private theorem box27136_8_gram16_run : box27136_8_gram15_left.bind (run row27136Orientation.signs 16 0xa073a341a041a1747143704373417041a1977143719371a4a1947194a9749374) = box27136_8_gram16_run0 :=
  box27136_8_gram16_run0_eq

def box27136_8_gram16 : Tree 12 := .close 16 0xa073a341a041a1747143704373417041a1977143719371a4a1947194a9749374
private theorem box27136_8_gram16_checked : box27136_8_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram16_run (by decide +kernel)

private def box27136_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram15_right.bind (run row27136Orientation.signs 32 0x709670949074906276329231734021306320321063b997b8b7a8b3986097927663946074b9a3b79376926492906270324271923142319321a87042302130321071a591746074804375416470213071a57541327071a5a094a874a17490748473714370438091704184937193ba53a394a9749374))).map Grid.toRows)
private def box27136_8_gram17_run0 : Option (Grid 12) := box27136_8_gram17_run0Rows.map Grid.ofRows
private theorem box27136_8_gram17_run0_eq : (box27136_8_gram15_right.bind (run row27136Orientation.signs 32 0x709670949074906276329231734021306320321063b997b8b7a8b3986097927663946074b9a3b79376926492906270324271923142319321a87042302130321071a591746074804375416470213071a57541327071a5a094a874a17490748473714370438091704184937193ba53a394a9749374)) = box27136_8_gram17_run0 := by decide +kernel

private def box27136_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram17_run0.bind (run row27136Orientation.signs 26 0x709670949074906276329231734021306320321063b997b8b7a8b3986097927663946074b9a3b793769264929062703242719231))).map Grid.toRows)
private def box27136_8_gram17_run32 : Option (Grid 12) := box27136_8_gram17_run32Rows.map Grid.ofRows
private theorem box27136_8_gram17_run32_eq : (box27136_8_gram17_run0.bind (run row27136Orientation.signs 26 0x709670949074906276329231734021306320321063b997b8b7a8b3986097927663946074b9a3b793769264929062703242719231)) = box27136_8_gram17_run32 := by decide +kernel

private theorem box27136_8_gram17_run : box27136_8_gram15_right.bind (run row27136Orientation.signs 58 0x709670949074906276329231734021306320321063b997b8b7a8b3986097927663946074b9a3b79376926492906270324271923142319321a87042302130321071a591746074804375416470213071a57541327071a5a094a874a17490748473714370438091704184937193ba53a394a9749374) = box27136_8_gram17_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0x709670949074906276329231734021306320321063b997b8b7a8b3986097927663946074b9a3b79376926492906270324271923142319321a87042302130321071a591746074804375416470213071a57541327071a5a094a874a17490748473714370438091704184937193ba53a394a9749374 box27136_8_gram17_run0_eq (box27136_8_gram17_run32_eq)

def box27136_8_gram17 : Tree 12 := .close 58 0x709670949074906276329231734021306320321063b997b8b7a8b3986097927663946074b9a3b79376926492906270324271923142319321a87042302130321071a591746074804375416470213071a57541327071a5a094a874a17490748473714370438091704184937193ba53a394a9749374
private theorem box27136_8_gram17_checked : box27136_8_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram17_run (by decide +kernel)

def box27136_8_gram15 : Tree 12 := .split 0 0x0 4 7 (-44897307582731) box27136_8_gram16 box27136_8_gram17
private theorem box27136_8_gram15_checked : box27136_8_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram15_run box27136_8_gram15_left_eq box27136_8_gram15_right_eq box27136_8_gram16_checked box27136_8_gram17_checked

def box27136_8_gram13 : Tree 12 := .split 0 0x0 3 7 (76456876357629) box27136_8_gram14 box27136_8_gram15
private theorem box27136_8_gram13_checked : box27136_8_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram13_run box27136_8_gram13_left_eq box27136_8_gram13_right_eq box27136_8_gram14_checked box27136_8_gram15_checked

def box27136_8_gram3 : Tree 12 := .split 4 0x73a575bab7a3b783 4 7 (-67563580767369) box27136_8_gram4 box27136_8_gram13
theorem box27136_8_gram3_checked : box27136_8_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram3_run box27136_8_gram3_left_eq box27136_8_gram3_right_eq box27136_8_gram4_checked box27136_8_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

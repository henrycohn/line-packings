module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box04.Bounds

/-! # Gram checks for row 12268 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_4_gram2_run : box12268_4_gram0_right.bind (run row12268Orientation.signs 0 0x0) = box12268_4_gram0_right :=
  run_from_zero row12268Orientation.signs 0 box12268_4_gram0_right

private def box12268_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram0_right 0 0 6 11 (-111770001300544) false).map Grid.toRows)
private def box12268_4_gram2_left : Option (Grid 12) := box12268_4_gram2_leftRows.map Grid.ofRows
private theorem box12268_4_gram2_left_eq : splitChild? row12268Orientation.signs box12268_4_gram0_right 0 0 6 11 (-111770001300544) false = box12268_4_gram2_left := by decide +kernel

private def box12268_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram0_right 0 0 6 11 (-111770001300544) true).map Grid.toRows)
private def box12268_4_gram2_right : Option (Grid 12) := box12268_4_gram2_rightRows.map Grid.ofRows
private theorem box12268_4_gram2_right_eq : splitChild? row12268Orientation.signs box12268_4_gram0_right 0 0 6 11 (-111770001300544) true = box12268_4_gram2_right := by decide +kernel

private def box12268_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386))).map Grid.toRows)
private def box12268_4_gram3_run0 : Option (Grid 12) := box12268_4_gram3_run0Rows.map Grid.ofRows
private theorem box12268_4_gram3_run0_eq : (box12268_4_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386)) = box12268_4_gram3_run0 := by decide +kernel

private theorem box12268_4_gram3_run : box12268_4_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386) = box12268_4_gram3_run0 :=
  box12268_4_gram3_run0_eq

private def box12268_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram3_run0 0 0 6 8 (-64837470614227) false).map Grid.toRows)
private def box12268_4_gram3_left : Option (Grid 12) := box12268_4_gram3_leftRows.map Grid.ofRows
private theorem box12268_4_gram3_left_eq : splitChild? row12268Orientation.signs box12268_4_gram3_run0 0 0 6 8 (-64837470614227) false = box12268_4_gram3_left := by decide +kernel

private def box12268_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram3_run0 0 0 6 8 (-64837470614227) true).map Grid.toRows)
private def box12268_4_gram3_right : Option (Grid 12) := box12268_4_gram3_rightRows.map Grid.ofRows
private theorem box12268_4_gram3_right_eq : splitChild? row12268Orientation.signs box12268_4_gram3_run0 0 0 6 8 (-64837470614227) true = box12268_4_gram3_right := by decide +kernel

private def box12268_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram3_left.bind (run row12268Orientation.signs 16 0x21a7a7b672b6a19491b2a982b682b132213072b932b8928682b5b28582b6b386))).map Grid.toRows)
private def box12268_4_gram4_run0 : Option (Grid 12) := box12268_4_gram4_run0Rows.map Grid.ofRows
private theorem box12268_4_gram4_run0_eq : (box12268_4_gram3_left.bind (run row12268Orientation.signs 16 0x21a7a7b672b6a19491b2a982b682b132213072b932b8928682b5b28582b6b386)) = box12268_4_gram4_run0 := by decide +kernel

private theorem box12268_4_gram4_run : box12268_4_gram3_left.bind (run row12268Orientation.signs 16 0x21a7a7b672b6a19491b2a982b682b132213072b932b8928682b5b28582b6b386) = box12268_4_gram4_run0 :=
  box12268_4_gram4_run0_eq

def box12268_4_gram4 : Tree 12 := .close 16 0x21a7a7b672b6a19491b2a982b682b132213072b932b8928682b5b28582b6b386
private theorem box12268_4_gram4_checked : box12268_4_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram4_run (by decide +kernel)

private theorem box12268_4_gram5_run : box12268_4_gram3_right.bind (run row12268Orientation.signs 0 0x0) = box12268_4_gram3_right :=
  run_from_zero row12268Orientation.signs 0 box12268_4_gram3_right

private def box12268_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram3_right 0 0 6 11 (-153209542762035) false).map Grid.toRows)
private def box12268_4_gram5_left : Option (Grid 12) := box12268_4_gram5_leftRows.map Grid.ofRows
private theorem box12268_4_gram5_left_eq : splitChild? row12268Orientation.signs box12268_4_gram3_right 0 0 6 11 (-153209542762035) false = box12268_4_gram5_left := by decide +kernel

private def box12268_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram3_right 0 0 6 11 (-153209542762035) true).map Grid.toRows)
private def box12268_4_gram5_right : Option (Grid 12) := box12268_4_gram5_rightRows.map Grid.ofRows
private theorem box12268_4_gram5_right_eq : splitChild? row12268Orientation.signs box12268_4_gram3_right 0 0 6 11 (-153209542762035) true = box12268_4_gram5_right := by decide +kernel

private def box12268_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12268_4_gram6_run0 : Option (Grid 12) := box12268_4_gram6_run0Rows.map Grid.ofRows
private theorem box12268_4_gram6_run0_eq : (box12268_4_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6)) = box12268_4_gram6_run0 := by decide +kernel

private theorem box12268_4_gram6_run : box12268_4_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6) = box12268_4_gram6_run0 :=
  box12268_4_gram6_run0_eq

def box12268_4_gram6 : Tree 12 := .close 3 0x82b5b28582b6
private theorem box12268_4_gram6_checked : box12268_4_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram6_run (by decide +kernel)

private def box12268_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram5_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6))).map Grid.toRows)
private def box12268_4_gram7_run0 : Option (Grid 12) := box12268_4_gram7_run0Rows.map Grid.ofRows
private theorem box12268_4_gram7_run0_eq : (box12268_4_gram5_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6)) = box12268_4_gram7_run0 := by decide +kernel

private theorem box12268_4_gram7_run : box12268_4_gram5_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6) = box12268_4_gram7_run0 :=
  box12268_4_gram7_run0_eq

private def box12268_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram7_run0 0 0 6 8 (-41371205271069) false).map Grid.toRows)
private def box12268_4_gram7_left : Option (Grid 12) := box12268_4_gram7_leftRows.map Grid.ofRows
private theorem box12268_4_gram7_left_eq : splitChild? row12268Orientation.signs box12268_4_gram7_run0 0 0 6 8 (-41371205271069) false = box12268_4_gram7_left := by decide +kernel

private def box12268_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram7_run0 0 0 6 8 (-41371205271069) true).map Grid.toRows)
private def box12268_4_gram7_right : Option (Grid 12) := box12268_4_gram7_rightRows.map Grid.ofRows
private theorem box12268_4_gram7_right_eq : splitChild? row12268Orientation.signs box12268_4_gram7_run0 0 0 6 8 (-41371205271069) true = box12268_4_gram7_right := by decide +kernel

private def box12268_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram7_left.bind (run row12268Orientation.signs 27 0xa17661a4a194a9b291b2b132a132613021303210328682b5b285b1a46082a13260322130a386a2869286328682b5b28563b782b6b386))).map Grid.toRows)
private def box12268_4_gram8_run0 : Option (Grid 12) := box12268_4_gram8_run0Rows.map Grid.ofRows
private theorem box12268_4_gram8_run0_eq : (box12268_4_gram7_left.bind (run row12268Orientation.signs 27 0xa17661a4a194a9b291b2b132a132613021303210328682b5b285b1a46082a13260322130a386a2869286328682b5b28563b782b6b386)) = box12268_4_gram8_run0 := by decide +kernel

private theorem box12268_4_gram8_run : box12268_4_gram7_left.bind (run row12268Orientation.signs 27 0xa17661a4a194a9b291b2b132a132613021303210328682b5b285b1a46082a13260322130a386a2869286328682b5b28563b782b6b386) = box12268_4_gram8_run0 :=
  box12268_4_gram8_run0_eq

def box12268_4_gram8 : Tree 12 := .close 27 0xa17661a4a194a9b291b2b132a132613021303210328682b5b285b1a46082a13260322130a386a2869286328682b5b28563b782b6b386
private theorem box12268_4_gram8_checked : box12268_4_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram8_run (by decide +kernel)

private def box12268_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram7_right.bind (run row12268Orientation.signs 1 0xb286))).map Grid.toRows)
private def box12268_4_gram9_run0 : Option (Grid 12) := box12268_4_gram9_run0Rows.map Grid.ofRows
private theorem box12268_4_gram9_run0_eq : (box12268_4_gram7_right.bind (run row12268Orientation.signs 1 0xb286)) = box12268_4_gram9_run0 := by decide +kernel

private theorem box12268_4_gram9_run : box12268_4_gram7_right.bind (run row12268Orientation.signs 1 0xb286) = box12268_4_gram9_run0 :=
  box12268_4_gram9_run0_eq

private def box12268_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram9_run0 0 0 6 11 (-132489772031290) false).map Grid.toRows)
private def box12268_4_gram9_left : Option (Grid 12) := box12268_4_gram9_leftRows.map Grid.ofRows
private theorem box12268_4_gram9_left_eq : splitChild? row12268Orientation.signs box12268_4_gram9_run0 0 0 6 11 (-132489772031290) false = box12268_4_gram9_left := by decide +kernel

private def box12268_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram9_run0 0 0 6 11 (-132489772031290) true).map Grid.toRows)
private def box12268_4_gram9_right : Option (Grid 12) := box12268_4_gram9_rightRows.map Grid.ofRows
private theorem box12268_4_gram9_right_eq : splitChild? row12268Orientation.signs box12268_4_gram9_run0 0 0 6 11 (-132489772031290) true = box12268_4_gram9_right := by decide +kernel

private def box12268_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram9_left.bind (run row12268Orientation.signs 22 0xa17661a4618381a2a142a13221304296a386a286328682b5b285617364ba64b963b7a7b692b682b6b38682b5))).map Grid.toRows)
private def box12268_4_gram10_run0 : Option (Grid 12) := box12268_4_gram10_run0Rows.map Grid.ofRows
private theorem box12268_4_gram10_run0_eq : (box12268_4_gram9_left.bind (run row12268Orientation.signs 22 0xa17661a4618381a2a142a13221304296a386a286328682b5b285617364ba64b963b7a7b692b682b6b38682b5)) = box12268_4_gram10_run0 := by decide +kernel

private theorem box12268_4_gram10_run : box12268_4_gram9_left.bind (run row12268Orientation.signs 22 0xa17661a4618381a2a142a13221304296a386a286328682b5b285617364ba64b963b7a7b692b682b6b38682b5) = box12268_4_gram10_run0 :=
  box12268_4_gram10_run0_eq

def box12268_4_gram10 : Tree 12 := .close 22 0xa17661a4618381a2a142a13221304296a386a286328682b5b285617364ba64b963b7a7b692b682b6b38682b5
private theorem box12268_4_gram10_checked : box12268_4_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram10_run (by decide +kernel)

private def box12268_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram9_right.bind (run row12268Orientation.signs 14 0x4031437554ba549774a6a586958665b853b8a9b7a8b6a7b672b6b386))).map Grid.toRows)
private def box12268_4_gram11_run0 : Option (Grid 12) := box12268_4_gram11_run0Rows.map Grid.ofRows
private theorem box12268_4_gram11_run0_eq : (box12268_4_gram9_right.bind (run row12268Orientation.signs 14 0x4031437554ba549774a6a586958665b853b8a9b7a8b6a7b672b6b386)) = box12268_4_gram11_run0 := by decide +kernel

private theorem box12268_4_gram11_run : box12268_4_gram9_right.bind (run row12268Orientation.signs 14 0x4031437554ba549774a6a586958665b853b8a9b7a8b6a7b672b6b386) = box12268_4_gram11_run0 :=
  box12268_4_gram11_run0_eq

private def box12268_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram11_run0 0 0 6 8 (-29638072599490) false).map Grid.toRows)
private def box12268_4_gram11_left : Option (Grid 12) := box12268_4_gram11_leftRows.map Grid.ofRows
private theorem box12268_4_gram11_left_eq : splitChild? row12268Orientation.signs box12268_4_gram11_run0 0 0 6 8 (-29638072599490) false = box12268_4_gram11_left := by decide +kernel

private def box12268_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram11_run0 0 0 6 8 (-29638072599490) true).map Grid.toRows)
private def box12268_4_gram11_right : Option (Grid 12) := box12268_4_gram11_rightRows.map Grid.ofRows
private theorem box12268_4_gram11_right_eq : splitChild? row12268Orientation.signs box12268_4_gram11_run0 0 0 6 8 (-29638072599490) true = box12268_4_gram11_right := by decide +kernel

private def box12268_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram11_left.bind (run row12268Orientation.signs 32 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a13240312130431054ba75b8a3b763b787a6a5869586b386a386328682b5b285437582654031431054ba75b865b853b863b75497a8b687b682b687a6a5869586b386))).map Grid.toRows)
private def box12268_4_gram12_run0 : Option (Grid 12) := box12268_4_gram12_run0Rows.map Grid.ofRows
private theorem box12268_4_gram12_run0_eq : (box12268_4_gram11_left.bind (run row12268Orientation.signs 32 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a13240312130431054ba75b8a3b763b787a6a5869586b386a386328682b5b285437582654031431054ba75b865b853b863b75497a8b687b682b687a6a5869586b386)) = box12268_4_gram12_run0 := by decide +kernel

private def box12268_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram12_run0.bind (run row12268Orientation.signs 32 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a132))).map Grid.toRows)
private def box12268_4_gram12_run32 : Option (Grid 12) := box12268_4_gram12_run32Rows.map Grid.ofRows
private theorem box12268_4_gram12_run32_eq : (box12268_4_gram12_run0.bind (run row12268Orientation.signs 32 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a132)) = box12268_4_gram12_run32 := by decide +kernel

private def box12268_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram12_run32.bind (run row12268Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12268_4_gram12_run64 : Option (Grid 12) := box12268_4_gram12_run64Rows.map Grid.ofRows
private theorem box12268_4_gram12_run64_eq : (box12268_4_gram12_run32.bind (run row12268Orientation.signs 1 0x8632)) = box12268_4_gram12_run64 := by decide +kernel

private theorem box12268_4_gram12_run : box12268_4_gram11_left.bind (run row12268Orientation.signs 65 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a13240312130431054ba75b8a3b763b787a6a5869586b386a386328682b5b285437582654031431054ba75b865b853b863b75497a8b687b682b687a6a5869586b386) = box12268_4_gram12_run64 :=
  run_from_eq row12268Orientation.signs 32 33 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a13240312130431054ba75b8a3b763b787a6a5869586b386a386328682b5b285437582654031431054ba75b865b853b863b75497a8b687b682b687a6a5869586b386 box12268_4_gram12_run0_eq (run_from_eq row12268Orientation.signs 32 1 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a132 box12268_4_gram12_run32_eq (box12268_4_gram12_run64_eq))

def box12268_4_gram12 : Tree 12 := .close 65 0x86328291927172612130321081b972a8619881b7b1972196328682b5b285b1946194917461737453213043103210549753869286328682b5b285437591a48173a13240312130431054ba75b8a3b763b787a6a5869586b386a386328682b5b285437582654031431054ba75b865b853b863b75497a8b687b682b687a6a5869586b386
private theorem box12268_4_gram12_checked : box12268_4_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram12_run (by decide +kernel)

private def box12268_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram11_right.bind (run row12268Orientation.signs 32 0xa09490b2b0a2a0429041403142a04310b086a0869086a076437591a4b06374536082b052a13240312130431054ba63b75497a986a5869586a3865386b286a286328650864375826560524031431065b853b854985497a8b684a6849642969586b3869286508640314310))).map Grid.toRows)
private def box12268_4_gram13_run0 : Option (Grid 12) := box12268_4_gram13_run0Rows.map Grid.ofRows
private theorem box12268_4_gram13_run0_eq : (box12268_4_gram11_right.bind (run row12268Orientation.signs 32 0xa09490b2b0a2a0429041403142a04310b086a0869086a076437591a4b06374536082b052a13240312130431054ba63b75497a986a5869586a3865386b286a286328650864375826560524031431065b853b854985497a8b684a6849642969586b3869286508640314310)) = box12268_4_gram13_run0 := by decide +kernel

private def box12268_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram13_run0.bind (run row12268Orientation.signs 21 0xa09490b2b0a2a0429041403142a04310b086a0869086a076437591a4b06374536082b052a13240312130))).map Grid.toRows)
private def box12268_4_gram13_run32 : Option (Grid 12) := box12268_4_gram13_run32Rows.map Grid.ofRows
private theorem box12268_4_gram13_run32_eq : (box12268_4_gram13_run0.bind (run row12268Orientation.signs 21 0xa09490b2b0a2a0429041403142a04310b086a0869086a076437591a4b06374536082b052a13240312130)) = box12268_4_gram13_run32 := by decide +kernel

private theorem box12268_4_gram13_run : box12268_4_gram11_right.bind (run row12268Orientation.signs 53 0xa09490b2b0a2a0429041403142a04310b086a0869086a076437591a4b06374536082b052a13240312130431054ba63b75497a986a5869586a3865386b286a286328650864375826560524031431065b853b854985497a8b684a6849642969586b3869286508640314310) = box12268_4_gram13_run32 :=
  run_from_eq row12268Orientation.signs 32 21 0xa09490b2b0a2a0429041403142a04310b086a0869086a076437591a4b06374536082b052a13240312130431054ba63b75497a986a5869586a3865386b286a286328650864375826560524031431065b853b854985497a8b684a6849642969586b3869286508640314310 box12268_4_gram13_run0_eq (box12268_4_gram13_run32_eq)

def box12268_4_gram13 : Tree 12 := .close 53 0xa09490b2b0a2a0429041403142a04310b086a0869086a076437591a4b06374536082b052a13240312130431054ba63b75497a986a5869586a3865386b286a286328650864375826560524031431065b853b854985497a8b684a6849642969586b3869286508640314310
private theorem box12268_4_gram13_checked : box12268_4_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram13_run (by decide +kernel)

def box12268_4_gram11 : Tree 12 := .split 14 0x4031437554ba549774a6a586958665b853b8a9b7a8b6a7b672b6b386 6 8 (-29638072599490) box12268_4_gram12 box12268_4_gram13
private theorem box12268_4_gram11_checked : box12268_4_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram11_run box12268_4_gram11_left_eq box12268_4_gram11_right_eq box12268_4_gram12_checked box12268_4_gram13_checked

def box12268_4_gram9 : Tree 12 := .split 1 0xb286 6 11 (-132489772031290) box12268_4_gram10 box12268_4_gram11
private theorem box12268_4_gram9_checked : box12268_4_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram9_run box12268_4_gram9_left_eq box12268_4_gram9_right_eq box12268_4_gram10_checked box12268_4_gram11_checked

def box12268_4_gram7 : Tree 12 := .split 3 0xa3b763b7a7b6 6 8 (-41371205271069) box12268_4_gram8 box12268_4_gram9
private theorem box12268_4_gram7_checked : box12268_4_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram7_run box12268_4_gram7_left_eq box12268_4_gram7_right_eq box12268_4_gram8_checked box12268_4_gram9_checked

def box12268_4_gram5 : Tree 12 := .split 0 0x0 6 11 (-153209542762035) box12268_4_gram6 box12268_4_gram7
private theorem box12268_4_gram5_checked : box12268_4_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram5_run box12268_4_gram5_left_eq box12268_4_gram5_right_eq box12268_4_gram6_checked box12268_4_gram7_checked

def box12268_4_gram3 : Tree 12 := .split 3 0x64ba64b9b386 6 8 (-64837470614227) box12268_4_gram4 box12268_4_gram5
private theorem box12268_4_gram3_checked : box12268_4_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram3_run box12268_4_gram3_left_eq box12268_4_gram3_right_eq box12268_4_gram4_checked box12268_4_gram5_checked

private theorem box12268_4_gram14_run : box12268_4_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_4_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_4_gram2_right

private def box12268_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram2_right 0 0 6 8 (-64837470614227) false).map Grid.toRows)
private def box12268_4_gram14_left : Option (Grid 12) := box12268_4_gram14_leftRows.map Grid.ofRows
private theorem box12268_4_gram14_left_eq : splitChild? row12268Orientation.signs box12268_4_gram2_right 0 0 6 8 (-64837470614227) false = box12268_4_gram14_left := by decide +kernel

private def box12268_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram2_right 0 0 6 8 (-64837470614227) true).map Grid.toRows)
private def box12268_4_gram14_right : Option (Grid 12) := box12268_4_gram14_rightRows.map Grid.ofRows
private theorem box12268_4_gram14_right_eq : splitChild? row12268Orientation.signs box12268_4_gram2_right 0 0 6 8 (-64837470614227) true = box12268_4_gram14_right := by decide +kernel

private theorem box12268_4_gram15_run : box12268_4_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_4_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_4_gram14_left

private def box12268_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram14_left 0 0 6 11 (-64837470614227) false).map Grid.toRows)
private def box12268_4_gram15_left : Option (Grid 12) := box12268_4_gram15_leftRows.map Grid.ofRows
private theorem box12268_4_gram15_left_eq : splitChild? row12268Orientation.signs box12268_4_gram14_left 0 0 6 11 (-64837470614227) false = box12268_4_gram15_left := by decide +kernel

private def box12268_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram14_left 0 0 6 11 (-64837470614227) true).map Grid.toRows)
private def box12268_4_gram15_right : Option (Grid 12) := box12268_4_gram15_rightRows.map Grid.ofRows
private theorem box12268_4_gram15_right_eq : splitChild? row12268Orientation.signs box12268_4_gram14_left 0 0 6 11 (-64837470614227) true = box12268_4_gram15_right := by decide +kernel

private def box12268_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12268_4_gram16_run0 : Option (Grid 12) := box12268_4_gram16_run0Rows.map Grid.ofRows
private theorem box12268_4_gram16_run0_eq : (box12268_4_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386)) = box12268_4_gram16_run0 := by decide +kernel

private theorem box12268_4_gram16_run : box12268_4_gram15_left.bind (run row12268Orientation.signs 2 0xa7b6b386) = box12268_4_gram16_run0 :=
  box12268_4_gram16_run0_eq

private def box12268_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram16_run0 0 0 6 8 (-88303735957386) false).map Grid.toRows)
private def box12268_4_gram16_left : Option (Grid 12) := box12268_4_gram16_leftRows.map Grid.ofRows
private theorem box12268_4_gram16_left_eq : splitChild? row12268Orientation.signs box12268_4_gram16_run0 0 0 6 8 (-88303735957386) false = box12268_4_gram16_left := by decide +kernel

private def box12268_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram16_run0 0 0 6 8 (-88303735957386) true).map Grid.toRows)
private def box12268_4_gram16_right : Option (Grid 12) := box12268_4_gram16_rightRows.map Grid.ofRows
private theorem box12268_4_gram16_right_eq : splitChild? row12268Orientation.signs box12268_4_gram16_run0 0 0 6 8 (-88303735957386) true = box12268_4_gram16_right := by decide +kernel

private def box12268_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram16_left.bind (run row12268Orientation.signs 16 0x32a8928682b5b28582b5b28582b5b285b183817364a8a3b782b687a6b386a386))).map Grid.toRows)
private def box12268_4_gram17_run0 : Option (Grid 12) := box12268_4_gram17_run0Rows.map Grid.ofRows
private theorem box12268_4_gram17_run0_eq : (box12268_4_gram16_left.bind (run row12268Orientation.signs 16 0x32a8928682b5b28582b5b28582b5b285b183817364a8a3b782b687a6b386a386)) = box12268_4_gram17_run0 := by decide +kernel

private theorem box12268_4_gram17_run : box12268_4_gram16_left.bind (run row12268Orientation.signs 16 0x32a8928682b5b28582b5b28582b5b285b183817364a8a3b782b687a6b386a386) = box12268_4_gram17_run0 :=
  box12268_4_gram17_run0_eq

private def box12268_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram17_run0 0 0 6 11 (-88303735957386) false).map Grid.toRows)
private def box12268_4_gram17_left : Option (Grid 12) := box12268_4_gram17_leftRows.map Grid.ofRows
private theorem box12268_4_gram17_left_eq : splitChild? row12268Orientation.signs box12268_4_gram17_run0 0 0 6 11 (-88303735957386) false = box12268_4_gram17_left := by decide +kernel

private def box12268_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram17_run0 0 0 6 11 (-88303735957386) true).map Grid.toRows)
private def box12268_4_gram17_right : Option (Grid 12) := box12268_4_gram17_rightRows.map Grid.ofRows
private theorem box12268_4_gram17_right_eq : splitChild? row12268Orientation.signs box12268_4_gram17_run0 0 0 6 11 (-88303735957386) true = box12268_4_gram17_right := by decide +kernel

private def box12268_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram17_left.bind (run row12268Orientation.signs 16 0xa17661a4a1946173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386))).map Grid.toRows)
private def box12268_4_gram18_run0 : Option (Grid 12) := box12268_4_gram18_run0Rows.map Grid.ofRows
private theorem box12268_4_gram18_run0_eq : (box12268_4_gram17_left.bind (run row12268Orientation.signs 16 0xa17661a4a1946173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386)) = box12268_4_gram18_run0 := by decide +kernel

private theorem box12268_4_gram18_run : box12268_4_gram17_left.bind (run row12268Orientation.signs 16 0xa17661a4a1946173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386) = box12268_4_gram18_run0 :=
  box12268_4_gram18_run0_eq

def box12268_4_gram18 : Tree 12 := .close 16 0xa17661a4a1946173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386
private theorem box12268_4_gram18_checked : box12268_4_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram18_run (by decide +kernel)

private def box12268_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram17_right.bind (run row12268Orientation.signs 32 0xa3212130321032b82197729682b5b28591a4a19491b2a1322130321032b8a9b697a6a986928682b5b285b18381732130321032a8a9b7a3b7a7b687b692b682b672b62130))).map Grid.toRows)
private def box12268_4_gram19_run0 : Option (Grid 12) := box12268_4_gram19_run0Rows.map Grid.ofRows
private theorem box12268_4_gram19_run0_eq : (box12268_4_gram17_right.bind (run row12268Orientation.signs 32 0xa3212130321032b82197729682b5b28591a4a19491b2a1322130321032b8a9b697a6a986928682b5b285b18381732130321032a8a9b7a3b7a7b687b692b682b672b62130)) = box12268_4_gram19_run0 := by decide +kernel

private def box12268_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram19_run0.bind (run row12268Orientation.signs 2 0xa3212130))).map Grid.toRows)
private def box12268_4_gram19_run32 : Option (Grid 12) := box12268_4_gram19_run32Rows.map Grid.ofRows
private theorem box12268_4_gram19_run32_eq : (box12268_4_gram19_run0.bind (run row12268Orientation.signs 2 0xa3212130)) = box12268_4_gram19_run32 := by decide +kernel

private theorem box12268_4_gram19_run : box12268_4_gram17_right.bind (run row12268Orientation.signs 34 0xa3212130321032b82197729682b5b28591a4a19491b2a1322130321032b8a9b697a6a986928682b5b285b18381732130321032a8a9b7a3b7a7b687b692b682b672b62130) = box12268_4_gram19_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0xa3212130321032b82197729682b5b28591a4a19491b2a1322130321032b8a9b697a6a986928682b5b285b18381732130321032a8a9b7a3b7a7b687b692b682b672b62130 box12268_4_gram19_run0_eq (box12268_4_gram19_run32_eq)

def box12268_4_gram19 : Tree 12 := .close 34 0xa3212130321032b82197729682b5b28591a4a19491b2a1322130321032b8a9b697a6a986928682b5b285b18381732130321032a8a9b7a3b7a7b687b692b682b672b62130
private theorem box12268_4_gram19_checked : box12268_4_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram19_run (by decide +kernel)

def box12268_4_gram17 : Tree 12 := .split 16 0x32a8928682b5b28582b5b28582b5b285b183817364a8a3b782b687a6b386a386 6 11 (-88303735957386) box12268_4_gram18 box12268_4_gram19
private theorem box12268_4_gram17_checked : box12268_4_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram17_run box12268_4_gram17_left_eq box12268_4_gram17_right_eq box12268_4_gram18_checked box12268_4_gram19_checked

private def box12268_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram16_right.bind (run row12268Orientation.signs 1 0xa386))).map Grid.toRows)
private def box12268_4_gram20_run0 : Option (Grid 12) := box12268_4_gram20_run0Rows.map Grid.ofRows
private theorem box12268_4_gram20_run0_eq : (box12268_4_gram16_right.bind (run row12268Orientation.signs 1 0xa386)) = box12268_4_gram20_run0 := by decide +kernel

private theorem box12268_4_gram20_run : box12268_4_gram16_right.bind (run row12268Orientation.signs 1 0xa386) = box12268_4_gram20_run0 :=
  box12268_4_gram20_run0_eq

private def box12268_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram20_run0 0 0 6 11 (-88303735957386) false).map Grid.toRows)
private def box12268_4_gram20_left : Option (Grid 12) := box12268_4_gram20_leftRows.map Grid.ofRows
private theorem box12268_4_gram20_left_eq : splitChild? row12268Orientation.signs box12268_4_gram20_run0 0 0 6 11 (-88303735957386) false = box12268_4_gram20_left := by decide +kernel

private def box12268_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram20_run0 0 0 6 11 (-88303735957386) true).map Grid.toRows)
private def box12268_4_gram20_right : Option (Grid 12) := box12268_4_gram20_rightRows.map Grid.ofRows
private theorem box12268_4_gram20_right_eq : splitChild? row12268Orientation.signs box12268_4_gram20_run0 0 0 6 11 (-88303735957386) true = box12268_4_gram20_right := by decide +kernel

private def box12268_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram20_left.bind (run row12268Orientation.signs 32 0xa19491b2b1a2b132a132a321213032102197928682b5b28591a4a194a9b291b2a1322130321072b99286328682b5b285b1a4a13221303210328682b5b285b18381732130328682b5b285a3b763b7a7b687b692b682b672b6b386))).map Grid.toRows)
private def box12268_4_gram21_run0 : Option (Grid 12) := box12268_4_gram21_run0Rows.map Grid.ofRows
private theorem box12268_4_gram21_run0_eq : (box12268_4_gram20_left.bind (run row12268Orientation.signs 32 0xa19491b2b1a2b132a132a321213032102197928682b5b28591a4a194a9b291b2a1322130321072b99286328682b5b285b1a4a13221303210328682b5b285b18381732130328682b5b285a3b763b7a7b687b692b682b672b6b386)) = box12268_4_gram21_run0 := by decide +kernel

private def box12268_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram21_run0.bind (run row12268Orientation.signs 13 0xa19491b2b1a2b132a132a321213032102197928682b5b28591a4))).map Grid.toRows)
private def box12268_4_gram21_run32 : Option (Grid 12) := box12268_4_gram21_run32Rows.map Grid.ofRows
private theorem box12268_4_gram21_run32_eq : (box12268_4_gram21_run0.bind (run row12268Orientation.signs 13 0xa19491b2b1a2b132a132a321213032102197928682b5b28591a4)) = box12268_4_gram21_run32 := by decide +kernel

private theorem box12268_4_gram21_run : box12268_4_gram20_left.bind (run row12268Orientation.signs 45 0xa19491b2b1a2b132a132a321213032102197928682b5b28591a4a194a9b291b2a1322130321072b99286328682b5b285b1a4a13221303210328682b5b285b18381732130328682b5b285a3b763b7a7b687b692b682b672b6b386) = box12268_4_gram21_run32 :=
  run_from_eq row12268Orientation.signs 32 13 0xa19491b2b1a2b132a132a321213032102197928682b5b28591a4a194a9b291b2a1322130321072b99286328682b5b285b1a4a13221303210328682b5b285b18381732130328682b5b285a3b763b7a7b687b692b682b672b6b386 box12268_4_gram21_run0_eq (box12268_4_gram21_run32_eq)

def box12268_4_gram21 : Tree 12 := .close 45 0xa19491b2b1a2b132a132a321213032102197928682b5b28591a4a194a9b291b2a1322130321072b99286328682b5b285b1a4a13221303210328682b5b285b18381732130328682b5b285a3b763b7a7b687b692b682b672b6b386
private theorem box12268_4_gram21_checked : box12268_4_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram21_run (by decide +kernel)

private def box12268_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram20_right.bind (run row12268Orientation.signs 5 0xa9b7a3b7a8b6a7b672b6))).map Grid.toRows)
private def box12268_4_gram22_run0 : Option (Grid 12) := box12268_4_gram22_run0Rows.map Grid.ofRows
private theorem box12268_4_gram22_run0_eq : (box12268_4_gram20_right.bind (run row12268Orientation.signs 5 0xa9b7a3b7a8b6a7b672b6)) = box12268_4_gram22_run0 := by decide +kernel

private theorem box12268_4_gram22_run : box12268_4_gram20_right.bind (run row12268Orientation.signs 5 0xa9b7a3b7a8b6a7b672b6) = box12268_4_gram22_run0 :=
  box12268_4_gram22_run0_eq

private def box12268_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram22_run0 0 0 6 8 (-76570603285807) false).map Grid.toRows)
private def box12268_4_gram22_left : Option (Grid 12) := box12268_4_gram22_leftRows.map Grid.ofRows
private theorem box12268_4_gram22_left_eq : splitChild? row12268Orientation.signs box12268_4_gram22_run0 0 0 6 8 (-76570603285807) false = box12268_4_gram22_left := by decide +kernel

private def box12268_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram22_run0 0 0 6 8 (-76570603285807) true).map Grid.toRows)
private def box12268_4_gram22_right : Option (Grid 12) := box12268_4_gram22_rightRows.map Grid.ofRows
private theorem box12268_4_gram22_right_eq : splitChild? row12268Orientation.signs box12268_4_gram22_run0 0 0 6 8 (-76570603285807) true = box12268_4_gram22_right := by decide +kernel

private def box12268_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram22_left.bind (run row12268Orientation.signs 16 0x97212130321032a8219772969286826591a465b8a9b6a8b697a6b986a986a386))).map Grid.toRows)
private def box12268_4_gram23_run0 : Option (Grid 12) := box12268_4_gram23_run0Rows.map Grid.ofRows
private theorem box12268_4_gram23_run0_eq : (box12268_4_gram22_left.bind (run row12268Orientation.signs 16 0x97212130321032a8219772969286826591a465b8a9b6a8b697a6b986a986a386)) = box12268_4_gram23_run0 := by decide +kernel

private theorem box12268_4_gram23_run : box12268_4_gram22_left.bind (run row12268Orientation.signs 16 0x97212130321032a8219772969286826591a465b8a9b6a8b697a6b986a986a386) = box12268_4_gram23_run0 :=
  box12268_4_gram23_run0_eq

def box12268_4_gram23 : Tree 12 := .close 16 0x97212130321032a8219772969286826591a465b8a9b6a8b697a6b986a986a386
private theorem box12268_4_gram23_checked : box12268_4_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram23_run (by decide +kernel)

private def box12268_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram22_right.bind (run row12268Orientation.signs 12 0x312032a8219772969286826591a465b8a8b697a6a986a386))).map Grid.toRows)
private def box12268_4_gram24_run0 : Option (Grid 12) := box12268_4_gram24_run0Rows.map Grid.ofRows
private theorem box12268_4_gram24_run0_eq : (box12268_4_gram22_right.bind (run row12268Orientation.signs 12 0x312032a8219772969286826591a465b8a8b697a6a986a386)) = box12268_4_gram24_run0 := by decide +kernel

private theorem box12268_4_gram24_run : box12268_4_gram22_right.bind (run row12268Orientation.signs 12 0x312032a8219772969286826591a465b8a8b697a6a986a386) = box12268_4_gram24_run0 :=
  box12268_4_gram24_run0_eq

def box12268_4_gram24 : Tree 12 := .close 12 0x312032a8219772969286826591a465b8a8b697a6a986a386
private theorem box12268_4_gram24_checked : box12268_4_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram24_run (by decide +kernel)

def box12268_4_gram22 : Tree 12 := .split 5 0xa9b7a3b7a8b6a7b672b6 6 8 (-76570603285807) box12268_4_gram23 box12268_4_gram24
private theorem box12268_4_gram22_checked : box12268_4_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram22_run box12268_4_gram22_left_eq box12268_4_gram22_right_eq box12268_4_gram23_checked box12268_4_gram24_checked

def box12268_4_gram20 : Tree 12 := .split 1 0xa386 6 11 (-88303735957386) box12268_4_gram21 box12268_4_gram22
private theorem box12268_4_gram20_checked : box12268_4_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram20_run box12268_4_gram20_left_eq box12268_4_gram20_right_eq box12268_4_gram21_checked box12268_4_gram22_checked

def box12268_4_gram16 : Tree 12 := .split 2 0xa7b6b386 6 8 (-88303735957386) box12268_4_gram17 box12268_4_gram20
private theorem box12268_4_gram16_checked : box12268_4_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram16_run box12268_4_gram16_left_eq box12268_4_gram16_right_eq box12268_4_gram17_checked box12268_4_gram20_checked

private def box12268_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram15_right.bind (run row12268Orientation.signs 32 0x219792b672b67296928682b5b28591a482a321303210a197219791a4a197a9b691a4a1838173a3b7b6a7a7b687b672b697a6b3869286b6a7a9b6a8b6a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_4_gram25_run0 : Option (Grid 12) := box12268_4_gram25_run0Rows.map Grid.ofRows
private theorem box12268_4_gram25_run0_eq : (box12268_4_gram15_right.bind (run row12268Orientation.signs 32 0x219792b672b67296928682b5b28591a482a321303210a197219791a4a197a9b691a4a1838173a3b7b6a7a7b687b672b697a6b3869286b6a7a9b6a8b6a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6)) = box12268_4_gram25_run0 := by decide +kernel

private def box12268_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram25_run0.bind (run row12268Orientation.signs 6 0x219792b672b67296928682b5))).map Grid.toRows)
private def box12268_4_gram25_run32 : Option (Grid 12) := box12268_4_gram25_run32Rows.map Grid.ofRows
private theorem box12268_4_gram25_run32_eq : (box12268_4_gram25_run0.bind (run row12268Orientation.signs 6 0x219792b672b67296928682b5)) = box12268_4_gram25_run32 := by decide +kernel

private theorem box12268_4_gram25_run : box12268_4_gram15_right.bind (run row12268Orientation.signs 38 0x219792b672b67296928682b5b28591a482a321303210a197219791a4a197a9b691a4a1838173a3b7b6a7a7b687b672b697a6b3869286b6a7a9b6a8b6a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6) = box12268_4_gram25_run32 :=
  run_from_eq row12268Orientation.signs 32 6 0x219792b672b67296928682b5b28591a482a321303210a197219791a4a197a9b691a4a1838173a3b7b6a7a7b687b672b697a6b3869286b6a7a9b6a8b6a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6 box12268_4_gram25_run0_eq (box12268_4_gram25_run32_eq)

def box12268_4_gram25 : Tree 12 := .close 38 0x219792b672b67296928682b5b28591a482a321303210a197219791a4a197a9b691a4a1838173a3b7b6a7a7b687b672b697a6b3869286b6a7a9b6a8b6a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6
private theorem box12268_4_gram25_checked : box12268_4_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram25_run (by decide +kernel)

def box12268_4_gram15 : Tree 12 := .split 0 0x0 6 11 (-64837470614227) box12268_4_gram16 box12268_4_gram25
private theorem box12268_4_gram15_checked : box12268_4_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram15_run box12268_4_gram15_left_eq box12268_4_gram15_right_eq box12268_4_gram16_checked box12268_4_gram25_checked

private theorem box12268_4_gram26_run : box12268_4_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_4_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_4_gram14_right

private def box12268_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram14_right 0 0 6 11 (-64837470614227) false).map Grid.toRows)
private def box12268_4_gram26_left : Option (Grid 12) := box12268_4_gram26_leftRows.map Grid.ofRows
private theorem box12268_4_gram26_left_eq : splitChild? row12268Orientation.signs box12268_4_gram14_right 0 0 6 11 (-64837470614227) false = box12268_4_gram26_left := by decide +kernel

private def box12268_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram14_right 0 0 6 11 (-64837470614227) true).map Grid.toRows)
private def box12268_4_gram26_right : Option (Grid 12) := box12268_4_gram26_rightRows.map Grid.ofRows
private theorem box12268_4_gram26_right_eq : splitChild? row12268Orientation.signs box12268_4_gram14_right 0 0 6 11 (-64837470614227) true = box12268_4_gram26_right := by decide +kernel

private def box12268_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram26_left.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_4_gram27_run0 : Option (Grid 12) := box12268_4_gram27_run0Rows.map Grid.ofRows
private theorem box12268_4_gram27_run0_eq : (box12268_4_gram26_left.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_4_gram27_run0 := by decide +kernel

private theorem box12268_4_gram27_run : box12268_4_gram26_left.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_4_gram27_run0 :=
  box12268_4_gram27_run0_eq

private def box12268_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram27_run0 0 0 6 8 (-41371205271069) false).map Grid.toRows)
private def box12268_4_gram27_left : Option (Grid 12) := box12268_4_gram27_leftRows.map Grid.ofRows
private theorem box12268_4_gram27_left_eq : splitChild? row12268Orientation.signs box12268_4_gram27_run0 0 0 6 8 (-41371205271069) false = box12268_4_gram27_left := by decide +kernel

private def box12268_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram27_run0 0 0 6 8 (-41371205271069) true).map Grid.toRows)
private def box12268_4_gram27_right : Option (Grid 12) := box12268_4_gram27_rightRows.map Grid.ofRows
private theorem box12268_4_gram27_right_eq : splitChild? row12268Orientation.signs box12268_4_gram27_run0 0 0 6 8 (-41371205271069) true = box12268_4_gram27_right := by decide +kernel

private def box12268_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram27_left.bind (run row12268Orientation.signs 2 0x87a6b386))).map Grid.toRows)
private def box12268_4_gram28_run0 : Option (Grid 12) := box12268_4_gram28_run0Rows.map Grid.ofRows
private theorem box12268_4_gram28_run0_eq : (box12268_4_gram27_left.bind (run row12268Orientation.signs 2 0x87a6b386)) = box12268_4_gram28_run0 := by decide +kernel

private theorem box12268_4_gram28_run : box12268_4_gram27_left.bind (run row12268Orientation.signs 2 0x87a6b386) = box12268_4_gram28_run0 :=
  box12268_4_gram28_run0_eq

private def box12268_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram28_run0 0 0 6 11 (-88303735957386) false).map Grid.toRows)
private def box12268_4_gram28_left : Option (Grid 12) := box12268_4_gram28_leftRows.map Grid.ofRows
private theorem box12268_4_gram28_left_eq : splitChild? row12268Orientation.signs box12268_4_gram28_run0 0 0 6 11 (-88303735957386) false = box12268_4_gram28_left := by decide +kernel

private def box12268_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram28_run0 0 0 6 11 (-88303735957386) true).map Grid.toRows)
private def box12268_4_gram28_right : Option (Grid 12) := box12268_4_gram28_rightRows.map Grid.ofRows
private theorem box12268_4_gram28_right_eq : splitChild? row12268Orientation.signs box12268_4_gram28_run0 0 0 6 11 (-88303735957386) true = box12268_4_gram28_right := by decide +kernel

private def box12268_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram28_left.bind (run row12268Orientation.signs 5 0xa9b763b7a7b6b986b386))).map Grid.toRows)
private def box12268_4_gram29_run0 : Option (Grid 12) := box12268_4_gram29_run0Rows.map Grid.ofRows
private theorem box12268_4_gram29_run0_eq : (box12268_4_gram28_left.bind (run row12268Orientation.signs 5 0xa9b763b7a7b6b986b386)) = box12268_4_gram29_run0 := by decide +kernel

private theorem box12268_4_gram29_run : box12268_4_gram28_left.bind (run row12268Orientation.signs 5 0xa9b763b7a7b6b986b386) = box12268_4_gram29_run0 :=
  box12268_4_gram29_run0_eq

private def box12268_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram29_run0 0 0 6 8 (-53104337942648) false).map Grid.toRows)
private def box12268_4_gram29_left : Option (Grid 12) := box12268_4_gram29_leftRows.map Grid.ofRows
private theorem box12268_4_gram29_left_eq : splitChild? row12268Orientation.signs box12268_4_gram29_run0 0 0 6 8 (-53104337942648) false = box12268_4_gram29_left := by decide +kernel

private def box12268_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram29_run0 0 0 6 8 (-53104337942648) true).map Grid.toRows)
private def box12268_4_gram29_right : Option (Grid 12) := box12268_4_gram29_rightRows.map Grid.ofRows
private theorem box12268_4_gram29_right_eq : splitChild? row12268Orientation.signs box12268_4_gram29_run0 0 0 6 8 (-53104337942648) true = box12268_4_gram29_right := by decide +kernel

private def box12268_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram29_left.bind (run row12268Orientation.signs 31 0x972172302130321021b9b197729691a4a194b1838173a1322130a3b797a687a6b296a986b386a28692863286826565b863b7a9b6a8b682b6b986b386a386))).map Grid.toRows)
private def box12268_4_gram30_run0 : Option (Grid 12) := box12268_4_gram30_run0Rows.map Grid.ofRows
private theorem box12268_4_gram30_run0_eq : (box12268_4_gram29_left.bind (run row12268Orientation.signs 31 0x972172302130321021b9b197729691a4a194b1838173a1322130a3b797a687a6b296a986b386a28692863286826565b863b7a9b6a8b682b6b986b386a386)) = box12268_4_gram30_run0 := by decide +kernel

private theorem box12268_4_gram30_run : box12268_4_gram29_left.bind (run row12268Orientation.signs 31 0x972172302130321021b9b197729691a4a194b1838173a1322130a3b797a687a6b296a986b386a28692863286826565b863b7a9b6a8b682b6b986b386a386) = box12268_4_gram30_run0 :=
  box12268_4_gram30_run0_eq

def box12268_4_gram30 : Tree 12 := .close 31 0x972172302130321021b9b197729691a4a194b1838173a1322130a3b797a687a6b296a986b386a28692863286826565b863b7a9b6a8b682b6b986b386a386
private theorem box12268_4_gram30_checked : box12268_4_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram30_run (by decide +kernel)

private def box12268_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram29_right.bind (run row12268Orientation.signs 25 0x21a991a7a19791a4a19491b2b1a2a1322130b19797a6a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386))).map Grid.toRows)
private def box12268_4_gram31_run0 : Option (Grid 12) := box12268_4_gram31_run0Rows.map Grid.ofRows
private theorem box12268_4_gram31_run0_eq : (box12268_4_gram29_right.bind (run row12268Orientation.signs 25 0x21a991a7a19791a4a19491b2b1a2a1322130b19797a6a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386)) = box12268_4_gram31_run0 := by decide +kernel

private theorem box12268_4_gram31_run : box12268_4_gram29_right.bind (run row12268Orientation.signs 25 0x21a991a7a19791a4a19491b2b1a2a1322130b19797a6a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386) = box12268_4_gram31_run0 :=
  box12268_4_gram31_run0_eq

def box12268_4_gram31 : Tree 12 := .close 25 0x21a991a7a19791a4a19491b2b1a2a1322130b19797a6a986b286a28692863286826565b8a9b7a3b7a8b697b6b986b386a386
private theorem box12268_4_gram31_checked : box12268_4_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram31_run (by decide +kernel)

def box12268_4_gram29 : Tree 12 := .split 5 0xa9b763b7a7b6b986b386 6 8 (-53104337942648) box12268_4_gram30 box12268_4_gram31
private theorem box12268_4_gram29_checked : box12268_4_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram29_run box12268_4_gram29_left_eq box12268_4_gram29_right_eq box12268_4_gram30_checked box12268_4_gram31_checked

private def box12268_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram28_right.bind (run row12268Orientation.signs 4 0x826565b8a9b7a7b6))).map Grid.toRows)
private def box12268_4_gram32_run0 : Option (Grid 12) := box12268_4_gram32_run0Rows.map Grid.ofRows
private theorem box12268_4_gram32_run0_eq : (box12268_4_gram28_right.bind (run row12268Orientation.signs 4 0x826565b8a9b7a7b6)) = box12268_4_gram32_run0 := by decide +kernel

private theorem box12268_4_gram32_run : box12268_4_gram28_right.bind (run row12268Orientation.signs 4 0x826565b8a9b7a7b6) = box12268_4_gram32_run0 :=
  box12268_4_gram32_run0_eq

private def box12268_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram32_run0 0 0 6 11 (-76570603285807) false).map Grid.toRows)
private def box12268_4_gram32_left : Option (Grid 12) := box12268_4_gram32_leftRows.map Grid.ofRows
private theorem box12268_4_gram32_left_eq : splitChild? row12268Orientation.signs box12268_4_gram32_run0 0 0 6 11 (-76570603285807) false = box12268_4_gram32_left := by decide +kernel

private def box12268_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram32_run0 0 0 6 11 (-76570603285807) true).map Grid.toRows)
private def box12268_4_gram32_right : Option (Grid 12) := box12268_4_gram32_rightRows.map Grid.ofRows
private theorem box12268_4_gram32_right_eq : splitChild? row12268Orientation.signs box12268_4_gram32_run0 0 0 6 11 (-76570603285807) true = box12268_4_gram32_right := by decide +kernel

private def box12268_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram32_left.bind (run row12268Orientation.signs 23 0x97212130321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b692b672b6b986b386))).map Grid.toRows)
private def box12268_4_gram33_run0 : Option (Grid 12) := box12268_4_gram33_run0Rows.map Grid.ofRows
private theorem box12268_4_gram33_run0_eq : (box12268_4_gram32_left.bind (run row12268Orientation.signs 23 0x97212130321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b692b672b6b986b386)) = box12268_4_gram33_run0 := by decide +kernel

private theorem box12268_4_gram33_run : box12268_4_gram32_left.bind (run row12268Orientation.signs 23 0x97212130321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b692b672b6b986b386) = box12268_4_gram33_run0 :=
  box12268_4_gram33_run0_eq

def box12268_4_gram33 : Tree 12 := .close 23 0x97212130321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b692b672b6b986b386
private theorem box12268_4_gram33_checked : box12268_4_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram33_run (by decide +kernel)

private def box12268_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram32_right.bind (run row12268Orientation.signs 20 0x321032a8219797a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6))).map Grid.toRows)
private def box12268_4_gram34_run0 : Option (Grid 12) := box12268_4_gram34_run0Rows.map Grid.ofRows
private theorem box12268_4_gram34_run0_eq : (box12268_4_gram32_right.bind (run row12268Orientation.signs 20 0x321032a8219797a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6)) = box12268_4_gram34_run0 := by decide +kernel

private theorem box12268_4_gram34_run : box12268_4_gram32_right.bind (run row12268Orientation.signs 20 0x321032a8219797a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6) = box12268_4_gram34_run0 :=
  box12268_4_gram34_run0_eq

def box12268_4_gram34 : Tree 12 := .close 20 0x321032a8219797a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6
private theorem box12268_4_gram34_checked : box12268_4_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram34_run (by decide +kernel)

def box12268_4_gram32 : Tree 12 := .split 4 0x826565b8a9b7a7b6 6 11 (-76570603285807) box12268_4_gram33 box12268_4_gram34
private theorem box12268_4_gram32_checked : box12268_4_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram32_run box12268_4_gram32_left_eq box12268_4_gram32_right_eq box12268_4_gram33_checked box12268_4_gram34_checked

def box12268_4_gram28 : Tree 12 := .split 2 0x87a6b386 6 11 (-88303735957386) box12268_4_gram29 box12268_4_gram32
private theorem box12268_4_gram28_checked : box12268_4_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram28_run box12268_4_gram28_left_eq box12268_4_gram28_right_eq box12268_4_gram29_checked box12268_4_gram32_checked

private theorem box12268_4_gram35_run : box12268_4_gram27_right.bind (run row12268Orientation.signs 0 0x0) = box12268_4_gram27_right :=
  run_from_zero row12268Orientation.signs 0 box12268_4_gram27_right

private def box12268_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram27_right 0 0 6 11 (-88303735957386) false).map Grid.toRows)
private def box12268_4_gram35_left : Option (Grid 12) := box12268_4_gram35_leftRows.map Grid.ofRows
private theorem box12268_4_gram35_left_eq : splitChild? row12268Orientation.signs box12268_4_gram27_right 0 0 6 11 (-88303735957386) false = box12268_4_gram35_left := by decide +kernel

private def box12268_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram27_right 0 0 6 11 (-88303735957386) true).map Grid.toRows)
private def box12268_4_gram35_right : Option (Grid 12) := box12268_4_gram35_rightRows.map Grid.ofRows
private theorem box12268_4_gram35_right_eq : splitChild? row12268Orientation.signs box12268_4_gram27_right 0 0 6 11 (-88303735957386) true = box12268_4_gram35_right := by decide +kernel

private def box12268_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram35_left.bind (run row12268Orientation.signs 5 0x65b8a9b763b7a7b6b386))).map Grid.toRows)
private def box12268_4_gram36_run0 : Option (Grid 12) := box12268_4_gram36_run0Rows.map Grid.ofRows
private theorem box12268_4_gram36_run0_eq : (box12268_4_gram35_left.bind (run row12268Orientation.signs 5 0x65b8a9b763b7a7b6b386)) = box12268_4_gram36_run0 := by decide +kernel

private theorem box12268_4_gram36_run : box12268_4_gram35_left.bind (run row12268Orientation.signs 5 0x65b8a9b763b7a7b6b386) = box12268_4_gram36_run0 :=
  box12268_4_gram36_run0_eq

private def box12268_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram36_run0 0 0 6 8 (-29638072599490) false).map Grid.toRows)
private def box12268_4_gram36_left : Option (Grid 12) := box12268_4_gram36_leftRows.map Grid.ofRows
private theorem box12268_4_gram36_left_eq : splitChild? row12268Orientation.signs box12268_4_gram36_run0 0 0 6 8 (-29638072599490) false = box12268_4_gram36_left := by decide +kernel

private def box12268_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram36_run0 0 0 6 8 (-29638072599490) true).map Grid.toRows)
private def box12268_4_gram36_right : Option (Grid 12) := box12268_4_gram36_rightRows.map Grid.ofRows
private theorem box12268_4_gram36_right_eq : splitChild? row12268Orientation.signs box12268_4_gram36_run0 0 0 6 8 (-29638072599490) true = box12268_4_gram36_right := by decide +kernel

private def box12268_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram36_left.bind (run row12268Orientation.signs 32 0xa17661a4a19491a2a14242a061302130a1203210a9b6a08660822130a9b797a64296a28692863286a07682656082605264b965b8a9b763b7a8b6b986a986b38650868265))).map Grid.toRows)
private def box12268_4_gram37_run0 : Option (Grid 12) := box12268_4_gram37_run0Rows.map Grid.ofRows
private theorem box12268_4_gram37_run0_eq : (box12268_4_gram36_left.bind (run row12268Orientation.signs 32 0xa17661a4a19491a2a14242a061302130a1203210a9b6a08660822130a9b797a64296a28692863286a07682656082605264b965b8a9b763b7a8b6b986a986b38650868265)) = box12268_4_gram37_run0 := by decide +kernel

private def box12268_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram37_run0.bind (run row12268Orientation.signs 2 0xa17661a4))).map Grid.toRows)
private def box12268_4_gram37_run32 : Option (Grid 12) := box12268_4_gram37_run32Rows.map Grid.ofRows
private theorem box12268_4_gram37_run32_eq : (box12268_4_gram37_run0.bind (run row12268Orientation.signs 2 0xa17661a4)) = box12268_4_gram37_run32 := by decide +kernel

private theorem box12268_4_gram37_run : box12268_4_gram36_left.bind (run row12268Orientation.signs 34 0xa17661a4a19491a2a14242a061302130a1203210a9b6a08660822130a9b797a64296a28692863286a07682656082605264b965b8a9b763b7a8b6b986a986b38650868265) = box12268_4_gram37_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0xa17661a4a19491a2a14242a061302130a1203210a9b6a08660822130a9b797a64296a28692863286a07682656082605264b965b8a9b763b7a8b6b986a986b38650868265 box12268_4_gram37_run0_eq (box12268_4_gram37_run32_eq)

def box12268_4_gram37 : Tree 12 := .close 34 0xa17661a4a19491a2a14242a061302130a1203210a9b6a08660822130a9b797a64296a28692863286a07682656082605264b965b8a9b763b7a8b6b986a986b38650868265
private theorem box12268_4_gram37_checked : box12268_4_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram37_run (by decide +kernel)

private def box12268_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram36_right.bind (run row12268Orientation.signs 32 0x61b9b1a6b18691a4a194619491b2b192615292712130a120321032a8b198b19751975186a08691a481a26052a32161302130b120a12032103286b086a08650866082b05221305120a3b763b7b386a386b286a286928632865086a07682656082605264b965b863b7a8b6b986b38650868265))).map Grid.toRows)
private def box12268_4_gram38_run0 : Option (Grid 12) := box12268_4_gram38_run0Rows.map Grid.ofRows
private theorem box12268_4_gram38_run0_eq : (box12268_4_gram36_right.bind (run row12268Orientation.signs 32 0x61b9b1a6b18691a4a194619491b2b192615292712130a120321032a8b198b19751975186a08691a481a26052a32161302130b120a12032103286b086a08650866082b05221305120a3b763b7b386a386b286a286928632865086a07682656082605264b965b863b7a8b6b986b38650868265)) = box12268_4_gram38_run0 := by decide +kernel

private def box12268_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram38_run0.bind (run row12268Orientation.signs 25 0x61b9b1a6b18691a4a194619491b2b192615292712130a120321032a8b198b19751975186a08691a481a26052a32161302130))).map Grid.toRows)
private def box12268_4_gram38_run32 : Option (Grid 12) := box12268_4_gram38_run32Rows.map Grid.ofRows
private theorem box12268_4_gram38_run32_eq : (box12268_4_gram38_run0.bind (run row12268Orientation.signs 25 0x61b9b1a6b18691a4a194619491b2b192615292712130a120321032a8b198b19751975186a08691a481a26052a32161302130)) = box12268_4_gram38_run32 := by decide +kernel

private theorem box12268_4_gram38_run : box12268_4_gram36_right.bind (run row12268Orientation.signs 57 0x61b9b1a6b18691a4a194619491b2b192615292712130a120321032a8b198b19751975186a08691a481a26052a32161302130b120a12032103286b086a08650866082b05221305120a3b763b7b386a386b286a286928632865086a07682656082605264b965b863b7a8b6b986b38650868265) = box12268_4_gram38_run32 :=
  run_from_eq row12268Orientation.signs 32 25 0x61b9b1a6b18691a4a194619491b2b192615292712130a120321032a8b198b19751975186a08691a481a26052a32161302130b120a12032103286b086a08650866082b05221305120a3b763b7b386a386b286a286928632865086a07682656082605264b965b863b7a8b6b986b38650868265 box12268_4_gram38_run0_eq (box12268_4_gram38_run32_eq)

def box12268_4_gram38 : Tree 12 := .close 57 0x61b9b1a6b18691a4a194619491b2b192615292712130a120321032a8b198b19751975186a08691a481a26052a32161302130b120a12032103286b086a08650866082b05221305120a3b763b7b386a386b286a286928632865086a07682656082605264b965b863b7a8b6b986b38650868265
private theorem box12268_4_gram38_checked : box12268_4_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram38_run (by decide +kernel)

def box12268_4_gram36 : Tree 12 := .split 5 0x65b8a9b763b7a7b6b386 6 8 (-29638072599490) box12268_4_gram37 box12268_4_gram38
private theorem box12268_4_gram36_checked : box12268_4_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram36_run box12268_4_gram36_left_eq box12268_4_gram36_right_eq box12268_4_gram37_checked box12268_4_gram38_checked

private def box12268_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram35_right.bind (run row12268Orientation.signs 22 0x21303210213032102130b1203210b086213032a8b0a8a086a076a3756082a586a286826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_4_gram39_run0 : Option (Grid 12) := box12268_4_gram39_run0Rows.map Grid.ofRows
private theorem box12268_4_gram39_run0_eq : (box12268_4_gram35_right.bind (run row12268Orientation.signs 22 0x21303210213032102130b1203210b086213032a8b0a8a086a076a3756082a586a286826565b8a9b7a3b7a7b6)) = box12268_4_gram39_run0 := by decide +kernel

private theorem box12268_4_gram39_run : box12268_4_gram35_right.bind (run row12268Orientation.signs 22 0x21303210213032102130b1203210b086213032a8b0a8a086a076a3756082a586a286826565b8a9b7a3b7a7b6) = box12268_4_gram39_run0 :=
  box12268_4_gram39_run0_eq

private def box12268_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram39_run0 0 0 6 8 (-29638072599490) false).map Grid.toRows)
private def box12268_4_gram39_left : Option (Grid 12) := box12268_4_gram39_leftRows.map Grid.ofRows
private theorem box12268_4_gram39_left_eq : splitChild? row12268Orientation.signs box12268_4_gram39_run0 0 0 6 8 (-29638072599490) false = box12268_4_gram39_left := by decide +kernel

private def box12268_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_4_gram39_run0 0 0 6 8 (-29638072599490) true).map Grid.toRows)
private def box12268_4_gram39_right : Option (Grid 12) := box12268_4_gram39_rightRows.map Grid.ofRows
private theorem box12268_4_gram39_right_eq : splitChild? row12268Orientation.signs box12268_4_gram39_run0 0 0 6 8 (-29638072599490) true = box12268_4_gram39_right := by decide +kernel

private def box12268_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram39_left.bind (run row12268Orientation.signs 30 0xa196a98691a461a4a19491b2b19292712130a120612064b932a8b197a9b6a8b672b67296b986a986b286a2869286a086b285826591a46082a1203210))).map Grid.toRows)
private def box12268_4_gram40_run0 : Option (Grid 12) := box12268_4_gram40_run0Rows.map Grid.ofRows
private theorem box12268_4_gram40_run0_eq : (box12268_4_gram39_left.bind (run row12268Orientation.signs 30 0xa196a98691a461a4a19491b2b19292712130a120612064b932a8b197a9b6a8b672b67296b986a986b286a2869286a086b285826591a46082a1203210)) = box12268_4_gram40_run0 := by decide +kernel

private theorem box12268_4_gram40_run : box12268_4_gram39_left.bind (run row12268Orientation.signs 30 0xa196a98691a461a4a19491b2b19292712130a120612064b932a8b197a9b6a8b672b67296b986a986b286a2869286a086b285826591a46082a1203210) = box12268_4_gram40_run0 :=
  box12268_4_gram40_run0_eq

def box12268_4_gram40 : Tree 12 := .close 30 0xa196a98691a461a4a19491b2b19292712130a120612064b932a8b197a9b6a8b672b67296b986a986b286a2869286a086b285826591a46082a1203210
private theorem box12268_4_gram40_checked : box12268_4_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box12268_4_gram40_run (by decide +kernel)

private def box12268_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram39_right.bind (run row12268Orientation.signs 19 0x321021b932a8b19797a6b286a286b2859265826591a4a12095b865b8a9b6b986a9869586a086))).map Grid.toRows)
private def box12268_4_gram41_run0 : Option (Grid 12) := box12268_4_gram41_run0Rows.map Grid.ofRows
private theorem box12268_4_gram41_run0_eq : (box12268_4_gram39_right.bind (run row12268Orientation.signs 19 0x321021b932a8b19797a6b286a286b2859265826591a4a12095b865b8a9b6b986a9869586a086)) = box12268_4_gram41_run0 := by decide +kernel

private theorem box12268_4_gram41_run : box12268_4_gram39_right.bind (run row12268Orientation.signs 19 0x321021b932a8b19797a6b286a286b2859265826591a4a12095b865b8a9b6b986a9869586a086) = box12268_4_gram41_run0 :=
  box12268_4_gram41_run0_eq

def box12268_4_gram41 : Tree 12 := .close 19 0x321021b932a8b19797a6b286a286b2859265826591a4a12095b865b8a9b6b986a9869586a086
private theorem box12268_4_gram41_checked : box12268_4_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram41_run (by decide +kernel)

def box12268_4_gram39 : Tree 12 := .split 22 0x21303210213032102130b1203210b086213032a8b0a8a086a076a3756082a586a286826565b8a9b7a3b7a7b6 6 8 (-29638072599490) box12268_4_gram40 box12268_4_gram41
private theorem box12268_4_gram39_checked : box12268_4_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram39_run box12268_4_gram39_left_eq box12268_4_gram39_right_eq box12268_4_gram40_checked box12268_4_gram41_checked

def box12268_4_gram35 : Tree 12 := .split 0 0x0 6 11 (-88303735957386) box12268_4_gram36 box12268_4_gram39
private theorem box12268_4_gram35_checked : box12268_4_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram35_run box12268_4_gram35_left_eq box12268_4_gram35_right_eq box12268_4_gram36_checked box12268_4_gram39_checked

def box12268_4_gram27 : Tree 12 := .split 1 0xa7b6 6 8 (-41371205271069) box12268_4_gram28 box12268_4_gram35
private theorem box12268_4_gram27_checked : box12268_4_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_4_gram27_run box12268_4_gram27_left_eq box12268_4_gram27_right_eq box12268_4_gram28_checked box12268_4_gram35_checked

private def box12268_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram26_right.bind (run row12268Orientation.signs 32 0x219792b672b697a6b296b28591a482a3a13292712130321032a8b6a7a375826591a4a1322130321032a865a7a9b6a7b6a5b672b6a3758265213032a8b6a765a7a7b6a5b6a375826565b8a3b7b6a7a7b6a5b665b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_4_gram42_run0 : Option (Grid 12) := box12268_4_gram42_run0Rows.map Grid.ofRows
private theorem box12268_4_gram42_run0_eq : (box12268_4_gram26_right.bind (run row12268Orientation.signs 32 0x219792b672b697a6b296b28591a482a3a13292712130321032a8b6a7a375826591a4a1322130321032a865a7a9b6a7b6a5b672b6a3758265213032a8b6a765a7a7b6a5b6a375826565b8a3b7b6a7a7b6a5b665b8a9b7b6a7a7b6)) = box12268_4_gram42_run0 := by decide +kernel

private def box12268_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_4_gram42_run0.bind (run row12268Orientation.signs 13 0x219792b672b697a6b296b28591a482a3a13292712130321032a8))).map Grid.toRows)
private def box12268_4_gram42_run32 : Option (Grid 12) := box12268_4_gram42_run32Rows.map Grid.ofRows
private theorem box12268_4_gram42_run32_eq : (box12268_4_gram42_run0.bind (run row12268Orientation.signs 13 0x219792b672b697a6b296b28591a482a3a13292712130321032a8)) = box12268_4_gram42_run32 := by decide +kernel

private theorem box12268_4_gram42_run : box12268_4_gram26_right.bind (run row12268Orientation.signs 45 0x219792b672b697a6b296b28591a482a3a13292712130321032a8b6a7a375826591a4a1322130321032a865a7a9b6a7b6a5b672b6a3758265213032a8b6a765a7a7b6a5b6a375826565b8a3b7b6a7a7b6a5b665b8a9b7b6a7a7b6) = box12268_4_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 13 0x219792b672b697a6b296b28591a482a3a13292712130321032a8b6a7a375826591a4a1322130321032a865a7a9b6a7b6a5b672b6a3758265213032a8b6a765a7a7b6a5b6a375826565b8a3b7b6a7a7b6a5b665b8a9b7b6a7a7b6 box12268_4_gram42_run0_eq (box12268_4_gram42_run32_eq)

def box12268_4_gram42 : Tree 12 := .close 45 0x219792b672b697a6b296b28591a482a3a13292712130321032a8b6a7a375826591a4a1322130321032a865a7a9b6a7b6a5b672b6a3758265213032a8b6a765a7a7b6a5b6a375826565b8a3b7b6a7a7b6a5b665b8a9b7b6a7a7b6
private theorem box12268_4_gram42_checked : box12268_4_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box12268_4_gram42_run (by decide +kernel)

def box12268_4_gram26 : Tree 12 := .split 0 0x0 6 11 (-64837470614227) box12268_4_gram27 box12268_4_gram42
private theorem box12268_4_gram26_checked : box12268_4_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram26_run box12268_4_gram26_left_eq box12268_4_gram26_right_eq box12268_4_gram27_checked box12268_4_gram42_checked

def box12268_4_gram14 : Tree 12 := .split 0 0x0 6 8 (-64837470614227) box12268_4_gram15 box12268_4_gram26
private theorem box12268_4_gram14_checked : box12268_4_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram14_run box12268_4_gram14_left_eq box12268_4_gram14_right_eq box12268_4_gram15_checked box12268_4_gram26_checked

def box12268_4_gram2 : Tree 12 := .split 0 0x0 6 11 (-111770001300544) box12268_4_gram3 box12268_4_gram14
theorem box12268_4_gram2_checked : box12268_4_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_4_gram2_run box12268_4_gram2_left_eq box12268_4_gram2_right_eq box12268_4_gram3_checked box12268_4_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

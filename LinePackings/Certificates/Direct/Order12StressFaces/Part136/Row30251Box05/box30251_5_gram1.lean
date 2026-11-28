module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05.Bounds

/-! # Gram checks for row 30251 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram0_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_5_gram1_run0 : Option (Grid 12) := box30251_5_gram1_run0Rows.map Grid.ofRows
private theorem box30251_5_gram1_run0_eq : (box30251_5_gram0_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_5_gram1_run0 := by decide +kernel

private theorem box30251_5_gram1_run : box30251_5_gram0_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_5_gram1_run0 :=
  box30251_5_gram1_run0_eq

private def box30251_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram1_run0 0 0 3 5 (-112494026408898) false).map Grid.toRows)
private def box30251_5_gram1_left : Option (Grid 12) := box30251_5_gram1_leftRows.map Grid.ofRows
private theorem box30251_5_gram1_left_eq : splitChild? row30251Orientation.signs box30251_5_gram1_run0 0 0 3 5 (-112494026408898) false = box30251_5_gram1_left := by decide +kernel

private def box30251_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram1_run0 0 0 3 5 (-112494026408898) true).map Grid.toRows)
private def box30251_5_gram1_right : Option (Grid 12) := box30251_5_gram1_rightRows.map Grid.ofRows
private theorem box30251_5_gram1_right_eq : splitChild? row30251Orientation.signs box30251_5_gram1_run0 0 0 3 5 (-112494026408898) true = box30251_5_gram1_right := by decide +kernel

private def box30251_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram1_left.bind (run row30251Orientation.signs 1 0x6153))).map Grid.toRows)
private def box30251_5_gram2_run0 : Option (Grid 12) := box30251_5_gram2_run0Rows.map Grid.ofRows
private theorem box30251_5_gram2_run0_eq : (box30251_5_gram1_left.bind (run row30251Orientation.signs 1 0x6153)) = box30251_5_gram2_run0 := by decide +kernel

private theorem box30251_5_gram2_run : box30251_5_gram1_left.bind (run row30251Orientation.signs 1 0x6153) = box30251_5_gram2_run0 :=
  box30251_5_gram2_run0_eq

private def box30251_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram2_run0 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box30251_5_gram2_left : Option (Grid 12) := box30251_5_gram2_leftRows.map Grid.ofRows
private theorem box30251_5_gram2_left_eq : splitChild? row30251Orientation.signs box30251_5_gram2_run0 0 0 3 10 (-112494026408898) false = box30251_5_gram2_left := by decide +kernel

private def box30251_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram2_run0 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box30251_5_gram2_right : Option (Grid 12) := box30251_5_gram2_rightRows.map Grid.ofRows
private theorem box30251_5_gram2_right_eq : splitChild? row30251Orientation.signs box30251_5_gram2_run0 0 0 3 10 (-112494026408898) true = box30251_5_gram2_right := by decide +kernel

private theorem box30251_5_gram3_run : box30251_5_gram2_left.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram2_left :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram2_left

private def box30251_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram2_left 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box30251_5_gram3_left : Option (Grid 12) := box30251_5_gram3_leftRows.map Grid.ofRows
private theorem box30251_5_gram3_left_eq : splitChild? row30251Orientation.signs box30251_5_gram2_left 0 0 0 5 (65738790323292) false = box30251_5_gram3_left := by decide +kernel

private def box30251_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram2_left 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box30251_5_gram3_right : Option (Grid 12) := box30251_5_gram3_rightRows.map Grid.ofRows
private theorem box30251_5_gram3_right_eq : splitChild? row30251Orientation.signs box30251_5_gram2_left 0 0 0 5 (65738790323292) true = box30251_5_gram3_right := by decide +kernel

private def box30251_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram3_left.bind (run row30251Orientation.signs 25 0x70a5a085a8658065a673a853603253617650325075306530612053a76053a6525021215075306530a0525021215050212150))).map Grid.toRows)
private def box30251_5_gram4_run0 : Option (Grid 12) := box30251_5_gram4_run0Rows.map Grid.ofRows
private theorem box30251_5_gram4_run0_eq : (box30251_5_gram3_left.bind (run row30251Orientation.signs 25 0x70a5a085a8658065a673a853603253617650325075306530612053a76053a6525021215075306530a0525021215050212150)) = box30251_5_gram4_run0 := by decide +kernel

private theorem box30251_5_gram4_run : box30251_5_gram3_left.bind (run row30251Orientation.signs 25 0x70a5a085a8658065a673a853603253617650325075306530612053a76053a6525021215075306530a0525021215050212150) = box30251_5_gram4_run0 :=
  box30251_5_gram4_run0_eq

def box30251_5_gram4 : Tree 12 := .close 25 0x70a5a085a8658065a673a853603253617650325075306530612053a76053a6525021215075306530a0525021215050212150
private theorem box30251_5_gram4_checked : box30251_5_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram4_run (by decide +kernel)

private def box30251_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram3_right.bind (run row30251Orientation.signs 7 0x53a753617530612053a760537530))).map Grid.toRows)
private def box30251_5_gram5_run0 : Option (Grid 12) := box30251_5_gram5_run0Rows.map Grid.ofRows
private theorem box30251_5_gram5_run0_eq : (box30251_5_gram3_right.bind (run row30251Orientation.signs 7 0x53a753617530612053a760537530)) = box30251_5_gram5_run0 := by decide +kernel

private theorem box30251_5_gram5_run : box30251_5_gram3_right.bind (run row30251Orientation.signs 7 0x53a753617530612053a760537530) = box30251_5_gram5_run0 :=
  box30251_5_gram5_run0_eq

def box30251_5_gram5 : Tree 12 := .close 7 0x53a753617530612053a760537530
private theorem box30251_5_gram5_checked : box30251_5_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram5_run (by decide +kernel)

def box30251_5_gram3 : Tree 12 := .split 0 0x0 0 5 (65738790323292) box30251_5_gram4 box30251_5_gram5
private theorem box30251_5_gram3_checked : box30251_5_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram3_run box30251_5_gram3_left_eq box30251_5_gram3_right_eq box30251_5_gram4_checked box30251_5_gram5_checked

private def box30251_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram2_right.bind (run row30251Orientation.signs 32 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a6817681a18632a571a5a285a36582653165a853a852a352a68165317130a18682a532a5a2858265316575a3a8538753a653a652536165316120a352603232a5a073))).map Grid.toRows)
private def box30251_5_gram6_run0 : Option (Grid 12) := box30251_5_gram6_run0Rows.map Grid.ofRows
private theorem box30251_5_gram6_run0_eq : (box30251_5_gram2_right.bind (run row30251Orientation.signs 32 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a6817681a18632a571a5a285a36582653165a853a852a352a68165317130a18682a532a5a2858265316575a3a8538753a653a652536165316120a352603232a5a073)) = box30251_5_gram6_run0 := by decide +kernel

private def box30251_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram6_run0.bind (run row30251Orientation.signs 32 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a681))).map Grid.toRows)
private def box30251_5_gram6_run32 : Option (Grid 12) := box30251_5_gram6_run32Rows.map Grid.ofRows
private theorem box30251_5_gram6_run32_eq : (box30251_5_gram6_run0.bind (run row30251Orientation.signs 32 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a681)) = box30251_5_gram6_run32 := by decide +kernel

private def box30251_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram6_run32.bind (run row30251Orientation.signs 31 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051))).map Grid.toRows)
private def box30251_5_gram6_run64 : Option (Grid 12) := box30251_5_gram6_run64Rows.map Grid.ofRows
private theorem box30251_5_gram6_run64_eq : (box30251_5_gram6_run32.bind (run row30251Orientation.signs 31 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051)) = box30251_5_gram6_run64 := by decide +kernel

private theorem box30251_5_gram6_run : box30251_5_gram2_right.bind (run row30251Orientation.signs 95 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a6817681a18632a571a5a285a36582653165a853a852a352a68165317130a18682a532a5a2858265316575a3a8538753a653a652536165316120a352603232a5a073) = box30251_5_gram6_run64 :=
  run_from_eq row30251Orientation.signs 32 63 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a6817681a18632a571a5a285a36582653165a853a852a352a68165317130a18682a532a5a2858265316575a3a8538753a653a652536165316120a352603232a5a073 box30251_5_gram6_run0_eq (run_from_eq row30251Orientation.signs 32 31 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a681 box30251_5_gram6_run32_eq (box30251_5_gram6_run64_eq))

def box30251_5_gram6 : Tree 12 := .close 95 0xa67376818731a620612071a5a3657163875360a2a06276815361a051873165317530a620612071a5a28575a3a6737163a063a85350a26032a6817681a051873132a571a5a285a3658265316575a3a6737163a063a853875350a2a68176815361873165316120a18671a5a285a36575a3a6737163a063a853a8526032a6817681a18632a571a5a285a36582653165a853a852a352a68165317130a18682a532a5a2858265316575a3a8538753a653a652536165316120a352603232a5a073
private theorem box30251_5_gram6_checked : box30251_5_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram6_run (by decide +kernel)

def box30251_5_gram2 : Tree 12 := .split 1 0x6153 3 10 (-112494026408898) box30251_5_gram3 box30251_5_gram6
private theorem box30251_5_gram2_checked : box30251_5_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram2_run box30251_5_gram2_left_eq box30251_5_gram2_right_eq box30251_5_gram3_checked box30251_5_gram6_checked

private theorem box30251_5_gram7_run : box30251_5_gram1_right.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram1_right :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram1_right

private def box30251_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram1_right 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box30251_5_gram7_left : Option (Grid 12) := box30251_5_gram7_leftRows.map Grid.ofRows
private theorem box30251_5_gram7_left_eq : splitChild? row30251Orientation.signs box30251_5_gram1_right 0 0 3 10 (-112494026408898) false = box30251_5_gram7_left := by decide +kernel

private def box30251_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram1_right 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box30251_5_gram7_right : Option (Grid 12) := box30251_5_gram7_rightRows.map Grid.ofRows
private theorem box30251_5_gram7_right_eq : splitChild? row30251Orientation.signs box30251_5_gram1_right 0 0 3 10 (-112494026408898) true = box30251_5_gram7_right := by decide +kernel

private theorem box30251_5_gram8_run : box30251_5_gram7_left.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram7_left :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram7_left

private def box30251_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram7_left 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box30251_5_gram8_left : Option (Grid 12) := box30251_5_gram8_leftRows.map Grid.ofRows
private theorem box30251_5_gram8_left_eq : splitChild? row30251Orientation.signs box30251_5_gram7_left 0 0 0 5 (65738790323292) false = box30251_5_gram8_left := by decide +kernel

private def box30251_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram7_left 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box30251_5_gram8_right : Option (Grid 12) := box30251_5_gram8_rightRows.map Grid.ofRows
private theorem box30251_5_gram8_right_eq : splitChild? row30251Orientation.signs box30251_5_gram7_left 0 0 0 5 (65738790323292) true = box30251_5_gram8_right := by decide +kernel

private theorem box30251_5_gram9_run : box30251_5_gram8_left.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram8_left :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram8_left

private def box30251_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram8_left 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram9_left : Option (Grid 12) := box30251_5_gram9_leftRows.map Grid.ofRows
private theorem box30251_5_gram9_left_eq : splitChild? row30251Orientation.signs box30251_5_gram8_left 0 0 3 5 (-65738790323292) false = box30251_5_gram9_left := by decide +kernel

private def box30251_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram8_left 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram9_right : Option (Grid 12) := box30251_5_gram9_rightRows.map Grid.ofRows
private theorem box30251_5_gram9_right_eq : splitChild? row30251Orientation.signs box30251_5_gram8_left 0 0 3 5 (-65738790323292) true = box30251_5_gram9_right := by decide +kernel

private def box30251_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram9_left.bind (run row30251Orientation.signs 16 0x6032325050212150a05280215021215050212150502121505021215050212150))).map Grid.toRows)
private def box30251_5_gram10_run0 : Option (Grid 12) := box30251_5_gram10_run0Rows.map Grid.ofRows
private theorem box30251_5_gram10_run0_eq : (box30251_5_gram9_left.bind (run row30251Orientation.signs 16 0x6032325050212150a05280215021215050212150502121505021215050212150)) = box30251_5_gram10_run0 := by decide +kernel

private theorem box30251_5_gram10_run : box30251_5_gram9_left.bind (run row30251Orientation.signs 16 0x6032325050212150a05280215021215050212150502121505021215050212150) = box30251_5_gram10_run0 :=
  box30251_5_gram10_run0_eq

private def box30251_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram10_run0 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box30251_5_gram10_left : Option (Grid 12) := box30251_5_gram10_leftRows.map Grid.ofRows
private theorem box30251_5_gram10_left_eq : splitChild? row30251Orientation.signs box30251_5_gram10_run0 0 0 3 10 (-159249262494504) false = box30251_5_gram10_left := by decide +kernel

private def box30251_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram10_run0 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box30251_5_gram10_right : Option (Grid 12) := box30251_5_gram10_rightRows.map Grid.ofRows
private theorem box30251_5_gram10_right_eq : splitChild? row30251Orientation.signs box30251_5_gram10_run0 0 0 3 10 (-159249262494504) true = box30251_5_gram10_right := by decide +kernel

private def box30251_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram10_left.bind (run row30251Orientation.signs 3 0x807387a3a853))).map Grid.toRows)
private def box30251_5_gram11_run0 : Option (Grid 12) := box30251_5_gram11_run0Rows.map Grid.ofRows
private theorem box30251_5_gram11_run0_eq : (box30251_5_gram10_left.bind (run row30251Orientation.signs 3 0x807387a3a853)) = box30251_5_gram11_run0 := by decide +kernel

private theorem box30251_5_gram11_run : box30251_5_gram10_left.bind (run row30251Orientation.signs 3 0x807387a3a853) = box30251_5_gram11_run0 :=
  box30251_5_gram11_run0_eq

private def box30251_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram11_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
private def box30251_5_gram11_left : Option (Grid 12) := box30251_5_gram11_leftRows.map Grid.ofRows
private theorem box30251_5_gram11_left_eq : splitChild? row30251Orientation.signs box30251_5_gram11_run0 0 0 3 5 (-89116408366095) false = box30251_5_gram11_left := by decide +kernel

private def box30251_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram11_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
private def box30251_5_gram11_right : Option (Grid 12) := box30251_5_gram11_rightRows.map Grid.ofRows
private theorem box30251_5_gram11_right_eq : splitChild? row30251Orientation.signs box30251_5_gram11_run0 0 0 3 5 (-89116408366095) true = box30251_5_gram11_right := by decide +kernel

private def box30251_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram11_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530))).map Grid.toRows)
private def box30251_5_gram12_run0 : Option (Grid 12) := box30251_5_gram12_run0Rows.map Grid.ofRows
private theorem box30251_5_gram12_run0_eq : (box30251_5_gram11_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530)) = box30251_5_gram12_run0 := by decide +kernel

private theorem box30251_5_gram12_run : box30251_5_gram11_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530) = box30251_5_gram12_run0 :=
  box30251_5_gram12_run0_eq

def box30251_5_gram12 : Tree 12 := .close 4 0x53a7a37575a37530
private theorem box30251_5_gram12_checked : box30251_5_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram12_run (by decide +kernel)

private def box30251_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram11_right.bind (run row30251Orientation.signs 29 0x6210608770866185657360738753705360a26052768175a071a0a1206120608771a5a67365738753a053705375a07650813075a3a083a8538053))).map Grid.toRows)
private def box30251_5_gram13_run0 : Option (Grid 12) := box30251_5_gram13_run0Rows.map Grid.ofRows
private theorem box30251_5_gram13_run0_eq : (box30251_5_gram11_right.bind (run row30251Orientation.signs 29 0x6210608770866185657360738753705360a26052768175a071a0a1206120608771a5a67365738753a053705375a07650813075a3a083a8538053)) = box30251_5_gram13_run0 := by decide +kernel

private theorem box30251_5_gram13_run : box30251_5_gram11_right.bind (run row30251Orientation.signs 29 0x6210608770866185657360738753705360a26052768175a071a0a1206120608771a5a67365738753a053705375a07650813075a3a083a8538053) = box30251_5_gram13_run0 :=
  box30251_5_gram13_run0_eq

def box30251_5_gram13 : Tree 12 := .close 29 0x6210608770866185657360738753705360a26052768175a071a0a1206120608771a5a67365738753a053705375a07650813075a3a083a8538053
private theorem box30251_5_gram13_checked : box30251_5_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram13_run (by decide +kernel)

def box30251_5_gram11 : Tree 12 := .split 3 0x807387a3a853 3 5 (-89116408366095) box30251_5_gram12 box30251_5_gram13
private theorem box30251_5_gram11_checked : box30251_5_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram11_run box30251_5_gram11_left_eq box30251_5_gram11_right_eq box30251_5_gram12_checked box30251_5_gram13_checked

private def box30251_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram10_right.bind (run row30251Orientation.signs 32 0xa08380738753a062603275a032a0a87080a5a083a67380738753a06275a0a8707650a083a6738073875375a0a8507650a0838073875375a0a08380738753a06275a0a083a67380738753765075a3a853))).map Grid.toRows)
private def box30251_5_gram14_run0 : Option (Grid 12) := box30251_5_gram14_run0Rows.map Grid.ofRows
private theorem box30251_5_gram14_run0_eq : (box30251_5_gram10_right.bind (run row30251Orientation.signs 32 0xa08380738753a062603275a032a0a87080a5a083a67380738753a06275a0a8707650a083a6738073875375a0a8507650a0838073875375a0a08380738753a06275a0a083a67380738753765075a3a853)) = box30251_5_gram14_run0 := by decide +kernel

private def box30251_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram14_run0.bind (run row30251Orientation.signs 8 0xa08380738753a062603275a032a0a870))).map Grid.toRows)
private def box30251_5_gram14_run32 : Option (Grid 12) := box30251_5_gram14_run32Rows.map Grid.ofRows
private theorem box30251_5_gram14_run32_eq : (box30251_5_gram14_run0.bind (run row30251Orientation.signs 8 0xa08380738753a062603275a032a0a870)) = box30251_5_gram14_run32 := by decide +kernel

private theorem box30251_5_gram14_run : box30251_5_gram10_right.bind (run row30251Orientation.signs 40 0xa08380738753a062603275a032a0a87080a5a083a67380738753a06275a0a8707650a083a6738073875375a0a8507650a0838073875375a0a08380738753a06275a0a083a67380738753765075a3a853) = box30251_5_gram14_run32 :=
  run_from_eq row30251Orientation.signs 32 8 0xa08380738753a062603275a032a0a87080a5a083a67380738753a06275a0a8707650a083a6738073875375a0a8507650a0838073875375a0a08380738753a06275a0a083a67380738753765075a3a853 box30251_5_gram14_run0_eq (box30251_5_gram14_run32_eq)

def box30251_5_gram14 : Tree 12 := .close 40 0xa08380738753a062603275a032a0a87080a5a083a67380738753a06275a0a8707650a083a6738073875375a0a8507650a0838073875375a0a08380738753a06275a0a083a67380738753765075a3a853
private theorem box30251_5_gram14_checked : box30251_5_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram14_run (by decide +kernel)

def box30251_5_gram10 : Tree 12 := .split 16 0x6032325050212150a05280215021215050212150502121505021215050212150 3 10 (-159249262494504) box30251_5_gram11 box30251_5_gram14
private theorem box30251_5_gram10_checked : box30251_5_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram10_run box30251_5_gram10_left_eq box30251_5_gram10_right_eq box30251_5_gram11_checked box30251_5_gram14_checked

private def box30251_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram9_right.bind (run row30251Orientation.signs 15 0x603280212150502121505021215050212150321050212150a05250212150))).map Grid.toRows)
private def box30251_5_gram15_run0 : Option (Grid 12) := box30251_5_gram15_run0Rows.map Grid.ofRows
private theorem box30251_5_gram15_run0_eq : (box30251_5_gram9_right.bind (run row30251Orientation.signs 15 0x603280212150502121505021215050212150321050212150a05250212150)) = box30251_5_gram15_run0 := by decide +kernel

private theorem box30251_5_gram15_run : box30251_5_gram9_right.bind (run row30251Orientation.signs 15 0x603280212150502121505021215050212150321050212150a05250212150) = box30251_5_gram15_run0 :=
  box30251_5_gram15_run0_eq

private def box30251_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram15_run0 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box30251_5_gram15_left : Option (Grid 12) := box30251_5_gram15_leftRows.map Grid.ofRows
private theorem box30251_5_gram15_left_eq : splitChild? row30251Orientation.signs box30251_5_gram15_run0 0 0 3 10 (-159249262494504) false = box30251_5_gram15_left := by decide +kernel

private def box30251_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram15_run0 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box30251_5_gram15_right : Option (Grid 12) := box30251_5_gram15_rightRows.map Grid.ofRows
private theorem box30251_5_gram15_right_eq : splitChild? row30251Orientation.signs box30251_5_gram15_run0 0 0 3 10 (-159249262494504) true = box30251_5_gram15_right := by decide +kernel

private def box30251_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram15_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853))).map Grid.toRows)
private def box30251_5_gram16_run0 : Option (Grid 12) := box30251_5_gram16_run0Rows.map Grid.ofRows
private theorem box30251_5_gram16_run0_eq : (box30251_5_gram15_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853)) = box30251_5_gram16_run0 := by decide +kernel

private theorem box30251_5_gram16_run : box30251_5_gram15_left.bind (run row30251Orientation.signs 8 0x53203210325131503180807387a3a853) = box30251_5_gram16_run0 :=
  box30251_5_gram16_run0_eq

def box30251_5_gram16 : Tree 12 := .close 8 0x53203210325131503180807387a3a853
private theorem box30251_5_gram16_checked : box30251_5_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram16_run (by decide +kernel)

private def box30251_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram15_right.bind (run row30251Orientation.signs 23 0xa053a06260323260a350a083806360a2a06280626052a083a6736573765065826052802182656573765075a3a853))).map Grid.toRows)
private def box30251_5_gram17_run0 : Option (Grid 12) := box30251_5_gram17_run0Rows.map Grid.ofRows
private theorem box30251_5_gram17_run0_eq : (box30251_5_gram15_right.bind (run row30251Orientation.signs 23 0xa053a06260323260a350a083806360a2a06280626052a083a6736573765065826052802182656573765075a3a853)) = box30251_5_gram17_run0 := by decide +kernel

private theorem box30251_5_gram17_run : box30251_5_gram15_right.bind (run row30251Orientation.signs 23 0xa053a06260323260a350a083806360a2a06280626052a083a6736573765065826052802182656573765075a3a853) = box30251_5_gram17_run0 :=
  box30251_5_gram17_run0_eq

def box30251_5_gram17 : Tree 12 := .close 23 0xa053a06260323260a350a083806360a2a06280626052a083a6736573765065826052802182656573765075a3a853
private theorem box30251_5_gram17_checked : box30251_5_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram17_run (by decide +kernel)

def box30251_5_gram15 : Tree 12 := .split 15 0x603280212150502121505021215050212150321050212150a05250212150 3 10 (-159249262494504) box30251_5_gram16 box30251_5_gram17
private theorem box30251_5_gram15_checked : box30251_5_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram15_run box30251_5_gram15_left_eq box30251_5_gram15_right_eq box30251_5_gram16_checked box30251_5_gram17_checked

def box30251_5_gram9 : Tree 12 := .split 0 0x0 3 5 (-65738790323292) box30251_5_gram10 box30251_5_gram15
private theorem box30251_5_gram9_checked : box30251_5_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram9_run box30251_5_gram9_left_eq box30251_5_gram9_right_eq box30251_5_gram10_checked box30251_5_gram15_checked

private theorem box30251_5_gram18_run : box30251_5_gram8_right.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram8_right :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram8_right

private def box30251_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram8_right 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram18_left : Option (Grid 12) := box30251_5_gram18_leftRows.map Grid.ofRows
private theorem box30251_5_gram18_left_eq : splitChild? row30251Orientation.signs box30251_5_gram8_right 0 0 3 5 (-65738790323292) false = box30251_5_gram18_left := by decide +kernel

private def box30251_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram8_right 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram18_right : Option (Grid 12) := box30251_5_gram18_rightRows.map Grid.ofRows
private theorem box30251_5_gram18_right_eq : splitChild? row30251Orientation.signs box30251_5_gram8_right 0 0 3 5 (-65738790323292) true = box30251_5_gram18_right := by decide +kernel

private def box30251_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram18_left.bind (run row30251Orientation.signs 1 0x8053))).map Grid.toRows)
private def box30251_5_gram19_run0 : Option (Grid 12) := box30251_5_gram19_run0Rows.map Grid.ofRows
private theorem box30251_5_gram19_run0_eq : (box30251_5_gram18_left.bind (run row30251Orientation.signs 1 0x8053)) = box30251_5_gram19_run0 := by decide +kernel

private theorem box30251_5_gram19_run : box30251_5_gram18_left.bind (run row30251Orientation.signs 1 0x8053) = box30251_5_gram19_run0 :=
  box30251_5_gram19_run0_eq

private def box30251_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram19_run0 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box30251_5_gram19_left : Option (Grid 12) := box30251_5_gram19_leftRows.map Grid.ofRows
private theorem box30251_5_gram19_left_eq : splitChild? row30251Orientation.signs box30251_5_gram19_run0 0 0 3 10 (-159249262494504) false = box30251_5_gram19_left := by decide +kernel

private def box30251_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram19_run0 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box30251_5_gram19_right : Option (Grid 12) := box30251_5_gram19_rightRows.map Grid.ofRows
private theorem box30251_5_gram19_right_eq : splitChild? row30251Orientation.signs box30251_5_gram19_run0 0 0 3 10 (-159249262494504) true = box30251_5_gram19_right := by decide +kernel

private def box30251_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram19_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853))).map Grid.toRows)
private def box30251_5_gram20_run0 : Option (Grid 12) := box30251_5_gram20_run0Rows.map Grid.ofRows
private theorem box30251_5_gram20_run0_eq : (box30251_5_gram19_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853)) = box30251_5_gram20_run0 := by decide +kernel

private theorem box30251_5_gram20_run : box30251_5_gram19_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853) = box30251_5_gram20_run0 :=
  box30251_5_gram20_run0_eq

private def box30251_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram20_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box30251_5_gram20_left : Option (Grid 12) := box30251_5_gram20_leftRows.map Grid.ofRows
private theorem box30251_5_gram20_left_eq : splitChild? row30251Orientation.signs box30251_5_gram20_run0 0 0 0 5 (89116408366095) false = box30251_5_gram20_left := by decide +kernel

private def box30251_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram20_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box30251_5_gram20_right : Option (Grid 12) := box30251_5_gram20_rightRows.map Grid.ofRows
private theorem box30251_5_gram20_right_eq : splitChild? row30251Orientation.signs box30251_5_gram20_run0 0 0 0 5 (89116408366095) true = box30251_5_gram20_right := by decide +kernel

private def box30251_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram20_left.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_5_gram21_run0 : Option (Grid 12) := box30251_5_gram21_run0Rows.map Grid.ofRows
private theorem box30251_5_gram21_run0_eq : (box30251_5_gram20_left.bind (run row30251Orientation.signs 1 0x2150)) = box30251_5_gram21_run0 := by decide +kernel

private theorem box30251_5_gram21_run : box30251_5_gram20_left.bind (run row30251Orientation.signs 1 0x2150) = box30251_5_gram21_run0 :=
  box30251_5_gram21_run0_eq

private def box30251_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram21_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
private def box30251_5_gram21_left : Option (Grid 12) := box30251_5_gram21_leftRows.map Grid.ofRows
private theorem box30251_5_gram21_left_eq : splitChild? row30251Orientation.signs box30251_5_gram21_run0 0 0 3 5 (-89116408366095) false = box30251_5_gram21_left := by decide +kernel

private def box30251_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram21_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
private def box30251_5_gram21_right : Option (Grid 12) := box30251_5_gram21_rightRows.map Grid.ofRows
private theorem box30251_5_gram21_right_eq : splitChild? row30251Orientation.signs box30251_5_gram21_run0 0 0 3 5 (-89116408366095) true = box30251_5_gram21_right := by decide +kernel

private def box30251_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram21_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530))).map Grid.toRows)
private def box30251_5_gram22_run0 : Option (Grid 12) := box30251_5_gram22_run0Rows.map Grid.ofRows
private theorem box30251_5_gram22_run0_eq : (box30251_5_gram21_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530)) = box30251_5_gram22_run0 := by decide +kernel

private theorem box30251_5_gram22_run : box30251_5_gram21_left.bind (run row30251Orientation.signs 4 0x53a7a37575a37530) = box30251_5_gram22_run0 :=
  box30251_5_gram22_run0_eq

def box30251_5_gram22 : Tree 12 := .close 4 0x53a7a37575a37530
private theorem box30251_5_gram22_checked : box30251_5_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram22_run (by decide +kernel)

private def box30251_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram21_right.bind (run row30251Orientation.signs 32 0x70657083657360a26531803175a03150612031203210a086a67370636053a0626052768132606120a083a67365738053605360527681713065738073875376813180612071a575a3a853875380536053))).map Grid.toRows)
private def box30251_5_gram23_run0 : Option (Grid 12) := box30251_5_gram23_run0Rows.map Grid.ofRows
private theorem box30251_5_gram23_run0_eq : (box30251_5_gram21_right.bind (run row30251Orientation.signs 32 0x70657083657360a26531803175a03150612031203210a086a67370636053a0626052768132606120a083a67365738053605360527681713065738073875376813180612071a575a3a853875380536053)) = box30251_5_gram23_run0 := by decide +kernel

private def box30251_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram23_run0.bind (run row30251Orientation.signs 8 0x70657083657360a26531803175a03150))).map Grid.toRows)
private def box30251_5_gram23_run32 : Option (Grid 12) := box30251_5_gram23_run32Rows.map Grid.ofRows
private theorem box30251_5_gram23_run32_eq : (box30251_5_gram23_run0.bind (run row30251Orientation.signs 8 0x70657083657360a26531803175a03150)) = box30251_5_gram23_run32 := by decide +kernel

private theorem box30251_5_gram23_run : box30251_5_gram21_right.bind (run row30251Orientation.signs 40 0x70657083657360a26531803175a03150612031203210a086a67370636053a0626052768132606120a083a67365738053605360527681713065738073875376813180612071a575a3a853875380536053) = box30251_5_gram23_run32 :=
  run_from_eq row30251Orientation.signs 32 8 0x70657083657360a26531803175a03150612031203210a086a67370636053a0626052768132606120a083a67365738053605360527681713065738073875376813180612071a575a3a853875380536053 box30251_5_gram23_run0_eq (box30251_5_gram23_run32_eq)

def box30251_5_gram23 : Tree 12 := .close 40 0x70657083657360a26531803175a03150612031203210a086a67370636053a0626052768132606120a083a67365738053605360527681713065738073875376813180612071a575a3a853875380536053
private theorem box30251_5_gram23_checked : box30251_5_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram23_run (by decide +kernel)

def box30251_5_gram21 : Tree 12 := .split 1 0x2150 3 5 (-89116408366095) box30251_5_gram22 box30251_5_gram23
private theorem box30251_5_gram21_checked : box30251_5_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram21_run box30251_5_gram21_left_eq box30251_5_gram21_right_eq box30251_5_gram22_checked box30251_5_gram23_checked

private def box30251_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram20_right.bind (run row30251Orientation.signs 4 0x53a7753053a77530))).map Grid.toRows)
private def box30251_5_gram24_run0 : Option (Grid 12) := box30251_5_gram24_run0Rows.map Grid.ofRows
private theorem box30251_5_gram24_run0_eq : (box30251_5_gram20_right.bind (run row30251Orientation.signs 4 0x53a7753053a77530)) = box30251_5_gram24_run0 := by decide +kernel

private theorem box30251_5_gram24_run : box30251_5_gram20_right.bind (run row30251Orientation.signs 4 0x53a7753053a77530) = box30251_5_gram24_run0 :=
  box30251_5_gram24_run0_eq

def box30251_5_gram24 : Tree 12 := .close 4 0x53a7753053a77530
private theorem box30251_5_gram24_checked : box30251_5_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram24_run (by decide +kernel)

def box30251_5_gram20 : Tree 12 := .split 6 0x71303180807387a375a3a853 0 5 (89116408366095) box30251_5_gram21 box30251_5_gram24
private theorem box30251_5_gram20_checked : box30251_5_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram20_run box30251_5_gram20_left_eq box30251_5_gram20_right_eq box30251_5_gram21_checked box30251_5_gram24_checked

private def box30251_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram19_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853))).map Grid.toRows)
private def box30251_5_gram25_run0 : Option (Grid 12) := box30251_5_gram25_run0Rows.map Grid.ofRows
private theorem box30251_5_gram25_run0_eq : (box30251_5_gram19_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853)) = box30251_5_gram25_run0 := by decide +kernel

private theorem box30251_5_gram25_run : box30251_5_gram19_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853) = box30251_5_gram25_run0 :=
  box30251_5_gram25_run0_eq

private def box30251_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram25_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box30251_5_gram25_left : Option (Grid 12) := box30251_5_gram25_leftRows.map Grid.ofRows
private theorem box30251_5_gram25_left_eq : splitChild? row30251Orientation.signs box30251_5_gram25_run0 0 0 0 5 (89116408366095) false = box30251_5_gram25_left := by decide +kernel

private def box30251_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram25_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box30251_5_gram25_right : Option (Grid 12) := box30251_5_gram25_rightRows.map Grid.ofRows
private theorem box30251_5_gram25_right_eq : splitChild? row30251Orientation.signs box30251_5_gram25_run0 0 0 0 5 (89116408366095) true = box30251_5_gram25_right := by decide +kernel

private def box30251_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram25_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_5_gram26_run0 : Option (Grid 12) := box30251_5_gram26_run0Rows.map Grid.ofRows
private theorem box30251_5_gram26_run0_eq : (box30251_5_gram25_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_5_gram26_run0 := by decide +kernel

private theorem box30251_5_gram26_run : box30251_5_gram25_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_5_gram26_run0 :=
  box30251_5_gram26_run0_eq

private def box30251_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram26_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
private def box30251_5_gram26_left : Option (Grid 12) := box30251_5_gram26_leftRows.map Grid.ofRows
private theorem box30251_5_gram26_left_eq : splitChild? row30251Orientation.signs box30251_5_gram26_run0 0 0 3 5 (-89116408366095) false = box30251_5_gram26_left := by decide +kernel

private def box30251_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram26_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
private def box30251_5_gram26_right : Option (Grid 12) := box30251_5_gram26_rightRows.map Grid.ofRows
private theorem box30251_5_gram26_right_eq : splitChild? row30251Orientation.signs box30251_5_gram26_run0 0 0 3 5 (-89116408366095) true = box30251_5_gram26_right := by decide +kernel

private def box30251_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram26_left.bind (run row30251Orientation.signs 15 0xa08380738753a062a65275a0a8706520a0838073a8538753805360537530))).map Grid.toRows)
private def box30251_5_gram27_run0 : Option (Grid 12) := box30251_5_gram27_run0Rows.map Grid.ofRows
private theorem box30251_5_gram27_run0_eq : (box30251_5_gram26_left.bind (run row30251Orientation.signs 15 0xa08380738753a062a65275a0a8706520a0838073a8538753805360537530)) = box30251_5_gram27_run0 := by decide +kernel

private theorem box30251_5_gram27_run : box30251_5_gram26_left.bind (run row30251Orientation.signs 15 0xa08380738753a062a65275a0a8706520a0838073a8538753805360537530) = box30251_5_gram27_run0 :=
  box30251_5_gram27_run0_eq

def box30251_5_gram27 : Tree 12 := .close 15 0xa08380738753a062a65275a0a8706520a0838073a8538753805360537530
private theorem box30251_5_gram27_checked : box30251_5_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram27_run (by decide +kernel)

private def box30251_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram26_right.bind (run row30251Orientation.signs 16 0x206360a260523210a083a6736573807387533180765075a38073a85387536053))).map Grid.toRows)
private def box30251_5_gram28_run0 : Option (Grid 12) := box30251_5_gram28_run0Rows.map Grid.ofRows
private theorem box30251_5_gram28_run0_eq : (box30251_5_gram26_right.bind (run row30251Orientation.signs 16 0x206360a260523210a083a6736573807387533180765075a38073a85387536053)) = box30251_5_gram28_run0 := by decide +kernel

private theorem box30251_5_gram28_run : box30251_5_gram26_right.bind (run row30251Orientation.signs 16 0x206360a260523210a083a6736573807387533180765075a38073a85387536053) = box30251_5_gram28_run0 :=
  box30251_5_gram28_run0_eq

def box30251_5_gram28 : Tree 12 := .close 16 0x206360a260523210a083a6736573807387533180765075a38073a85387536053
private theorem box30251_5_gram28_checked : box30251_5_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram28_run (by decide +kernel)

def box30251_5_gram26 : Tree 12 := .split 2 0xa0522150 3 5 (-89116408366095) box30251_5_gram27 box30251_5_gram28
private theorem box30251_5_gram26_checked : box30251_5_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram26_run box30251_5_gram26_left_eq box30251_5_gram26_right_eq box30251_5_gram27_checked box30251_5_gram28_checked

private def box30251_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram25_right.bind (run row30251Orientation.signs 22 0xa08380737063a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530))).map Grid.toRows)
private def box30251_5_gram29_run0 : Option (Grid 12) := box30251_5_gram29_run0Rows.map Grid.ofRows
private theorem box30251_5_gram29_run0_eq : (box30251_5_gram25_right.bind (run row30251Orientation.signs 22 0xa08380737063a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530)) = box30251_5_gram29_run0 := by decide +kernel

private theorem box30251_5_gram29_run : box30251_5_gram25_right.bind (run row30251Orientation.signs 22 0xa08380737063a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530) = box30251_5_gram29_run0 :=
  box30251_5_gram29_run0_eq

def box30251_5_gram29 : Tree 12 := .close 22 0xa08380737063a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530
private theorem box30251_5_gram29_checked : box30251_5_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram29_run (by decide +kernel)

def box30251_5_gram25 : Tree 12 := .split 9 0xa673713031807683a0838073875375a3a853 0 5 (89116408366095) box30251_5_gram26 box30251_5_gram29
private theorem box30251_5_gram25_checked : box30251_5_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram25_run box30251_5_gram25_left_eq box30251_5_gram25_right_eq box30251_5_gram26_checked box30251_5_gram29_checked

def box30251_5_gram19 : Tree 12 := .split 1 0x8053 3 10 (-159249262494504) box30251_5_gram20 box30251_5_gram25
private theorem box30251_5_gram19_checked : box30251_5_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram19_run box30251_5_gram19_left_eq box30251_5_gram19_right_eq box30251_5_gram20_checked box30251_5_gram25_checked

private theorem box30251_5_gram30_run : box30251_5_gram18_right.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram18_right :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram18_right

private def box30251_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram18_right 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box30251_5_gram30_left : Option (Grid 12) := box30251_5_gram30_leftRows.map Grid.ofRows
private theorem box30251_5_gram30_left_eq : splitChild? row30251Orientation.signs box30251_5_gram18_right 0 0 3 10 (-159249262494504) false = box30251_5_gram30_left := by decide +kernel

private def box30251_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram18_right 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box30251_5_gram30_right : Option (Grid 12) := box30251_5_gram30_rightRows.map Grid.ofRows
private theorem box30251_5_gram30_right_eq : splitChild? row30251Orientation.signs box30251_5_gram18_right 0 0 3 10 (-159249262494504) true = box30251_5_gram30_right := by decide +kernel

private def box30251_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram30_left.bind (run row30251Orientation.signs 12 0x7130318084a58753805353a7768375837183807387a3a853))).map Grid.toRows)
private def box30251_5_gram31_run0 : Option (Grid 12) := box30251_5_gram31_run0Rows.map Grid.ofRows
private theorem box30251_5_gram31_run0_eq : (box30251_5_gram30_left.bind (run row30251Orientation.signs 12 0x7130318084a58753805353a7768375837183807387a3a853)) = box30251_5_gram31_run0 := by decide +kernel

private theorem box30251_5_gram31_run : box30251_5_gram30_left.bind (run row30251Orientation.signs 12 0x7130318084a58753805353a7768375837183807387a3a853) = box30251_5_gram31_run0 :=
  box30251_5_gram31_run0_eq

private def box30251_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram31_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box30251_5_gram31_left : Option (Grid 12) := box30251_5_gram31_leftRows.map Grid.ofRows
private theorem box30251_5_gram31_left_eq : splitChild? row30251Orientation.signs box30251_5_gram31_run0 0 0 0 5 (89116408366095) false = box30251_5_gram31_left := by decide +kernel

private def box30251_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram31_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box30251_5_gram31_right : Option (Grid 12) := box30251_5_gram31_rightRows.map Grid.ofRows
private theorem box30251_5_gram31_right_eq : splitChild? row30251Orientation.signs box30251_5_gram31_run0 0 0 0 5 (89116408366095) true = box30251_5_gram31_right := by decide +kernel

private def box30251_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram31_left.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_5_gram32_run0 : Option (Grid 12) := box30251_5_gram32_run0Rows.map Grid.ofRows
private theorem box30251_5_gram32_run0_eq : (box30251_5_gram31_left.bind (run row30251Orientation.signs 1 0x2150)) = box30251_5_gram32_run0 := by decide +kernel

private theorem box30251_5_gram32_run : box30251_5_gram31_left.bind (run row30251Orientation.signs 1 0x2150) = box30251_5_gram32_run0 :=
  box30251_5_gram32_run0_eq

private def box30251_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram32_run0 0 0 3 10 (-182626880537307) false).map Grid.toRows)
private def box30251_5_gram32_left : Option (Grid 12) := box30251_5_gram32_leftRows.map Grid.ofRows
private theorem box30251_5_gram32_left_eq : splitChild? row30251Orientation.signs box30251_5_gram32_run0 0 0 3 10 (-182626880537307) false = box30251_5_gram32_left := by decide +kernel

private def box30251_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram32_run0 0 0 3 10 (-182626880537307) true).map Grid.toRows)
private def box30251_5_gram32_right : Option (Grid 12) := box30251_5_gram32_rightRows.map Grid.ofRows
private theorem box30251_5_gram32_right_eq : splitChild? row30251Orientation.signs box30251_5_gram32_run0 0 0 3 10 (-182626880537307) true = box30251_5_gram32_right := by decide +kernel

private def box30251_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram32_left.bind (run row30251Orientation.signs 32 0x61206187608771867086618571a4a18487a3708365738753805360a261526052768171a0612074a853a76087a37571a475a3a083a67365738073a85380537681612084a975a874a853a76087a985a18487a3a853))).map Grid.toRows)
private def box30251_5_gram33_run0 : Option (Grid 12) := box30251_5_gram33_run0Rows.map Grid.ofRows
private theorem box30251_5_gram33_run0_eq : (box30251_5_gram32_left.bind (run row30251Orientation.signs 32 0x61206187608771867086618571a4a18487a3708365738753805360a261526052768171a0612074a853a76087a37571a475a3a083a67365738073a85380537681612084a975a874a853a76087a985a18487a3a853)) = box30251_5_gram33_run0 := by decide +kernel

private def box30251_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram33_run0.bind (run row30251Orientation.signs 10 0x61206187608771867086618571a4a18487a37083))).map Grid.toRows)
private def box30251_5_gram33_run32 : Option (Grid 12) := box30251_5_gram33_run32Rows.map Grid.ofRows
private theorem box30251_5_gram33_run32_eq : (box30251_5_gram33_run0.bind (run row30251Orientation.signs 10 0x61206187608771867086618571a4a18487a37083)) = box30251_5_gram33_run32 := by decide +kernel

private theorem box30251_5_gram33_run : box30251_5_gram32_left.bind (run row30251Orientation.signs 42 0x61206187608771867086618571a4a18487a3708365738753805360a261526052768171a0612074a853a76087a37571a475a3a083a67365738073a85380537681612084a975a874a853a76087a985a18487a3a853) = box30251_5_gram33_run32 :=
  run_from_eq row30251Orientation.signs 32 10 0x61206187608771867086618571a4a18487a3708365738753805360a261526052768171a0612074a853a76087a37571a475a3a083a67365738073a85380537681612084a975a874a853a76087a985a18487a3a853 box30251_5_gram33_run0_eq (box30251_5_gram33_run32_eq)

def box30251_5_gram33 : Tree 12 := .close 42 0x61206187608771867086618571a4a18487a3708365738753805360a261526052768171a0612074a853a76087a37571a475a3a083a67365738073a85380537681612084a975a874a853a76087a985a18487a3a853
private theorem box30251_5_gram33_checked : box30251_5_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram33_run (by decide +kernel)

private def box30251_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram32_right.bind (run row30251Orientation.signs 32 0x86a0a670a8607650a62065206087a0867086807660a2a062806260527681a6206120608775a3a083a67365738073875380537681a051612053a7608771a5a18487a375a3a853))).map Grid.toRows)
private def box30251_5_gram34_run0 : Option (Grid 12) := box30251_5_gram34_run0Rows.map Grid.ofRows
private theorem box30251_5_gram34_run0_eq : (box30251_5_gram32_right.bind (run row30251Orientation.signs 32 0x86a0a670a8607650a62065206087a0867086807660a2a062806260527681a6206120608775a3a083a67365738073875380537681a051612053a7608771a5a18487a375a3a853)) = box30251_5_gram34_run0 := by decide +kernel

private def box30251_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram34_run0.bind (run row30251Orientation.signs 3 0x86a0a670a860))).map Grid.toRows)
private def box30251_5_gram34_run32 : Option (Grid 12) := box30251_5_gram34_run32Rows.map Grid.ofRows
private theorem box30251_5_gram34_run32_eq : (box30251_5_gram34_run0.bind (run row30251Orientation.signs 3 0x86a0a670a860)) = box30251_5_gram34_run32 := by decide +kernel

private theorem box30251_5_gram34_run : box30251_5_gram32_right.bind (run row30251Orientation.signs 35 0x86a0a670a8607650a62065206087a0867086807660a2a062806260527681a6206120608775a3a083a67365738073875380537681a051612053a7608771a5a18487a375a3a853) = box30251_5_gram34_run32 :=
  run_from_eq row30251Orientation.signs 32 3 0x86a0a670a8607650a62065206087a0867086807660a2a062806260527681a6206120608775a3a083a67365738073875380537681a051612053a7608771a5a18487a375a3a853 box30251_5_gram34_run0_eq (box30251_5_gram34_run32_eq)

def box30251_5_gram34 : Tree 12 := .close 35 0x86a0a670a8607650a62065206087a0867086807660a2a062806260527681a6206120608775a3a083a67365738073875380537681a051612053a7608771a5a18487a375a3a853
private theorem box30251_5_gram34_checked : box30251_5_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram34_run (by decide +kernel)

def box30251_5_gram32 : Tree 12 := .split 1 0x2150 3 10 (-182626880537307) box30251_5_gram33 box30251_5_gram34
private theorem box30251_5_gram32_checked : box30251_5_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram32_run box30251_5_gram32_left_eq box30251_5_gram32_right_eq box30251_5_gram33_checked box30251_5_gram34_checked

private def box30251_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram31_right.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_5_gram35_run0 : Option (Grid 12) := box30251_5_gram35_run0Rows.map Grid.ofRows
private theorem box30251_5_gram35_run0_eq : (box30251_5_gram31_right.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_5_gram35_run0 := by decide +kernel

private theorem box30251_5_gram35_run : box30251_5_gram31_right.bind (run row30251Orientation.signs 2 0x32102150) = box30251_5_gram35_run0 :=
  box30251_5_gram35_run0_eq

private def box30251_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram35_run0 0 0 3 10 (-182626880537307) false).map Grid.toRows)
private def box30251_5_gram35_left : Option (Grid 12) := box30251_5_gram35_leftRows.map Grid.ofRows
private theorem box30251_5_gram35_left_eq : splitChild? row30251Orientation.signs box30251_5_gram35_run0 0 0 3 10 (-182626880537307) false = box30251_5_gram35_left := by decide +kernel

private def box30251_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram35_run0 0 0 3 10 (-182626880537307) true).map Grid.toRows)
private def box30251_5_gram35_right : Option (Grid 12) := box30251_5_gram35_rightRows.map Grid.ofRows
private theorem box30251_5_gram35_right_eq : splitChild? row30251Orientation.signs box30251_5_gram35_run0 0 0 3 10 (-182626880537307) true = box30251_5_gram35_right := by decide +kernel

private def box30251_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram35_left.bind (run row30251Orientation.signs 21 0xa053a0625062605253a76087a37575a3a0837083a6736573807380537681612075a853a7608787a3a853))).map Grid.toRows)
private def box30251_5_gram36_run0 : Option (Grid 12) := box30251_5_gram36_run0Rows.map Grid.ofRows
private theorem box30251_5_gram36_run0_eq : (box30251_5_gram35_left.bind (run row30251Orientation.signs 21 0xa053a0625062605253a76087a37575a3a0837083a6736573807380537681612075a853a7608787a3a853)) = box30251_5_gram36_run0 := by decide +kernel

private theorem box30251_5_gram36_run : box30251_5_gram35_left.bind (run row30251Orientation.signs 21 0xa053a0625062605253a76087a37575a3a0837083a6736573807380537681612075a853a7608787a3a853) = box30251_5_gram36_run0 :=
  box30251_5_gram36_run0_eq

def box30251_5_gram36 : Tree 12 := .close 21 0xa053a0625062605253a76087a37575a3a0837083a6736573807380537681612075a853a7608787a3a853
private theorem box30251_5_gram36_checked : box30251_5_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram36_run (by decide +kernel)

private def box30251_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram35_right.bind (run row30251Orientation.signs 8 0x30626052657376816120608787a375a3))).map Grid.toRows)
private def box30251_5_gram37_run0 : Option (Grid 12) := box30251_5_gram37_run0Rows.map Grid.ofRows
private theorem box30251_5_gram37_run0_eq : (box30251_5_gram35_right.bind (run row30251Orientation.signs 8 0x30626052657376816120608787a375a3)) = box30251_5_gram37_run0 := by decide +kernel

private theorem box30251_5_gram37_run : box30251_5_gram35_right.bind (run row30251Orientation.signs 8 0x30626052657376816120608787a375a3) = box30251_5_gram37_run0 :=
  box30251_5_gram37_run0_eq

def box30251_5_gram37 : Tree 12 := .close 8 0x30626052657376816120608787a375a3
private theorem box30251_5_gram37_checked : box30251_5_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram37_run (by decide +kernel)

def box30251_5_gram35 : Tree 12 := .split 2 0x32102150 3 10 (-182626880537307) box30251_5_gram36 box30251_5_gram37
private theorem box30251_5_gram35_checked : box30251_5_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram35_run box30251_5_gram35_left_eq box30251_5_gram35_right_eq box30251_5_gram36_checked box30251_5_gram37_checked

def box30251_5_gram31 : Tree 12 := .split 12 0x7130318084a58753805353a7768375837183807387a3a853 0 5 (89116408366095) box30251_5_gram32 box30251_5_gram35
private theorem box30251_5_gram31_checked : box30251_5_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram31_run box30251_5_gram31_left_eq box30251_5_gram31_right_eq box30251_5_gram32_checked box30251_5_gram35_checked

private def box30251_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram30_right.bind (run row30251Orientation.signs 2 0x87a375a3))).map Grid.toRows)
private def box30251_5_gram38_run0 : Option (Grid 12) := box30251_5_gram38_run0Rows.map Grid.ofRows
private theorem box30251_5_gram38_run0_eq : (box30251_5_gram30_right.bind (run row30251Orientation.signs 2 0x87a375a3)) = box30251_5_gram38_run0 := by decide +kernel

private theorem box30251_5_gram38_run : box30251_5_gram30_right.bind (run row30251Orientation.signs 2 0x87a375a3) = box30251_5_gram38_run0 :=
  box30251_5_gram38_run0_eq

private def box30251_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram38_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box30251_5_gram38_left : Option (Grid 12) := box30251_5_gram38_leftRows.map Grid.ofRows
private theorem box30251_5_gram38_left_eq : splitChild? row30251Orientation.signs box30251_5_gram38_run0 0 0 0 5 (89116408366095) false = box30251_5_gram38_left := by decide +kernel

private def box30251_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram38_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box30251_5_gram38_right : Option (Grid 12) := box30251_5_gram38_rightRows.map Grid.ofRows
private theorem box30251_5_gram38_right_eq : splitChild? row30251Orientation.signs box30251_5_gram38_run0 0 0 0 5 (89116408366095) true = box30251_5_gram38_right := by decide +kernel

private def box30251_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram38_left.bind (run row30251Orientation.signs 4 0x7650603232102150))).map Grid.toRows)
private def box30251_5_gram39_run0 : Option (Grid 12) := box30251_5_gram39_run0Rows.map Grid.ofRows
private theorem box30251_5_gram39_run0_eq : (box30251_5_gram38_left.bind (run row30251Orientation.signs 4 0x7650603232102150)) = box30251_5_gram39_run0 := by decide +kernel

private theorem box30251_5_gram39_run : box30251_5_gram38_left.bind (run row30251Orientation.signs 4 0x7650603232102150) = box30251_5_gram39_run0 :=
  box30251_5_gram39_run0_eq

private def box30251_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram39_run0 0 0 3 5 (-42361172280489) false).map Grid.toRows)
private def box30251_5_gram39_left : Option (Grid 12) := box30251_5_gram39_leftRows.map Grid.ofRows
private theorem box30251_5_gram39_left_eq : splitChild? row30251Orientation.signs box30251_5_gram39_run0 0 0 3 5 (-42361172280489) false = box30251_5_gram39_left := by decide +kernel

private def box30251_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram39_run0 0 0 3 5 (-42361172280489) true).map Grid.toRows)
private def box30251_5_gram39_right : Option (Grid 12) := box30251_5_gram39_rightRows.map Grid.ofRows
private theorem box30251_5_gram39_right_eq : splitChild? row30251Orientation.signs box30251_5_gram39_run0 0 0 3 5 (-42361172280489) true = box30251_5_gram39_right := by decide +kernel

private def box30251_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram39_left.bind (run row30251Orientation.signs 22 0xa053a0626032a0513260a083806360a26052a083a6736573807387537650a12075a3a0838073a85387538053))).map Grid.toRows)
private def box30251_5_gram40_run0 : Option (Grid 12) := box30251_5_gram40_run0Rows.map Grid.ofRows
private theorem box30251_5_gram40_run0_eq : (box30251_5_gram39_left.bind (run row30251Orientation.signs 22 0xa053a0626032a0513260a083806360a26052a083a6736573807387537650a12075a3a0838073a85387538053)) = box30251_5_gram40_run0 := by decide +kernel

private theorem box30251_5_gram40_run : box30251_5_gram39_left.bind (run row30251Orientation.signs 22 0xa053a0626032a0513260a083806360a26052a083a6736573807387537650a12075a3a0838073a85387538053) = box30251_5_gram40_run0 :=
  box30251_5_gram40_run0_eq

def box30251_5_gram40 : Tree 12 := .close 22 0xa053a0626032a0513260a083806360a26052a083a6736573807387537650a12075a3a0838073a85387538053
private theorem box30251_5_gram40_checked : box30251_5_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram40_run (by decide +kernel)

private def box30251_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram39_right.bind (run row30251Orientation.signs 6 0x605260323250321031856573))).map Grid.toRows)
private def box30251_5_gram41_run0 : Option (Grid 12) := box30251_5_gram41_run0Rows.map Grid.ofRows
private theorem box30251_5_gram41_run0_eq : (box30251_5_gram39_right.bind (run row30251Orientation.signs 6 0x605260323250321031856573)) = box30251_5_gram41_run0 := by decide +kernel

private theorem box30251_5_gram41_run : box30251_5_gram39_right.bind (run row30251Orientation.signs 6 0x605260323250321031856573) = box30251_5_gram41_run0 :=
  box30251_5_gram41_run0_eq

def box30251_5_gram41 : Tree 12 := .close 6 0x605260323250321031856573
private theorem box30251_5_gram41_checked : box30251_5_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram41_run (by decide +kernel)

def box30251_5_gram39 : Tree 12 := .split 4 0x7650603232102150 3 5 (-42361172280489) box30251_5_gram40 box30251_5_gram41
private theorem box30251_5_gram39_checked : box30251_5_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram39_run box30251_5_gram39_left_eq box30251_5_gram39_right_eq box30251_5_gram40_checked box30251_5_gram41_checked

private def box30251_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram38_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_5_gram42_run0 : Option (Grid 12) := box30251_5_gram42_run0Rows.map Grid.ofRows
private theorem box30251_5_gram42_run0_eq : (box30251_5_gram38_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_5_gram42_run0 := by decide +kernel

private theorem box30251_5_gram42_run : box30251_5_gram38_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_5_gram42_run0 :=
  box30251_5_gram42_run0_eq

private def box30251_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram42_run0 0 0 3 5 (-42361172280489) false).map Grid.toRows)
private def box30251_5_gram42_left : Option (Grid 12) := box30251_5_gram42_leftRows.map Grid.ofRows
private theorem box30251_5_gram42_left_eq : splitChild? row30251Orientation.signs box30251_5_gram42_run0 0 0 3 5 (-42361172280489) false = box30251_5_gram42_left := by decide +kernel

private def box30251_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram42_run0 0 0 3 5 (-42361172280489) true).map Grid.toRows)
private def box30251_5_gram42_right : Option (Grid 12) := box30251_5_gram42_rightRows.map Grid.ofRows
private theorem box30251_5_gram42_right_eq : splitChild? row30251Orientation.signs box30251_5_gram42_run0 0 0 3 5 (-42361172280489) true = box30251_5_gram42_right := by decide +kernel

private def box30251_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram42_left.bind (run row30251Orientation.signs 27 0x86a0a620a083a6738063a06260527681a0517130a120a083a67365738073875331807650612071a575a38073a8538753615380536053))).map Grid.toRows)
private def box30251_5_gram43_run0 : Option (Grid 12) := box30251_5_gram43_run0Rows.map Grid.ofRows
private theorem box30251_5_gram43_run0_eq : (box30251_5_gram42_left.bind (run row30251Orientation.signs 27 0x86a0a620a083a6738063a06260527681a0517130a120a083a67365738073875331807650612071a575a38073a8538753615380536053)) = box30251_5_gram43_run0 := by decide +kernel

private theorem box30251_5_gram43_run : box30251_5_gram42_left.bind (run row30251Orientation.signs 27 0x86a0a620a083a6738063a06260527681a0517130a120a083a67365738073875331807650612071a575a38073a8538753615380536053) = box30251_5_gram43_run0 :=
  box30251_5_gram43_run0_eq

def box30251_5_gram43 : Tree 12 := .close 27 0x86a0a620a083a6738063a06260527681a0517130a120a083a67365738073875331807650612071a575a38073a8538753615380536053
private theorem box30251_5_gram43_checked : box30251_5_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram43_run (by decide +kernel)

private def box30251_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram42_right.bind (run row30251Orientation.signs 17 0x2051503121305320312032a7726332707650725032107285318575a3608387538053))).map Grid.toRows)
private def box30251_5_gram44_run0 : Option (Grid 12) := box30251_5_gram44_run0Rows.map Grid.ofRows
private theorem box30251_5_gram44_run0_eq : (box30251_5_gram42_right.bind (run row30251Orientation.signs 17 0x2051503121305320312032a7726332707650725032107285318575a3608387538053)) = box30251_5_gram44_run0 := by decide +kernel

private theorem box30251_5_gram44_run : box30251_5_gram42_right.bind (run row30251Orientation.signs 17 0x2051503121305320312032a7726332707650725032107285318575a3608387538053) = box30251_5_gram44_run0 :=
  box30251_5_gram44_run0_eq

def box30251_5_gram44 : Tree 12 := .close 17 0x2051503121305320312032a7726332707650725032107285318575a3608387538053
private theorem box30251_5_gram44_checked : box30251_5_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram44_run (by decide +kernel)

def box30251_5_gram42 : Tree 12 := .split 1 0x2150 3 5 (-42361172280489) box30251_5_gram43 box30251_5_gram44
private theorem box30251_5_gram42_checked : box30251_5_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram42_run box30251_5_gram42_left_eq box30251_5_gram42_right_eq box30251_5_gram43_checked box30251_5_gram44_checked

def box30251_5_gram38 : Tree 12 := .split 2 0x87a375a3 0 5 (89116408366095) box30251_5_gram39 box30251_5_gram42
private theorem box30251_5_gram38_checked : box30251_5_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram38_run box30251_5_gram38_left_eq box30251_5_gram38_right_eq box30251_5_gram39_checked box30251_5_gram42_checked

def box30251_5_gram30 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box30251_5_gram31 box30251_5_gram38
private theorem box30251_5_gram30_checked : box30251_5_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram30_run box30251_5_gram30_left_eq box30251_5_gram30_right_eq box30251_5_gram31_checked box30251_5_gram38_checked

def box30251_5_gram18 : Tree 12 := .split 0 0x0 3 5 (-65738790323292) box30251_5_gram19 box30251_5_gram30
private theorem box30251_5_gram18_checked : box30251_5_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram18_run box30251_5_gram18_left_eq box30251_5_gram18_right_eq box30251_5_gram19_checked box30251_5_gram30_checked

def box30251_5_gram8 : Tree 12 := .split 0 0x0 0 5 (65738790323292) box30251_5_gram9 box30251_5_gram18
private theorem box30251_5_gram8_checked : box30251_5_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram8_run box30251_5_gram8_left_eq box30251_5_gram8_right_eq box30251_5_gram9_checked box30251_5_gram18_checked

private def box30251_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram7_right.bind (run row30251Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30251_5_gram45_run0 : Option (Grid 12) := box30251_5_gram45_run0Rows.map Grid.ofRows
private theorem box30251_5_gram45_run0_eq : (box30251_5_gram7_right.bind (run row30251Orientation.signs 1 0xa073)) = box30251_5_gram45_run0 := by decide +kernel

private theorem box30251_5_gram45_run : box30251_5_gram7_right.bind (run row30251Orientation.signs 1 0xa073) = box30251_5_gram45_run0 :=
  box30251_5_gram45_run0_eq

private def box30251_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram45_run0 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box30251_5_gram45_left : Option (Grid 12) := box30251_5_gram45_leftRows.map Grid.ofRows
private theorem box30251_5_gram45_left_eq : splitChild? row30251Orientation.signs box30251_5_gram45_run0 0 0 0 5 (65738790323292) false = box30251_5_gram45_left := by decide +kernel

private def box30251_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram45_run0 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box30251_5_gram45_right : Option (Grid 12) := box30251_5_gram45_rightRows.map Grid.ofRows
private theorem box30251_5_gram45_right_eq : splitChild? row30251Orientation.signs box30251_5_gram45_run0 0 0 0 5 (65738790323292) true = box30251_5_gram45_right := by decide +kernel

private def box30251_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram45_left.bind (run row30251Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30251_5_gram46_run0 : Option (Grid 12) := box30251_5_gram46_run0Rows.map Grid.ofRows
private theorem box30251_5_gram46_run0_eq : (box30251_5_gram45_left.bind (run row30251Orientation.signs 1 0xa052)) = box30251_5_gram46_run0 := by decide +kernel

private theorem box30251_5_gram46_run : box30251_5_gram45_left.bind (run row30251Orientation.signs 1 0xa052) = box30251_5_gram46_run0 :=
  box30251_5_gram46_run0_eq

private def box30251_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram46_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram46_left : Option (Grid 12) := box30251_5_gram46_leftRows.map Grid.ofRows
private theorem box30251_5_gram46_left_eq : splitChild? row30251Orientation.signs box30251_5_gram46_run0 0 0 3 5 (-65738790323292) false = box30251_5_gram46_left := by decide +kernel

private def box30251_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram46_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram46_right : Option (Grid 12) := box30251_5_gram46_rightRows.map Grid.ofRows
private theorem box30251_5_gram46_right_eq : splitChild? row30251Orientation.signs box30251_5_gram46_run0 0 0 3 5 (-65738790323292) true = box30251_5_gram46_right := by decide +kernel

private def box30251_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram46_left.bind (run row30251Orientation.signs 17 0x802121505021215050212150a85250212150826565825021215082a5a85350212150))).map Grid.toRows)
private def box30251_5_gram47_run0 : Option (Grid 12) := box30251_5_gram47_run0Rows.map Grid.ofRows
private theorem box30251_5_gram47_run0_eq : (box30251_5_gram46_left.bind (run row30251Orientation.signs 17 0x802121505021215050212150a85250212150826565825021215082a5a85350212150)) = box30251_5_gram47_run0 := by decide +kernel

private theorem box30251_5_gram47_run : box30251_5_gram46_left.bind (run row30251Orientation.signs 17 0x802121505021215050212150a85250212150826565825021215082a5a85350212150) = box30251_5_gram47_run0 :=
  box30251_5_gram47_run0_eq

private def box30251_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram47_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram47_left : Option (Grid 12) := box30251_5_gram47_leftRows.map Grid.ofRows
private theorem box30251_5_gram47_left_eq : splitChild? row30251Orientation.signs box30251_5_gram47_run0 0 0 3 10 (-65738790323292) false = box30251_5_gram47_left := by decide +kernel

private def box30251_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram47_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram47_right : Option (Grid 12) := box30251_5_gram47_rightRows.map Grid.ofRows
private theorem box30251_5_gram47_right_eq : splitChild? row30251Orientation.signs box30251_5_gram47_run0 0 0 3 10 (-65738790323292) true = box30251_5_gram47_right := by decide +kernel

private def box30251_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram47_left.bind (run row30251Orientation.signs 10 0xa870a8508750873087a375a380a3a083a853a053))).map Grid.toRows)
private def box30251_5_gram48_run0 : Option (Grid 12) := box30251_5_gram48_run0Rows.map Grid.ofRows
private theorem box30251_5_gram48_run0_eq : (box30251_5_gram47_left.bind (run row30251Orientation.signs 10 0xa870a8508750873087a375a380a3a083a853a053)) = box30251_5_gram48_run0 := by decide +kernel

private theorem box30251_5_gram48_run : box30251_5_gram47_left.bind (run row30251Orientation.signs 10 0xa870a8508750873087a375a380a3a083a853a053) = box30251_5_gram48_run0 :=
  box30251_5_gram48_run0_eq

def box30251_5_gram48 : Tree 12 := .close 10 0xa870a8508750873087a375a380a3a083a853a053
private theorem box30251_5_gram48_checked : box30251_5_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram48_run (by decide +kernel)

private def box30251_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram47_right.bind (run row30251Orientation.signs 3 0x70a575a3a083))).map Grid.toRows)
private def box30251_5_gram49_run0 : Option (Grid 12) := box30251_5_gram49_run0Rows.map Grid.ofRows
private theorem box30251_5_gram49_run0_eq : (box30251_5_gram47_right.bind (run row30251Orientation.signs 3 0x70a575a3a083)) = box30251_5_gram49_run0 := by decide +kernel

private theorem box30251_5_gram49_run : box30251_5_gram47_right.bind (run row30251Orientation.signs 3 0x70a575a3a083) = box30251_5_gram49_run0 :=
  box30251_5_gram49_run0_eq

def box30251_5_gram49 : Tree 12 := .close 3 0x70a575a3a083
private theorem box30251_5_gram49_checked : box30251_5_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram49_run (by decide +kernel)

def box30251_5_gram47 : Tree 12 := .split 17 0x802121505021215050212150a85250212150826565825021215082a5a85350212150 3 10 (-65738790323292) box30251_5_gram48 box30251_5_gram49
private theorem box30251_5_gram47_checked : box30251_5_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram46_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram47_run box30251_5_gram47_left_eq box30251_5_gram47_right_eq box30251_5_gram48_checked box30251_5_gram49_checked

private def box30251_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram46_right.bind (run row30251Orientation.signs 13 0x53213150312032103152502132a0a37021503210a05350212150))).map Grid.toRows)
private def box30251_5_gram50_run0 : Option (Grid 12) := box30251_5_gram50_run0Rows.map Grid.ofRows
private theorem box30251_5_gram50_run0_eq : (box30251_5_gram46_right.bind (run row30251Orientation.signs 13 0x53213150312032103152502132a0a37021503210a05350212150)) = box30251_5_gram50_run0 := by decide +kernel

private theorem box30251_5_gram50_run : box30251_5_gram46_right.bind (run row30251Orientation.signs 13 0x53213150312032103152502132a0a37021503210a05350212150) = box30251_5_gram50_run0 :=
  box30251_5_gram50_run0_eq

def box30251_5_gram50 : Tree 12 := .close 13 0x53213150312032103152502132a0a37021503210a05350212150
private theorem box30251_5_gram50_checked : box30251_5_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram50_run (by decide +kernel)

def box30251_5_gram46 : Tree 12 := .split 1 0xa052 3 5 (-65738790323292) box30251_5_gram47 box30251_5_gram50
private theorem box30251_5_gram46_checked : box30251_5_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram46_run box30251_5_gram46_left_eq box30251_5_gram46_right_eq box30251_5_gram47_checked box30251_5_gram50_checked

private def box30251_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram45_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_5_gram51_run0 : Option (Grid 12) := box30251_5_gram51_run0Rows.map Grid.ofRows
private theorem box30251_5_gram51_run0_eq : (box30251_5_gram45_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_5_gram51_run0 := by decide +kernel

private theorem box30251_5_gram51_run : box30251_5_gram45_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_5_gram51_run0 :=
  box30251_5_gram51_run0_eq

private def box30251_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram51_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram51_left : Option (Grid 12) := box30251_5_gram51_leftRows.map Grid.ofRows
private theorem box30251_5_gram51_left_eq : splitChild? row30251Orientation.signs box30251_5_gram51_run0 0 0 3 5 (-65738790323292) false = box30251_5_gram51_left := by decide +kernel

private def box30251_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram51_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram51_right : Option (Grid 12) := box30251_5_gram51_rightRows.map Grid.ofRows
private theorem box30251_5_gram51_right_eq : splitChild? row30251Orientation.signs box30251_5_gram51_run0 0 0 3 5 (-65738790323292) true = box30251_5_gram51_right := by decide +kernel

private def box30251_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram51_left.bind (run row30251Orientation.signs 8 0xa652a051a1826120a853615380536053))).map Grid.toRows)
private def box30251_5_gram52_run0 : Option (Grid 12) := box30251_5_gram52_run0Rows.map Grid.ofRows
private theorem box30251_5_gram52_run0_eq : (box30251_5_gram51_left.bind (run row30251Orientation.signs 8 0xa652a051a1826120a853615380536053)) = box30251_5_gram52_run0 := by decide +kernel

private theorem box30251_5_gram52_run : box30251_5_gram51_left.bind (run row30251Orientation.signs 8 0xa652a051a1826120a853615380536053) = box30251_5_gram52_run0 :=
  box30251_5_gram52_run0_eq

private def box30251_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram52_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram52_left : Option (Grid 12) := box30251_5_gram52_leftRows.map Grid.ofRows
private theorem box30251_5_gram52_left_eq : splitChild? row30251Orientation.signs box30251_5_gram52_run0 0 0 3 10 (-65738790323292) false = box30251_5_gram52_left := by decide +kernel

private def box30251_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram52_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram52_right : Option (Grid 12) := box30251_5_gram52_rightRows.map Grid.ofRows
private theorem box30251_5_gram52_right_eq : splitChild? row30251Orientation.signs box30251_5_gram52_run0 0 0 3 10 (-65738790323292) true = box30251_5_gram52_right := by decide +kernel

private def box30251_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram52_left.bind (run row30251Orientation.signs 24 0xa870a850873080a3a0626032321031a5a6737680a18680a3a673a852a652768080a56582a051a18682a587a3a673a853))).map Grid.toRows)
private def box30251_5_gram53_run0 : Option (Grid 12) := box30251_5_gram53_run0Rows.map Grid.ofRows
private theorem box30251_5_gram53_run0_eq : (box30251_5_gram52_left.bind (run row30251Orientation.signs 24 0xa870a850873080a3a0626032321031a5a6737680a18680a3a673a852a652768080a56582a051a18682a587a3a673a853)) = box30251_5_gram53_run0 := by decide +kernel

private theorem box30251_5_gram53_run : box30251_5_gram52_left.bind (run row30251Orientation.signs 24 0xa870a850873080a3a0626032321031a5a6737680a18680a3a673a852a652768080a56582a051a18682a587a3a673a853) = box30251_5_gram53_run0 :=
  box30251_5_gram53_run0_eq

def box30251_5_gram53 : Tree 12 := .close 24 0xa870a850873080a3a0626032321031a5a6737680a18680a3a673a852a652768080a56582a051a18682a587a3a673a853
private theorem box30251_5_gram53_checked : box30251_5_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram53_run (by decide +kernel)

private def box30251_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram52_right.bind (run row30251Orientation.signs 21 0x86a0a8708650652050a770a580a37583a8526032a05187a032a08730a12082a532a580a3a673a073a853))).map Grid.toRows)
private def box30251_5_gram54_run0 : Option (Grid 12) := box30251_5_gram54_run0Rows.map Grid.ofRows
private theorem box30251_5_gram54_run0_eq : (box30251_5_gram52_right.bind (run row30251Orientation.signs 21 0x86a0a8708650652050a770a580a37583a8526032a05187a032a08730a12082a532a580a3a673a073a853)) = box30251_5_gram54_run0 := by decide +kernel

private theorem box30251_5_gram54_run : box30251_5_gram52_right.bind (run row30251Orientation.signs 21 0x86a0a8708650652050a770a580a37583a8526032a05187a032a08730a12082a532a580a3a673a073a853) = box30251_5_gram54_run0 :=
  box30251_5_gram54_run0_eq

def box30251_5_gram54 : Tree 12 := .close 21 0x86a0a8708650652050a770a580a37583a8526032a05187a032a08730a12082a532a580a3a673a073a853
private theorem box30251_5_gram54_checked : box30251_5_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram54_run (by decide +kernel)

def box30251_5_gram52 : Tree 12 := .split 8 0xa652a051a1826120a853615380536053 3 10 (-65738790323292) box30251_5_gram53 box30251_5_gram54
private theorem box30251_5_gram52_checked : box30251_5_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram52_run box30251_5_gram52_left_eq box30251_5_gram52_right_eq box30251_5_gram53_checked box30251_5_gram54_checked

private theorem box30251_5_gram55_run : box30251_5_gram51_right.bind (run row30251Orientation.signs 0 0x0) = box30251_5_gram51_right :=
  run_from_zero row30251Orientation.signs 0 box30251_5_gram51_right

private def box30251_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram51_right 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box30251_5_gram55_left : Option (Grid 12) := box30251_5_gram55_leftRows.map Grid.ofRows
private theorem box30251_5_gram55_left_eq : splitChild? row30251Orientation.signs box30251_5_gram51_right 0 0 3 10 (-65738790323292) false = box30251_5_gram55_left := by decide +kernel

private def box30251_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram51_right 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box30251_5_gram55_right : Option (Grid 12) := box30251_5_gram55_rightRows.map Grid.ofRows
private theorem box30251_5_gram55_right_eq : splitChild? row30251Orientation.signs box30251_5_gram51_right 0 0 3 10 (-65738790323292) true = box30251_5_gram55_right := by decide +kernel

private def box30251_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram55_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_5_gram56_run0 : Option (Grid 12) := box30251_5_gram56_run0Rows.map Grid.ofRows
private theorem box30251_5_gram56_run0_eq : (box30251_5_gram55_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_5_gram56_run0 := by decide +kernel

private theorem box30251_5_gram56_run : box30251_5_gram55_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_5_gram56_run0 :=
  box30251_5_gram56_run0_eq

private def box30251_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram56_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box30251_5_gram56_left : Option (Grid 12) := box30251_5_gram56_leftRows.map Grid.ofRows
private theorem box30251_5_gram56_left_eq : splitChild? row30251Orientation.signs box30251_5_gram56_run0 0 0 0 5 (89116408366095) false = box30251_5_gram56_left := by decide +kernel

private def box30251_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram56_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box30251_5_gram56_right : Option (Grid 12) := box30251_5_gram56_rightRows.map Grid.ofRows
private theorem box30251_5_gram56_right_eq : splitChild? row30251Orientation.signs box30251_5_gram56_run0 0 0 0 5 (89116408366095) true = box30251_5_gram56_right := by decide +kernel

private def box30251_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram56_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_5_gram57_run0 : Option (Grid 12) := box30251_5_gram57_run0Rows.map Grid.ofRows
private theorem box30251_5_gram57_run0_eq : (box30251_5_gram56_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_5_gram57_run0 := by decide +kernel

private theorem box30251_5_gram57_run : box30251_5_gram56_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_5_gram57_run0 :=
  box30251_5_gram57_run0_eq

private def box30251_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram57_run0 0 0 3 5 (-42361172280489) false).map Grid.toRows)
private def box30251_5_gram57_left : Option (Grid 12) := box30251_5_gram57_leftRows.map Grid.ofRows
private theorem box30251_5_gram57_left_eq : splitChild? row30251Orientation.signs box30251_5_gram57_run0 0 0 3 5 (-42361172280489) false = box30251_5_gram57_left := by decide +kernel

private def box30251_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_5_gram57_run0 0 0 3 5 (-42361172280489) true).map Grid.toRows)
private def box30251_5_gram57_right : Option (Grid 12) := box30251_5_gram57_rightRows.map Grid.ofRows
private theorem box30251_5_gram57_right_eq : splitChild? row30251Orientation.signs box30251_5_gram57_run0 0 0 3 5 (-42361172280489) true = box30251_5_gram57_right := by decide +kernel

private def box30251_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram57_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053))).map Grid.toRows)
private def box30251_5_gram58_run0 : Option (Grid 12) := box30251_5_gram58_run0Rows.map Grid.ofRows
private theorem box30251_5_gram58_run0_eq : (box30251_5_gram57_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053)) = box30251_5_gram58_run0 := by decide +kernel

private theorem box30251_5_gram58_run : box30251_5_gram57_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053) = box30251_5_gram58_run0 :=
  box30251_5_gram58_run0_eq

def box30251_5_gram58 : Tree 12 := .close 11 0xa08380738753a053a05175a0a12075a3a083a8538053
private theorem box30251_5_gram58_checked : box30251_5_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box30251_5_gram58_run (by decide +kernel)

private def box30251_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram57_right.bind (run row30251Orientation.signs 6 0x605360323250321031856583))).map Grid.toRows)
private def box30251_5_gram59_run0 : Option (Grid 12) := box30251_5_gram59_run0Rows.map Grid.ofRows
private theorem box30251_5_gram59_run0_eq : (box30251_5_gram57_right.bind (run row30251Orientation.signs 6 0x605360323250321031856583)) = box30251_5_gram59_run0 := by decide +kernel

private theorem box30251_5_gram59_run : box30251_5_gram57_right.bind (run row30251Orientation.signs 6 0x605360323250321031856583) = box30251_5_gram59_run0 :=
  box30251_5_gram59_run0_eq

def box30251_5_gram59 : Tree 12 := .close 6 0x605360323250321031856583
private theorem box30251_5_gram59_checked : box30251_5_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram59_run (by decide +kernel)

def box30251_5_gram57 : Tree 12 := .split 2 0xa0522150 3 5 (-42361172280489) box30251_5_gram58 box30251_5_gram59
private theorem box30251_5_gram57_checked : box30251_5_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram57_run box30251_5_gram57_left_eq box30251_5_gram57_right_eq box30251_5_gram58_checked box30251_5_gram59_checked

private def box30251_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram56_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150))).map Grid.toRows)
private def box30251_5_gram60_run0 : Option (Grid 12) := box30251_5_gram60_run0Rows.map Grid.ofRows
private theorem box30251_5_gram60_run0_eq : (box30251_5_gram56_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150)) = box30251_5_gram60_run0 := by decide +kernel

private theorem box30251_5_gram60_run : box30251_5_gram56_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150) = box30251_5_gram60_run0 :=
  box30251_5_gram60_run0_eq

def box30251_5_gram60 : Tree 12 := .close 10 0x6530652060323250321031a5a120a08380532150
private theorem box30251_5_gram60_checked : box30251_5_gram60.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram60_run (by decide +kernel)

def box30251_5_gram56 : Tree 12 := .split 1 0xa853 0 5 (89116408366095) box30251_5_gram57 box30251_5_gram60
private theorem box30251_5_gram56_checked : box30251_5_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram55_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram56_run box30251_5_gram56_left_eq box30251_5_gram56_right_eq box30251_5_gram57_checked box30251_5_gram60_checked

private def box30251_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_5_gram55_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073))).map Grid.toRows)
private def box30251_5_gram61_run0 : Option (Grid 12) := box30251_5_gram61_run0Rows.map Grid.ofRows
private theorem box30251_5_gram61_run0_eq : (box30251_5_gram55_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073)) = box30251_5_gram61_run0 := by decide +kernel

private theorem box30251_5_gram61_run : box30251_5_gram55_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073) = box30251_5_gram61_run0 :=
  box30251_5_gram61_run0_eq

def box30251_5_gram61 : Tree 12 := .close 5 0x6320321031a5a120a073
private theorem box30251_5_gram61_checked : box30251_5_gram61.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box30251_5_gram61_run (by decide +kernel)

def box30251_5_gram55 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box30251_5_gram56 box30251_5_gram61
private theorem box30251_5_gram55_checked : box30251_5_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram51_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram55_run box30251_5_gram55_left_eq box30251_5_gram55_right_eq box30251_5_gram56_checked box30251_5_gram61_checked

def box30251_5_gram51 : Tree 12 := .split 1 0x2150 3 5 (-65738790323292) box30251_5_gram52 box30251_5_gram55
private theorem box30251_5_gram51_checked : box30251_5_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram51_run box30251_5_gram51_left_eq box30251_5_gram51_right_eq box30251_5_gram52_checked box30251_5_gram55_checked

def box30251_5_gram45 : Tree 12 := .split 1 0xa073 0 5 (65738790323292) box30251_5_gram46 box30251_5_gram51
private theorem box30251_5_gram45_checked : box30251_5_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram45_run box30251_5_gram45_left_eq box30251_5_gram45_right_eq box30251_5_gram46_checked box30251_5_gram51_checked

def box30251_5_gram7 : Tree 12 := .split 0 0x0 3 10 (-112494026408898) box30251_5_gram8 box30251_5_gram45
private theorem box30251_5_gram7_checked : box30251_5_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30251_5_gram7_run box30251_5_gram7_left_eq box30251_5_gram7_right_eq box30251_5_gram8_checked box30251_5_gram45_checked

def box30251_5_gram1 : Tree 12 := .split 2 0xa0522150 3 5 (-112494026408898) box30251_5_gram2 box30251_5_gram7
theorem box30251_5_gram1_checked : box30251_5_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_5_gram1_run box30251_5_gram1_left_eq box30251_5_gram1_right_eq box30251_5_gram2_checked box30251_5_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

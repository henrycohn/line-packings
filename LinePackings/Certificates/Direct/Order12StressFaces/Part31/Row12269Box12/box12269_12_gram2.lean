module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.Bounds

/-! # Gram checks for row 12269 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12269_12_gram2_run : box12269_12_gram1_left.bind (run row12269Orientation.signs 0 0x0) = box12269_12_gram1_left :=
  run_from_zero row12269Orientation.signs 0 box12269_12_gram1_left

private def box12269_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram1_left 0 0 2 8 (-90789704607015) false).map Grid.toRows)
private def box12269_12_gram2_left : Option (Grid 12) := box12269_12_gram2_leftRows.map Grid.ofRows
private theorem box12269_12_gram2_left_eq : splitChild? row12269Orientation.signs box12269_12_gram1_left 0 0 2 8 (-90789704607015) false = box12269_12_gram2_left := by decide +kernel

private def box12269_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram1_left 0 0 2 8 (-90789704607015) true).map Grid.toRows)
private def box12269_12_gram2_right : Option (Grid 12) := box12269_12_gram2_rightRows.map Grid.ofRows
private theorem box12269_12_gram2_right_eq : splitChild? row12269Orientation.signs box12269_12_gram1_left 0 0 2 8 (-90789704607015) true = box12269_12_gram2_right := by decide +kernel

private def box12269_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram2_left.bind (run row12269Orientation.signs 15 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_12_gram3_run0 : Option (Grid 12) := box12269_12_gram3_run0Rows.map Grid.ofRows
private theorem box12269_12_gram3_run0_eq : (box12269_12_gram2_left.bind (run row12269Orientation.signs 15 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285)) = box12269_12_gram3_run0 := by decide +kernel

private theorem box12269_12_gram3_run : box12269_12_gram2_left.bind (run row12269Orientation.signs 15 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285) = box12269_12_gram3_run0 :=
  box12269_12_gram3_run0_eq

private def box12269_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram3_run0 0 0 3 6 (72088758595503) false).map Grid.toRows)
private def box12269_12_gram3_left : Option (Grid 12) := box12269_12_gram3_leftRows.map Grid.ofRows
private theorem box12269_12_gram3_left_eq : splitChild? row12269Orientation.signs box12269_12_gram3_run0 0 0 3 6 (72088758595503) false = box12269_12_gram3_left := by decide +kernel

private def box12269_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram3_run0 0 0 3 6 (72088758595503) true).map Grid.toRows)
private def box12269_12_gram3_right : Option (Grid 12) := box12269_12_gram3_rightRows.map Grid.ofRows
private theorem box12269_12_gram3_right_eq : splitChild? row12269Orientation.signs box12269_12_gram3_run0 0 0 3 6 (72088758595503) true = box12269_12_gram3_right := by decide +kernel

private def box12269_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram3_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_12_gram4_run0 : Option (Grid 12) := box12269_12_gram4_run0Rows.map Grid.ofRows
private theorem box12269_12_gram4_run0_eq : (box12269_12_gram3_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_12_gram4_run0 := by decide +kernel

private theorem box12269_12_gram4_run : box12269_12_gram3_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_12_gram4_run0 :=
  box12269_12_gram4_run0_eq

private def box12269_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram4_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box12269_12_gram4_left : Option (Grid 12) := box12269_12_gram4_leftRows.map Grid.ofRows
private theorem box12269_12_gram4_left_eq : splitChild? row12269Orientation.signs box12269_12_gram4_run0 0 0 2 3 (58688933198765) false = box12269_12_gram4_left := by decide +kernel

private def box12269_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram4_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box12269_12_gram4_right : Option (Grid 12) := box12269_12_gram4_rightRows.map Grid.ofRows
private theorem box12269_12_gram4_right_eq : splitChild? row12269Orientation.signs box12269_12_gram4_run0 0 0 2 3 (58688933198765) true = box12269_12_gram4_right := by decide +kernel

private def box12269_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_12_gram5_run0 : Option (Grid 12) := box12269_12_gram5_run0Rows.map Grid.ofRows
private theorem box12269_12_gram5_run0_eq : (box12269_12_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_12_gram5_run0 := by decide +kernel

private theorem box12269_12_gram5_run : box12269_12_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_12_gram5_run0 :=
  box12269_12_gram5_run0_eq

def box12269_12_gram5 : Tree 12 := .close 3 0x865286326532
private theorem box12269_12_gram5_checked : box12269_12_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram5_run (by decide +kernel)

private def box12269_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram4_right.bind (run row12269Orientation.signs 2 0x65322130))).map Grid.toRows)
private def box12269_12_gram6_run0 : Option (Grid 12) := box12269_12_gram6_run0Rows.map Grid.ofRows
private theorem box12269_12_gram6_run0_eq : (box12269_12_gram4_right.bind (run row12269Orientation.signs 2 0x65322130)) = box12269_12_gram6_run0 := by decide +kernel

private theorem box12269_12_gram6_run : box12269_12_gram4_right.bind (run row12269Orientation.signs 2 0x65322130) = box12269_12_gram6_run0 :=
  box12269_12_gram6_run0_eq

private def box12269_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram6_run0 0 0 3 6 (49338460039980) false).map Grid.toRows)
private def box12269_12_gram6_left : Option (Grid 12) := box12269_12_gram6_leftRows.map Grid.ofRows
private theorem box12269_12_gram6_left_eq : splitChild? row12269Orientation.signs box12269_12_gram6_run0 0 0 3 6 (49338460039980) false = box12269_12_gram6_left := by decide +kernel

private def box12269_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram6_run0 0 0 3 6 (49338460039980) true).map Grid.toRows)
private def box12269_12_gram6_right : Option (Grid 12) := box12269_12_gram6_rightRows.map Grid.ofRows
private theorem box12269_12_gram6_right_eq : splitChild? row12269Orientation.signs box12269_12_gram6_run0 0 0 3 6 (49338460039980) true = box12269_12_gram6_right := by decide +kernel

private def box12269_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram6_left.bind (run row12269Orientation.signs 8 0xa276b052a67172635063516261326032))).map Grid.toRows)
private def box12269_12_gram7_run0 : Option (Grid 12) := box12269_12_gram7_run0Rows.map Grid.ofRows
private theorem box12269_12_gram7_run0_eq : (box12269_12_gram6_left.bind (run row12269Orientation.signs 8 0xa276b052a67172635063516261326032)) = box12269_12_gram7_run0 := by decide +kernel

private theorem box12269_12_gram7_run : box12269_12_gram6_left.bind (run row12269Orientation.signs 8 0xa276b052a67172635063516261326032) = box12269_12_gram7_run0 :=
  box12269_12_gram7_run0_eq

private def box12269_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram7_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box12269_12_gram7_left : Option (Grid 12) := box12269_12_gram7_leftRows.map Grid.ofRows
private theorem box12269_12_gram7_left_eq : splitChild? row12269Orientation.signs box12269_12_gram7_run0 0 0 2 3 (74739319055918) false = box12269_12_gram7_left := by decide +kernel

private def box12269_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram7_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box12269_12_gram7_right : Option (Grid 12) := box12269_12_gram7_rightRows.map Grid.ofRows
private theorem box12269_12_gram7_right_eq : splitChild? row12269Orientation.signs box12269_12_gram7_run0 0 0 2 3 (74739319055918) true = box12269_12_gram7_right := by decide +kernel

private def box12269_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram7_left.bind (run row12269Orientation.signs 31 0xb1a2a142a2b1a24142969286a194a1b291828632b1328132a2b064b9a2769276a076726381637063a0b2b3826382b082b652865265326132803260322130))).map Grid.toRows)
private def box12269_12_gram8_run0 : Option (Grid 12) := box12269_12_gram8_run0Rows.map Grid.ofRows
private theorem box12269_12_gram8_run0_eq : (box12269_12_gram7_left.bind (run row12269Orientation.signs 31 0xb1a2a142a2b1a24142969286a194a1b291828632b1328132a2b064b9a2769276a076726381637063a0b2b3826382b082b652865265326132803260322130)) = box12269_12_gram8_run0 := by decide +kernel

private theorem box12269_12_gram8_run : box12269_12_gram7_left.bind (run row12269Orientation.signs 31 0xb1a2a142a2b1a24142969286a194a1b291828632b1328132a2b064b9a2769276a076726381637063a0b2b3826382b082b652865265326132803260322130) = box12269_12_gram8_run0 :=
  box12269_12_gram8_run0_eq

def box12269_12_gram8 : Tree 12 := .close 31 0xb1a2a142a2b1a24142969286a194a1b291828632b1328132a2b064b9a2769276a076726381637063a0b2b3826382b082b652865265326132803260322130
private theorem box12269_12_gram8_checked : box12269_12_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram8_run (by decide +kernel)

private def box12269_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram7_right.bind (run row12269Orientation.signs 32 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b36264b9b6a7a276b6528652b1526532b1325132a671b72192767263b3825382b182b15281326132513260322130))).map Grid.toRows)
private def box12269_12_gram9_run0 : Option (Grid 12) := box12269_12_gram9_run0Rows.map Grid.ofRows
private theorem box12269_12_gram9_run0_eq : (box12269_12_gram7_right.bind (run row12269Orientation.signs 32 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b36264b9b6a7a276b6528652b1526532b1325132a671b72192767263b3825382b182b15281326132513260322130)) = box12269_12_gram9_run0 := by decide +kernel

private def box12269_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram9_run0.bind (run row12269Orientation.signs 32 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7))).map Grid.toRows)
private def box12269_12_gram9_run32 : Option (Grid 12) := box12269_12_gram9_run32Rows.map Grid.ofRows
private theorem box12269_12_gram9_run32_eq : (box12269_12_gram9_run0.bind (run row12269Orientation.signs 32 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7)) = box12269_12_gram9_run32 := by decide +kernel

private def box12269_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram9_run32.bind (run row12269Orientation.signs 32 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2))).map Grid.toRows)
private def box12269_12_gram9_run64 : Option (Grid 12) := box12269_12_gram9_run64Rows.map Grid.ofRows
private theorem box12269_12_gram9_run64_eq : (box12269_12_gram9_run32.bind (run row12269Orientation.signs 32 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2)) = box12269_12_gram9_run64 := by decide +kernel

private def box12269_12_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram9_run64.bind (run row12269Orientation.signs 24 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391))).map Grid.toRows)
private def box12269_12_gram9_run96 : Option (Grid 12) := box12269_12_gram9_run96Rows.map Grid.ofRows
private theorem box12269_12_gram9_run96_eq : (box12269_12_gram9_run64.bind (run row12269Orientation.signs 24 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391)) = box12269_12_gram9_run96 := by decide +kernel

private theorem box12269_12_gram9_run : box12269_12_gram7_right.bind (run row12269Orientation.signs 120 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b36264b9b6a7a276b6528652b1526532b1325132a671b72192767263b3825382b182b15281326132513260322130) = box12269_12_gram9_run96 :=
  run_from_eq row12269Orientation.signs 32 88 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b36264b9b6a7a276b6528652b1526532b1325132a671b72192767263b3825382b182b15281326132513260322130 box12269_12_gram9_run0_eq (run_from_eq row12269Orientation.signs 32 56 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7 box12269_12_gram9_run32_eq (run_from_eq row12269Orientation.signs 32 24 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2 box12269_12_gram9_run64_eq (box12269_12_gram9_run96_eq)))

private def box12269_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram9_run96 0 0 3 6 (37963310762219) false).map Grid.toRows)
private def box12269_12_gram9_left : Option (Grid 12) := box12269_12_gram9_leftRows.map Grid.ofRows
private theorem box12269_12_gram9_left_eq : splitChild? row12269Orientation.signs box12269_12_gram9_run96 0 0 3 6 (37963310762219) false = box12269_12_gram9_left := by decide +kernel

private def box12269_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram9_run96 0 0 3 6 (37963310762219) true).map Grid.toRows)
private def box12269_12_gram9_right : Option (Grid 12) := box12269_12_gram9_rightRows.map Grid.ofRows
private theorem box12269_12_gram9_right_eq : splitChild? row12269Orientation.signs box12269_12_gram9_run96 0 0 3 6 (37963310762219) true = box12269_12_gram9_right := by decide +kernel

private def box12269_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram9_left.bind (run row12269Orientation.signs 11 0xa643a3b2b3826491a241b321a3214321643042304210))).map Grid.toRows)
private def box12269_12_gram10_run0 : Option (Grid 12) := box12269_12_gram10_run0Rows.map Grid.ofRows
private theorem box12269_12_gram10_run0_eq : (box12269_12_gram9_left.bind (run row12269Orientation.signs 11 0xa643a3b2b3826491a241b321a3214321643042304210)) = box12269_12_gram10_run0 := by decide +kernel

private theorem box12269_12_gram10_run : box12269_12_gram9_left.bind (run row12269Orientation.signs 11 0xa643a3b2b3826491a241b321a3214321643042304210) = box12269_12_gram10_run0 :=
  box12269_12_gram10_run0_eq

def box12269_12_gram10 : Tree 12 := .close 11 0xa643a3b2b3826491a241b321a3214321643042304210
private theorem box12269_12_gram10_checked : box12269_12_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram10_run (by decide +kernel)

private def box12269_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram9_right.bind (run row12269Orientation.signs 13 0xa643a3b263b2b3826491a671a241b321a3214321643042304210))).map Grid.toRows)
private def box12269_12_gram11_run0 : Option (Grid 12) := box12269_12_gram11_run0Rows.map Grid.ofRows
private theorem box12269_12_gram11_run0_eq : (box12269_12_gram9_right.bind (run row12269Orientation.signs 13 0xa643a3b263b2b3826491a671a241b321a3214321643042304210)) = box12269_12_gram11_run0 := by decide +kernel

private theorem box12269_12_gram11_run : box12269_12_gram9_right.bind (run row12269Orientation.signs 13 0xa643a3b263b2b3826491a671a241b321a3214321643042304210) = box12269_12_gram11_run0 :=
  box12269_12_gram11_run0_eq

def box12269_12_gram11 : Tree 12 := .close 13 0xa643a3b263b2b3826491a671a241b321a3214321643042304210
private theorem box12269_12_gram11_checked : box12269_12_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram11_run (by decide +kernel)

def box12269_12_gram9 : Tree 12 := .split 120 0x42bab6a7b1a44063a1b291b2b1a2b98292b1a671a2414031b4214321421092b642969286a19486b2a1b2b13292b14391a9414031b6a7a276a194a1b291b2b762b362b13292b14391a671a941b6a792b6a276a194a1b291b2b762b3629362b13292b1a671a941b6a7a276a194a1b291b2b762b362b13292b1a671a941b6a7a276a1b291b2b762b362b13292b1a671b6a7a276a194a1b291b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a276a1b2b762b362b132a671b6a7a1b2b762b36264b9b6a7a276b6528652b1526532b1325132a671b72192767263b3825382b182b15281326132513260322130 3 6 (37963310762219) box12269_12_gram10 box12269_12_gram11
private theorem box12269_12_gram9_checked : box12269_12_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram9_run box12269_12_gram9_left_eq box12269_12_gram9_right_eq box12269_12_gram10_checked box12269_12_gram11_checked

def box12269_12_gram7 : Tree 12 := .split 8 0xa276b052a67172635063516261326032 2 3 (74739319055918) box12269_12_gram8 box12269_12_gram9
private theorem box12269_12_gram7_checked : box12269_12_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram7_run box12269_12_gram7_left_eq box12269_12_gram7_right_eq box12269_12_gram8_checked box12269_12_gram9_checked

private def box12269_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram6_right.bind (run row12269Orientation.signs 32 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721b6a7a276a1b2b132a671b721a1b2b362b132b6a7a276b362a671b721b6a7a1b2b132b721b1205120a276b182b0825082b052a671726381635063b65261326032))).map Grid.toRows)
private def box12269_12_gram12_run0 : Option (Grid 12) := box12269_12_gram12_run0Rows.map Grid.ofRows
private theorem box12269_12_gram12_run0_eq : (box12269_12_gram6_right.bind (run row12269Orientation.signs 32 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721b6a7a276a1b2b132a671b721a1b2b362b132b6a7a276b362a671b721b6a7a1b2b132b721b1205120a276b182b0825082b052a671726381635063b65261326032)) = box12269_12_gram12_run0 := by decide +kernel

private def box12269_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram12_run0.bind (run row12269Orientation.signs 32 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721))).map Grid.toRows)
private def box12269_12_gram12_run32 : Option (Grid 12) := box12269_12_gram12_run32Rows.map Grid.ofRows
private theorem box12269_12_gram12_run32_eq : (box12269_12_gram12_run0.bind (run row12269Orientation.signs 32 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721)) = box12269_12_gram12_run32 := by decide +kernel

private def box12269_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram12_run32.bind (run row12269Orientation.signs 5 0xb6a7b152b132a671b721))).map Grid.toRows)
private def box12269_12_gram12_run64 : Option (Grid 12) := box12269_12_gram12_run64Rows.map Grid.ofRows
private theorem box12269_12_gram12_run64_eq : (box12269_12_gram12_run32.bind (run row12269Orientation.signs 5 0xb6a7b152b132a671b721)) = box12269_12_gram12_run64 := by decide +kernel

private theorem box12269_12_gram12_run : box12269_12_gram6_right.bind (run row12269Orientation.signs 69 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721b6a7a276a1b2b132a671b721a1b2b362b132b6a7a276b362a671b721b6a7a1b2b132b721b1205120a276b182b0825082b052a671726381635063b65261326032) = box12269_12_gram12_run64 :=
  run_from_eq row12269Orientation.signs 32 37 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721b6a7a276a1b2b132a671b721a1b2b362b132b6a7a276b362a671b721b6a7a1b2b132b721b1205120a276b182b0825082b052a671726381635063b65261326032 box12269_12_gram12_run0_eq (run_from_eq row12269Orientation.signs 32 5 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721 box12269_12_gram12_run32_eq (box12269_12_gram12_run64_eq))

private def box12269_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram12_run64 0 0 3 6 (60713609317741) false).map Grid.toRows)
private def box12269_12_gram12_left : Option (Grid 12) := box12269_12_gram12_leftRows.map Grid.ofRows
private theorem box12269_12_gram12_left_eq : splitChild? row12269Orientation.signs box12269_12_gram12_run64 0 0 3 6 (60713609317741) false = box12269_12_gram12_left := by decide +kernel

private def box12269_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram12_run64 0 0 3 6 (60713609317741) true).map Grid.toRows)
private def box12269_12_gram12_right : Option (Grid 12) := box12269_12_gram12_rightRows.map Grid.ofRows
private theorem box12269_12_gram12_right_eq : splitChild? row12269Orientation.signs box12269_12_gram12_run64 0 0 3 6 (60713609317741) true = box12269_12_gram12_right := by decide +kernel

private def box12269_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram12_left.bind (run row12269Orientation.signs 17 0x73b2b382b372b721213032b872b6b183726381b2b362b652b15265327132513272b1))).map Grid.toRows)
private def box12269_12_gram13_run0 : Option (Grid 12) := box12269_12_gram13_run0Rows.map Grid.ofRows
private theorem box12269_12_gram13_run0_eq : (box12269_12_gram12_left.bind (run row12269Orientation.signs 17 0x73b2b382b372b721213032b872b6b183726381b2b362b652b15265327132513272b1)) = box12269_12_gram13_run0 := by decide +kernel

private theorem box12269_12_gram13_run : box12269_12_gram12_left.bind (run row12269Orientation.signs 17 0x73b2b382b372b721213032b872b6b183726381b2b362b652b15265327132513272b1) = box12269_12_gram13_run0 :=
  box12269_12_gram13_run0_eq

def box12269_12_gram13 : Tree 12 := .close 17 0x73b2b382b372b721213032b872b6b183726381b2b362b652b15265327132513272b1
private theorem box12269_12_gram13_checked : box12269_12_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram13_run (by decide +kernel)

private def box12269_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram12_right.bind (run row12269Orientation.signs 5 0xb763b382b362b6526532))).map Grid.toRows)
private def box12269_12_gram14_run0 : Option (Grid 12) := box12269_12_gram14_run0Rows.map Grid.ofRows
private theorem box12269_12_gram14_run0_eq : (box12269_12_gram12_right.bind (run row12269Orientation.signs 5 0xb763b382b362b6526532)) = box12269_12_gram14_run0 := by decide +kernel

private theorem box12269_12_gram14_run : box12269_12_gram12_right.bind (run row12269Orientation.signs 5 0xb763b382b362b6526532) = box12269_12_gram14_run0 :=
  box12269_12_gram14_run0_eq

def box12269_12_gram14 : Tree 12 := .close 5 0xb763b382b362b6526532
private theorem box12269_12_gram14_checked : box12269_12_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram14_run (by decide +kernel)

def box12269_12_gram12 : Tree 12 := .split 69 0xb6a7b152b132a671b721213032b87263a1b2b362b1326132213032b8b6a7a276b362a671b721b6a7b13261325132a671b721213032b8a1b2b362b1326132213032b8b6a7b362a671b721b6a7a276a1b2b132a671b721a1b2b362b132b6a7a276b362a671b721b6a7a1b2b132b721b1205120a276b182b0825082b052a671726381635063b65261326032 3 6 (60713609317741) box12269_12_gram13 box12269_12_gram14
private theorem box12269_12_gram12_checked : box12269_12_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram12_run box12269_12_gram12_left_eq box12269_12_gram12_right_eq box12269_12_gram13_checked box12269_12_gram14_checked

def box12269_12_gram6 : Tree 12 := .split 2 0x65322130 3 6 (49338460039980) box12269_12_gram7 box12269_12_gram12
private theorem box12269_12_gram6_checked : box12269_12_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram6_run box12269_12_gram6_left_eq box12269_12_gram6_right_eq box12269_12_gram7_checked box12269_12_gram12_checked

def box12269_12_gram4 : Tree 12 := .split 1 0x6173 2 3 (58688933198765) box12269_12_gram5 box12269_12_gram6
private theorem box12269_12_gram4_checked : box12269_12_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram4_run box12269_12_gram4_left_eq box12269_12_gram4_right_eq box12269_12_gram5_checked box12269_12_gram6_checked

private def box12269_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram3_right.bind (run row12269Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12269_12_gram15_run0 : Option (Grid 12) := box12269_12_gram15_run0Rows.map Grid.ofRows
private theorem box12269_12_gram15_run0_eq : (box12269_12_gram3_right.bind (run row12269Orientation.signs 2 0x65828632)) = box12269_12_gram15_run0 := by decide +kernel

private theorem box12269_12_gram15_run : box12269_12_gram3_right.bind (run row12269Orientation.signs 2 0x65828632) = box12269_12_gram15_run0 :=
  box12269_12_gram15_run0_eq

private def box12269_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram15_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box12269_12_gram15_left : Option (Grid 12) := box12269_12_gram15_leftRows.map Grid.ofRows
private theorem box12269_12_gram15_left_eq : splitChild? row12269Orientation.signs box12269_12_gram15_run0 0 0 2 3 (58688933198765) false = box12269_12_gram15_left := by decide +kernel

private def box12269_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram15_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box12269_12_gram15_right : Option (Grid 12) := box12269_12_gram15_rightRows.map Grid.ofRows
private theorem box12269_12_gram15_right_eq : splitChild? row12269Orientation.signs box12269_12_gram15_run0 0 0 2 3 (58688933198765) true = box12269_12_gram15_right := by decide +kernel

private def box12269_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram15_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532))).map Grid.toRows)
private def box12269_12_gram16_run0 : Option (Grid 12) := box12269_12_gram16_run0Rows.map Grid.ofRows
private theorem box12269_12_gram16_run0_eq : (box12269_12_gram15_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532)) = box12269_12_gram16_run0 := by decide +kernel

private theorem box12269_12_gram16_run : box12269_12_gram15_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532) = box12269_12_gram16_run0 :=
  box12269_12_gram16_run0_eq

def box12269_12_gram16 : Tree 12 := .close 6 0x63b2b682b382b65286326532
private theorem box12269_12_gram16_checked : box12269_12_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram16_run (by decide +kernel)

private def box12269_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram15_right.bind (run row12269Orientation.signs 12 0xb721b132b183b38672636082b65286526532813260322130))).map Grid.toRows)
private def box12269_12_gram17_run0 : Option (Grid 12) := box12269_12_gram17_run0Rows.map Grid.ofRows
private theorem box12269_12_gram17_run0_eq : (box12269_12_gram15_right.bind (run row12269Orientation.signs 12 0xb721b132b183b38672636082b65286526532813260322130)) = box12269_12_gram17_run0 := by decide +kernel

private theorem box12269_12_gram17_run : box12269_12_gram15_right.bind (run row12269Orientation.signs 12 0xb721b132b183b38672636082b65286526532813260322130) = box12269_12_gram17_run0 :=
  box12269_12_gram17_run0_eq

private def box12269_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram17_run0 0 0 3 6 (94839057151026) false).map Grid.toRows)
private def box12269_12_gram17_left : Option (Grid 12) := box12269_12_gram17_leftRows.map Grid.ofRows
private theorem box12269_12_gram17_left_eq : splitChild? row12269Orientation.signs box12269_12_gram17_run0 0 0 3 6 (94839057151026) false = box12269_12_gram17_left := by decide +kernel

private def box12269_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram17_run0 0 0 3 6 (94839057151026) true).map Grid.toRows)
private def box12269_12_gram17_right : Option (Grid 12) := box12269_12_gram17_rightRows.map Grid.ofRows
private theorem box12269_12_gram17_right_eq : splitChild? row12269Orientation.signs box12269_12_gram17_run0 0 0 3 6 (94839057151026) true = box12269_12_gram17_right := by decide +kernel

private def box12269_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram17_left.bind (run row12269Orientation.signs 14 0xb382b372b362b732b632b321b6a7b172b362b721b6a77263a6716130))).map Grid.toRows)
private def box12269_12_gram18_run0 : Option (Grid 12) := box12269_12_gram18_run0Rows.map Grid.ofRows
private theorem box12269_12_gram18_run0_eq : (box12269_12_gram17_left.bind (run row12269Orientation.signs 14 0xb382b372b362b732b632b321b6a7b172b362b721b6a77263a6716130)) = box12269_12_gram18_run0 := by decide +kernel

private theorem box12269_12_gram18_run : box12269_12_gram17_left.bind (run row12269Orientation.signs 14 0xb382b372b362b732b632b321b6a7b172b362b721b6a77263a6716130) = box12269_12_gram18_run0 :=
  box12269_12_gram18_run0_eq

def box12269_12_gram18 : Tree 12 := .close 14 0xb382b372b362b732b632b321b6a7b172b362b721b6a77263a6716130
private theorem box12269_12_gram18_checked : box12269_12_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram18_run (by decide +kernel)

private def box12269_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram17_right.bind (run row12269Orientation.signs 5 0x31b2b372b172b3867263))).map Grid.toRows)
private def box12269_12_gram19_run0 : Option (Grid 12) := box12269_12_gram19_run0Rows.map Grid.ofRows
private theorem box12269_12_gram19_run0_eq : (box12269_12_gram17_right.bind (run row12269Orientation.signs 5 0x31b2b372b172b3867263)) = box12269_12_gram19_run0 := by decide +kernel

private theorem box12269_12_gram19_run : box12269_12_gram17_right.bind (run row12269Orientation.signs 5 0x31b2b372b172b3867263) = box12269_12_gram19_run0 :=
  box12269_12_gram19_run0_eq

def box12269_12_gram19 : Tree 12 := .close 5 0x31b2b372b172b3867263
private theorem box12269_12_gram19_checked : box12269_12_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram19_run (by decide +kernel)

def box12269_12_gram17 : Tree 12 := .split 12 0xb721b132b183b38672636082b65286526532813260322130 3 6 (94839057151026) box12269_12_gram18 box12269_12_gram19
private theorem box12269_12_gram17_checked : box12269_12_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram17_run box12269_12_gram17_left_eq box12269_12_gram17_right_eq box12269_12_gram18_checked box12269_12_gram19_checked

def box12269_12_gram15 : Tree 12 := .split 2 0x65828632 2 3 (58688933198765) box12269_12_gram16 box12269_12_gram17
private theorem box12269_12_gram15_checked : box12269_12_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram15_run box12269_12_gram15_left_eq box12269_12_gram15_right_eq box12269_12_gram16_checked box12269_12_gram17_checked

def box12269_12_gram3 : Tree 12 := .split 15 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285 3 6 (72088758595503) box12269_12_gram4 box12269_12_gram15
private theorem box12269_12_gram3_checked : box12269_12_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram3_run box12269_12_gram3_left_eq box12269_12_gram3_right_eq box12269_12_gram4_checked box12269_12_gram15_checked

private theorem box12269_12_gram20_run : box12269_12_gram2_right.bind (run row12269Orientation.signs 0 0x0) = box12269_12_gram2_right :=
  run_from_zero row12269Orientation.signs 0 box12269_12_gram2_right

private def box12269_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram2_right 0 0 3 6 (72088758595503) false).map Grid.toRows)
private def box12269_12_gram20_left : Option (Grid 12) := box12269_12_gram20_leftRows.map Grid.ofRows
private theorem box12269_12_gram20_left_eq : splitChild? row12269Orientation.signs box12269_12_gram2_right 0 0 3 6 (72088758595503) false = box12269_12_gram20_left := by decide +kernel

private def box12269_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram2_right 0 0 3 6 (72088758595503) true).map Grid.toRows)
private def box12269_12_gram20_right : Option (Grid 12) := box12269_12_gram20_rightRows.map Grid.ofRows
private theorem box12269_12_gram20_right_eq : splitChild? row12269Orientation.signs box12269_12_gram2_right 0 0 3 6 (72088758595503) true = box12269_12_gram20_right := by decide +kernel

private theorem box12269_12_gram21_run : box12269_12_gram20_left.bind (run row12269Orientation.signs 0 0x0) = box12269_12_gram20_left :=
  run_from_zero row12269Orientation.signs 0 box12269_12_gram20_left

private def box12269_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram20_left 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box12269_12_gram21_left : Option (Grid 12) := box12269_12_gram21_leftRows.map Grid.ofRows
private theorem box12269_12_gram21_left_eq : splitChild? row12269Orientation.signs box12269_12_gram20_left 0 0 2 3 (58688933198765) false = box12269_12_gram21_left := by decide +kernel

private def box12269_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram20_left 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box12269_12_gram21_right : Option (Grid 12) := box12269_12_gram21_rightRows.map Grid.ofRows
private theorem box12269_12_gram21_right_eq : splitChild? row12269Orientation.signs box12269_12_gram20_left 0 0 2 3 (58688933198765) true = box12269_12_gram21_right := by decide +kernel

private def box12269_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram21_left.bind (run row12269Orientation.signs 3 0x836286526532))).map Grid.toRows)
private def box12269_12_gram22_run0 : Option (Grid 12) := box12269_12_gram22_run0Rows.map Grid.ofRows
private theorem box12269_12_gram22_run0_eq : (box12269_12_gram21_left.bind (run row12269Orientation.signs 3 0x836286526532)) = box12269_12_gram22_run0 := by decide +kernel

private theorem box12269_12_gram22_run : box12269_12_gram21_left.bind (run row12269Orientation.signs 3 0x836286526532) = box12269_12_gram22_run0 :=
  box12269_12_gram22_run0_eq

def box12269_12_gram22 : Tree 12 := .close 3 0x836286526532
private theorem box12269_12_gram22_checked : box12269_12_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram22_run (by decide +kernel)

private def box12269_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram21_right.bind (run row12269Orientation.signs 2 0x65326032))).map Grid.toRows)
private def box12269_12_gram23_run0 : Option (Grid 12) := box12269_12_gram23_run0Rows.map Grid.ofRows
private theorem box12269_12_gram23_run0_eq : (box12269_12_gram21_right.bind (run row12269Orientation.signs 2 0x65326032)) = box12269_12_gram23_run0 := by decide +kernel

private theorem box12269_12_gram23_run : box12269_12_gram21_right.bind (run row12269Orientation.signs 2 0x65326032) = box12269_12_gram23_run0 :=
  box12269_12_gram23_run0_eq

private def box12269_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram23_run0 0 0 2 8 (-58688933045737) false).map Grid.toRows)
private def box12269_12_gram23_left : Option (Grid 12) := box12269_12_gram23_leftRows.map Grid.ofRows
private theorem box12269_12_gram23_left_eq : splitChild? row12269Orientation.signs box12269_12_gram23_run0 0 0 2 8 (-58688933045737) false = box12269_12_gram23_left := by decide +kernel

private def box12269_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram23_run0 0 0 2 8 (-58688933045737) true).map Grid.toRows)
private def box12269_12_gram23_right : Option (Grid 12) := box12269_12_gram23_rightRows.map Grid.ofRows
private theorem box12269_12_gram23_right_eq : splitChild? row12269Orientation.signs box12269_12_gram23_run0 0 0 2 8 (-58688933045737) true = box12269_12_gram23_right := by decide +kernel

private def box12269_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram23_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_12_gram24_run0 : Option (Grid 12) := box12269_12_gram24_run0Rows.map Grid.ofRows
private theorem box12269_12_gram24_run0_eq : (box12269_12_gram23_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_12_gram24_run0 := by decide +kernel

private theorem box12269_12_gram24_run : box12269_12_gram23_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_12_gram24_run0 :=
  box12269_12_gram24_run0_eq

private def box12269_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram24_run0 0 0 3 6 (49338460039980) false).map Grid.toRows)
private def box12269_12_gram24_left : Option (Grid 12) := box12269_12_gram24_leftRows.map Grid.ofRows
private theorem box12269_12_gram24_left_eq : splitChild? row12269Orientation.signs box12269_12_gram24_run0 0 0 3 6 (49338460039980) false = box12269_12_gram24_left := by decide +kernel

private def box12269_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram24_run0 0 0 3 6 (49338460039980) true).map Grid.toRows)
private def box12269_12_gram24_right : Option (Grid 12) := box12269_12_gram24_rightRows.map Grid.ofRows
private theorem box12269_12_gram24_right_eq : splitChild? row12269Orientation.signs box12269_12_gram24_run0 0 0 3 6 (49338460039980) true = box12269_12_gram24_right := by decide +kernel

private def box12269_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram24_left.bind (run row12269Orientation.signs 3 0x512050636130))).map Grid.toRows)
private def box12269_12_gram25_run0 : Option (Grid 12) := box12269_12_gram25_run0Rows.map Grid.ofRows
private theorem box12269_12_gram25_run0_eq : (box12269_12_gram24_left.bind (run row12269Orientation.signs 3 0x512050636130)) = box12269_12_gram25_run0 := by decide +kernel

private theorem box12269_12_gram25_run : box12269_12_gram24_left.bind (run row12269Orientation.signs 3 0x512050636130) = box12269_12_gram25_run0 :=
  box12269_12_gram25_run0_eq

private def box12269_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram25_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box12269_12_gram25_left : Option (Grid 12) := box12269_12_gram25_leftRows.map Grid.ofRows
private theorem box12269_12_gram25_left_eq : splitChild? row12269Orientation.signs box12269_12_gram25_run0 0 0 2 3 (74739319055918) false = box12269_12_gram25_left := by decide +kernel

private def box12269_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram25_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box12269_12_gram25_right : Option (Grid 12) := box12269_12_gram25_rightRows.map Grid.ofRows
private theorem box12269_12_gram25_right_eq : splitChild? row12269Orientation.signs box12269_12_gram25_run0 0 0 2 3 (74739319055918) true = box12269_12_gram25_right := by decide +kernel

private def box12269_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram25_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_12_gram26_run0 : Option (Grid 12) := box12269_12_gram26_run0Rows.map Grid.ofRows
private theorem box12269_12_gram26_run0_eq : (box12269_12_gram25_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_12_gram26_run0 := by decide +kernel

private theorem box12269_12_gram26_run : box12269_12_gram25_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_12_gram26_run0 :=
  box12269_12_gram26_run0_eq

def box12269_12_gram26 : Tree 12 := .close 3 0x865286326532
private theorem box12269_12_gram26_checked : box12269_12_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram26_run (by decide +kernel)

private def box12269_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram25_right.bind (run row12269Orientation.signs 26 0xb1a4a1b2b4214296a2769276b285b18264b972969286826372638163b682638261828632a6718621b6528652b152813261322130))).map Grid.toRows)
private def box12269_12_gram27_run0 : Option (Grid 12) := box12269_12_gram27_run0Rows.map Grid.ofRows
private theorem box12269_12_gram27_run0_eq : (box12269_12_gram25_right.bind (run row12269Orientation.signs 26 0xb1a4a1b2b4214296a2769276b285b18264b972969286826372638163b682638261828632a6718621b6528652b152813261322130)) = box12269_12_gram27_run0 := by decide +kernel

private theorem box12269_12_gram27_run : box12269_12_gram25_right.bind (run row12269Orientation.signs 26 0xb1a4a1b2b4214296a2769276b285b18264b972969286826372638163b682638261828632a6718621b6528652b152813261322130) = box12269_12_gram27_run0 :=
  box12269_12_gram27_run0_eq

def box12269_12_gram27 : Tree 12 := .close 26 0xb1a4a1b2b4214296a2769276b285b18264b972969286826372638163b682638261828632a6718621b6528652b152813261322130
private theorem box12269_12_gram27_checked : box12269_12_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram27_run (by decide +kernel)

def box12269_12_gram25 : Tree 12 := .split 3 0x512050636130 2 3 (74739319055918) box12269_12_gram26 box12269_12_gram27
private theorem box12269_12_gram25_checked : box12269_12_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram25_run box12269_12_gram25_left_eq box12269_12_gram25_right_eq box12269_12_gram26_checked box12269_12_gram27_checked

private def box12269_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram24_right.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_12_gram28_run0 : Option (Grid 12) := box12269_12_gram28_run0Rows.map Grid.ofRows
private theorem box12269_12_gram28_run0_eq : (box12269_12_gram24_right.bind (run row12269Orientation.signs 1 0x6130)) = box12269_12_gram28_run0 := by decide +kernel

private theorem box12269_12_gram28_run : box12269_12_gram24_right.bind (run row12269Orientation.signs 1 0x6130) = box12269_12_gram28_run0 :=
  box12269_12_gram28_run0_eq

private def box12269_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram28_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box12269_12_gram28_left : Option (Grid 12) := box12269_12_gram28_leftRows.map Grid.ofRows
private theorem box12269_12_gram28_left_eq : splitChild? row12269Orientation.signs box12269_12_gram28_run0 0 0 2 3 (74739319055918) false = box12269_12_gram28_left := by decide +kernel

private def box12269_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram28_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box12269_12_gram28_right : Option (Grid 12) := box12269_12_gram28_rightRows.map Grid.ofRows
private theorem box12269_12_gram28_right_eq : splitChild? row12269Orientation.signs box12269_12_gram28_run0 0 0 2 3 (74739319055918) true = box12269_12_gram28_right := by decide +kernel

private def box12269_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram28_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_12_gram29_run0 : Option (Grid 12) := box12269_12_gram29_run0Rows.map Grid.ofRows
private theorem box12269_12_gram29_run0_eq : (box12269_12_gram28_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_12_gram29_run0 := by decide +kernel

private theorem box12269_12_gram29_run : box12269_12_gram28_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_12_gram29_run0 :=
  box12269_12_gram29_run0_eq

def box12269_12_gram29 : Tree 12 := .close 3 0x865286326532
private theorem box12269_12_gram29_checked : box12269_12_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram29_run (by decide +kernel)

private def box12269_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram28_right.bind (run row12269Orientation.signs 6 0x638286218652813261322130))).map Grid.toRows)
private def box12269_12_gram30_run0 : Option (Grid 12) := box12269_12_gram30_run0Rows.map Grid.ofRows
private theorem box12269_12_gram30_run0_eq : (box12269_12_gram28_right.bind (run row12269Orientation.signs 6 0x638286218652813261322130)) = box12269_12_gram30_run0 := by decide +kernel

private theorem box12269_12_gram30_run : box12269_12_gram28_right.bind (run row12269Orientation.signs 6 0x638286218652813261322130) = box12269_12_gram30_run0 :=
  box12269_12_gram30_run0_eq

def box12269_12_gram30 : Tree 12 := .close 6 0x638286218652813261322130
private theorem box12269_12_gram30_checked : box12269_12_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram30_run (by decide +kernel)

def box12269_12_gram28 : Tree 12 := .split 1 0x6130 2 3 (74739319055918) box12269_12_gram29 box12269_12_gram30
private theorem box12269_12_gram28_checked : box12269_12_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram28_run box12269_12_gram28_left_eq box12269_12_gram28_right_eq box12269_12_gram29_checked box12269_12_gram30_checked

def box12269_12_gram24 : Tree 12 := .split 1 0xb285 3 6 (49338460039980) box12269_12_gram25 box12269_12_gram28
private theorem box12269_12_gram24_checked : box12269_12_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram24_run box12269_12_gram24_left_eq box12269_12_gram24_right_eq box12269_12_gram25_checked box12269_12_gram28_checked

private def box12269_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram23_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_12_gram31_run0 : Option (Grid 12) := box12269_12_gram31_run0Rows.map Grid.ofRows
private theorem box12269_12_gram31_run0_eq : (box12269_12_gram23_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_12_gram31_run0 := by decide +kernel

private theorem box12269_12_gram31_run : box12269_12_gram23_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_12_gram31_run0 :=
  box12269_12_gram31_run0_eq

def box12269_12_gram31 : Tree 12 := .close 2 0x86528632
private theorem box12269_12_gram31_checked : box12269_12_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram31_run (by decide +kernel)

def box12269_12_gram23 : Tree 12 := .split 2 0x65326032 2 8 (-58688933045737) box12269_12_gram24 box12269_12_gram31
private theorem box12269_12_gram23_checked : box12269_12_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram23_run box12269_12_gram23_left_eq box12269_12_gram23_right_eq box12269_12_gram24_checked box12269_12_gram31_checked

def box12269_12_gram21 : Tree 12 := .split 0 0x0 2 3 (58688933198765) box12269_12_gram22 box12269_12_gram23
private theorem box12269_12_gram21_checked : box12269_12_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram21_run box12269_12_gram21_left_eq box12269_12_gram21_right_eq box12269_12_gram22_checked box12269_12_gram23_checked

private def box12269_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram20_right.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_12_gram32_run0 : Option (Grid 12) := box12269_12_gram32_run0Rows.map Grid.ofRows
private theorem box12269_12_gram32_run0_eq : (box12269_12_gram20_right.bind (run row12269Orientation.signs 1 0x6130)) = box12269_12_gram32_run0 := by decide +kernel

private theorem box12269_12_gram32_run : box12269_12_gram20_right.bind (run row12269Orientation.signs 1 0x6130) = box12269_12_gram32_run0 :=
  box12269_12_gram32_run0_eq

private def box12269_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram32_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box12269_12_gram32_left : Option (Grid 12) := box12269_12_gram32_leftRows.map Grid.ofRows
private theorem box12269_12_gram32_left_eq : splitChild? row12269Orientation.signs box12269_12_gram32_run0 0 0 2 3 (58688933198765) false = box12269_12_gram32_left := by decide +kernel

private def box12269_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram32_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box12269_12_gram32_right : Option (Grid 12) := box12269_12_gram32_rightRows.map Grid.ofRows
private theorem box12269_12_gram32_right_eq : splitChild? row12269Orientation.signs box12269_12_gram32_run0 0 0 2 3 (58688933198765) true = box12269_12_gram32_right := by decide +kernel

private def box12269_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram32_left.bind (run row12269Orientation.signs 3 0x726360322130))).map Grid.toRows)
private def box12269_12_gram33_run0 : Option (Grid 12) := box12269_12_gram33_run0Rows.map Grid.ofRows
private theorem box12269_12_gram33_run0_eq : (box12269_12_gram32_left.bind (run row12269Orientation.signs 3 0x726360322130)) = box12269_12_gram33_run0 := by decide +kernel

private theorem box12269_12_gram33_run : box12269_12_gram32_left.bind (run row12269Orientation.signs 3 0x726360322130) = box12269_12_gram33_run0 :=
  box12269_12_gram33_run0_eq

private def box12269_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram33_run0 0 0 2 8 (-58688933045737) false).map Grid.toRows)
private def box12269_12_gram33_left : Option (Grid 12) := box12269_12_gram33_leftRows.map Grid.ofRows
private theorem box12269_12_gram33_left_eq : splitChild? row12269Orientation.signs box12269_12_gram33_run0 0 0 2 8 (-58688933045737) false = box12269_12_gram33_left := by decide +kernel

private def box12269_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram33_run0 0 0 2 8 (-58688933045737) true).map Grid.toRows)
private def box12269_12_gram33_right : Option (Grid 12) := box12269_12_gram33_rightRows.map Grid.ofRows
private theorem box12269_12_gram33_right_eq : splitChild? row12269Orientation.signs box12269_12_gram33_run0 0 0 2 8 (-58688933045737) true = box12269_12_gram33_right := by decide +kernel

private def box12269_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram33_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632))).map Grid.toRows)
private def box12269_12_gram34_run0 : Option (Grid 12) := box12269_12_gram34_run0Rows.map Grid.ofRows
private theorem box12269_12_gram34_run0_eq : (box12269_12_gram33_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632)) = box12269_12_gram34_run0 := by decide +kernel

private theorem box12269_12_gram34_run : box12269_12_gram33_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632) = box12269_12_gram34_run0 :=
  box12269_12_gram34_run0_eq

def box12269_12_gram34 : Tree 12 := .close 7 0x32b6b683b382b652b28565828632
private theorem box12269_12_gram34_checked : box12269_12_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram34_run (by decide +kernel)

private def box12269_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram33_right.bind (run row12269Orientation.signs 5 0x31202183817287628620))).map Grid.toRows)
private def box12269_12_gram35_run0 : Option (Grid 12) := box12269_12_gram35_run0Rows.map Grid.ofRows
private theorem box12269_12_gram35_run0_eq : (box12269_12_gram33_right.bind (run row12269Orientation.signs 5 0x31202183817287628620)) = box12269_12_gram35_run0 := by decide +kernel

private theorem box12269_12_gram35_run : box12269_12_gram33_right.bind (run row12269Orientation.signs 5 0x31202183817287628620) = box12269_12_gram35_run0 :=
  box12269_12_gram35_run0_eq

def box12269_12_gram35 : Tree 12 := .close 5 0x31202183817287628620
private theorem box12269_12_gram35_checked : box12269_12_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram35_run (by decide +kernel)

def box12269_12_gram33 : Tree 12 := .split 3 0x726360322130 2 8 (-58688933045737) box12269_12_gram34 box12269_12_gram35
private theorem box12269_12_gram33_checked : box12269_12_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram33_run box12269_12_gram33_left_eq box12269_12_gram33_right_eq box12269_12_gram34_checked box12269_12_gram35_checked

private def box12269_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram32_right.bind (run row12269Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box12269_12_gram36_run0 : Option (Grid 12) := box12269_12_gram36_run0Rows.map Grid.ofRows
private theorem box12269_12_gram36_run0_eq : (box12269_12_gram32_right.bind (run row12269Orientation.signs 2 0x61322130)) = box12269_12_gram36_run0 := by decide +kernel

private theorem box12269_12_gram36_run : box12269_12_gram32_right.bind (run row12269Orientation.signs 2 0x61322130) = box12269_12_gram36_run0 :=
  box12269_12_gram36_run0_eq

private def box12269_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram36_run0 0 0 2 8 (-58688933045737) false).map Grid.toRows)
private def box12269_12_gram36_left : Option (Grid 12) := box12269_12_gram36_leftRows.map Grid.ofRows
private theorem box12269_12_gram36_left_eq : splitChild? row12269Orientation.signs box12269_12_gram36_run0 0 0 2 8 (-58688933045737) false = box12269_12_gram36_left := by decide +kernel

private def box12269_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram36_run0 0 0 2 8 (-58688933045737) true).map Grid.toRows)
private def box12269_12_gram36_right : Option (Grid 12) := box12269_12_gram36_rightRows.map Grid.ofRows
private theorem box12269_12_gram36_right_eq : splitChild? row12269Orientation.signs box12269_12_gram36_run0 0 0 2 8 (-58688933045737) true = box12269_12_gram36_right := by decide +kernel

private def box12269_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram36_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_12_gram37_run0 : Option (Grid 12) := box12269_12_gram37_run0Rows.map Grid.ofRows
private theorem box12269_12_gram37_run0_eq : (box12269_12_gram36_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_12_gram37_run0 := by decide +kernel

private theorem box12269_12_gram37_run : box12269_12_gram36_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_12_gram37_run0 :=
  box12269_12_gram37_run0_eq

private def box12269_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram37_run0 0 0 3 6 (94839057151026) false).map Grid.toRows)
private def box12269_12_gram37_left : Option (Grid 12) := box12269_12_gram37_leftRows.map Grid.ofRows
private theorem box12269_12_gram37_left_eq : splitChild? row12269Orientation.signs box12269_12_gram37_run0 0 0 3 6 (94839057151026) false = box12269_12_gram37_left := by decide +kernel

private def box12269_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram37_run0 0 0 3 6 (94839057151026) true).map Grid.toRows)
private def box12269_12_gram37_right : Option (Grid 12) := box12269_12_gram37_rightRows.map Grid.ofRows
private theorem box12269_12_gram37_right_eq : splitChild? row12269Orientation.signs box12269_12_gram37_run0 0 0 3 6 (94839057151026) true = box12269_12_gram37_right := by decide +kernel

private def box12269_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram37_left.bind (run row12269Orientation.signs 7 0x6582867387217263816386326132))).map Grid.toRows)
private def box12269_12_gram38_run0 : Option (Grid 12) := box12269_12_gram38_run0Rows.map Grid.ofRows
private theorem box12269_12_gram38_run0_eq : (box12269_12_gram37_left.bind (run row12269Orientation.signs 7 0x6582867387217263816386326132)) = box12269_12_gram38_run0 := by decide +kernel

private theorem box12269_12_gram38_run : box12269_12_gram37_left.bind (run row12269Orientation.signs 7 0x6582867387217263816386326132) = box12269_12_gram38_run0 :=
  box12269_12_gram38_run0_eq

private def box12269_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram38_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box12269_12_gram38_left : Option (Grid 12) := box12269_12_gram38_leftRows.map Grid.ofRows
private theorem box12269_12_gram38_left_eq : splitChild? row12269Orientation.signs box12269_12_gram38_run0 0 0 2 3 (74739319055918) false = box12269_12_gram38_left := by decide +kernel

private def box12269_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_12_gram38_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box12269_12_gram38_right : Option (Grid 12) := box12269_12_gram38_rightRows.map Grid.ofRows
private theorem box12269_12_gram38_right_eq : splitChild? row12269Orientation.signs box12269_12_gram38_run0 0 0 2 3 (74739319055918) true = box12269_12_gram38_right := by decide +kernel

private def box12269_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram38_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_12_gram39_run0 : Option (Grid 12) := box12269_12_gram39_run0Rows.map Grid.ofRows
private theorem box12269_12_gram39_run0_eq : (box12269_12_gram38_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_12_gram39_run0 := by decide +kernel

private theorem box12269_12_gram39_run : box12269_12_gram38_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_12_gram39_run0 :=
  box12269_12_gram39_run0_eq

def box12269_12_gram39 : Tree 12 := .close 3 0x865286326532
private theorem box12269_12_gram39_checked : box12269_12_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box12269_12_gram39_run (by decide +kernel)

private def box12269_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram38_right.bind (run row12269Orientation.signs 5 0x81628652653281322130))).map Grid.toRows)
private def box12269_12_gram40_run0 : Option (Grid 12) := box12269_12_gram40_run0Rows.map Grid.ofRows
private theorem box12269_12_gram40_run0_eq : (box12269_12_gram38_right.bind (run row12269Orientation.signs 5 0x81628652653281322130)) = box12269_12_gram40_run0 := by decide +kernel

private theorem box12269_12_gram40_run : box12269_12_gram38_right.bind (run row12269Orientation.signs 5 0x81628652653281322130) = box12269_12_gram40_run0 :=
  box12269_12_gram40_run0_eq

def box12269_12_gram40 : Tree 12 := .close 5 0x81628652653281322130
private theorem box12269_12_gram40_checked : box12269_12_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram40_run (by decide +kernel)

def box12269_12_gram38 : Tree 12 := .split 7 0x6582867387217263816386326132 2 3 (74739319055918) box12269_12_gram39 box12269_12_gram40
private theorem box12269_12_gram38_checked : box12269_12_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram38_run box12269_12_gram38_left_eq box12269_12_gram38_right_eq box12269_12_gram39_checked box12269_12_gram40_checked

private def box12269_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram37_right.bind (run row12269Orientation.signs 32 0xb721b18081302130b12032b8b386b086b076b685b285827387637063b68265826082b0628062b6528632653271327261b721876061308620b183706365826082806286738721b39872638163b18293626032))).map Grid.toRows)
private def box12269_12_gram41_run0 : Option (Grid 12) := box12269_12_gram41_run0Rows.map Grid.ofRows
private theorem box12269_12_gram41_run0_eq : (box12269_12_gram37_right.bind (run row12269Orientation.signs 32 0xb721b18081302130b12032b8b386b086b076b685b285827387637063b68265826082b0628062b6528632653271327261b721876061308620b183706365826082806286738721b39872638163b18293626032)) = box12269_12_gram41_run0 := by decide +kernel

private def box12269_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram41_run0.bind (run row12269Orientation.signs 9 0xb721b18081302130b12032b8b386b086b076))).map Grid.toRows)
private def box12269_12_gram41_run32 : Option (Grid 12) := box12269_12_gram41_run32Rows.map Grid.ofRows
private theorem box12269_12_gram41_run32_eq : (box12269_12_gram41_run0.bind (run row12269Orientation.signs 9 0xb721b18081302130b12032b8b386b086b076)) = box12269_12_gram41_run32 := by decide +kernel

private theorem box12269_12_gram41_run : box12269_12_gram37_right.bind (run row12269Orientation.signs 41 0xb721b18081302130b12032b8b386b086b076b685b285827387637063b68265826082b0628062b6528632653271327261b721876061308620b183706365826082806286738721b39872638163b18293626032) = box12269_12_gram41_run32 :=
  run_from_eq row12269Orientation.signs 32 9 0xb721b18081302130b12032b8b386b086b076b685b285827387637063b68265826082b0628062b6528632653271327261b721876061308620b183706365826082806286738721b39872638163b18293626032 box12269_12_gram41_run0_eq (box12269_12_gram41_run32_eq)

def box12269_12_gram41 : Tree 12 := .close 41 0xb721b18081302130b12032b8b386b086b076b685b285827387637063b68265826082b0628062b6528632653271327261b721876061308620b183706365826082806286738721b39872638163b18293626032
private theorem box12269_12_gram41_checked : box12269_12_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram41_run (by decide +kernel)

def box12269_12_gram37 : Tree 12 := .split 1 0xb285 3 6 (94839057151026) box12269_12_gram38 box12269_12_gram41
private theorem box12269_12_gram37_checked : box12269_12_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram37_run box12269_12_gram37_left_eq box12269_12_gram37_right_eq box12269_12_gram38_checked box12269_12_gram41_checked

private def box12269_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_12_gram36_right.bind (run row12269Orientation.signs 4 0x8163618286328132))).map Grid.toRows)
private def box12269_12_gram42_run0 : Option (Grid 12) := box12269_12_gram42_run0Rows.map Grid.ofRows
private theorem box12269_12_gram42_run0_eq : (box12269_12_gram36_right.bind (run row12269Orientation.signs 4 0x8163618286328132)) = box12269_12_gram42_run0 := by decide +kernel

private theorem box12269_12_gram42_run : box12269_12_gram36_right.bind (run row12269Orientation.signs 4 0x8163618286328132) = box12269_12_gram42_run0 :=
  box12269_12_gram42_run0_eq

def box12269_12_gram42 : Tree 12 := .close 4 0x8163618286328132
private theorem box12269_12_gram42_checked : box12269_12_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_12_gram42_run (by decide +kernel)

def box12269_12_gram36 : Tree 12 := .split 2 0x61322130 2 8 (-58688933045737) box12269_12_gram37 box12269_12_gram42
private theorem box12269_12_gram36_checked : box12269_12_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram36_run box12269_12_gram36_left_eq box12269_12_gram36_right_eq box12269_12_gram37_checked box12269_12_gram42_checked

def box12269_12_gram32 : Tree 12 := .split 1 0x6130 2 3 (58688933198765) box12269_12_gram33 box12269_12_gram36
private theorem box12269_12_gram32_checked : box12269_12_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram32_run box12269_12_gram32_left_eq box12269_12_gram32_right_eq box12269_12_gram33_checked box12269_12_gram36_checked

def box12269_12_gram20 : Tree 12 := .split 0 0x0 3 6 (72088758595503) box12269_12_gram21 box12269_12_gram32
private theorem box12269_12_gram20_checked : box12269_12_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_12_gram20_run box12269_12_gram20_left_eq box12269_12_gram20_right_eq box12269_12_gram21_checked box12269_12_gram32_checked

def box12269_12_gram2 : Tree 12 := .split 0 0x0 2 8 (-90789704607015) box12269_12_gram3 box12269_12_gram20
theorem box12269_12_gram2_checked : box12269_12_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram2_run box12269_12_gram2_left_eq box12269_12_gram2_right_eq box12269_12_gram3_checked box12269_12_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

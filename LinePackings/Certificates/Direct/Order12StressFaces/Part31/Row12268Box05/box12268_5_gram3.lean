module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box05.Bounds

/-! # Gram checks for row 12268 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram2_left.bind (run row12268Orientation.signs 4 0x64ba64b965b7b386))).map Grid.toRows)
private def box12268_5_gram3_run0 : Option (Grid 12) := box12268_5_gram3_run0Rows.map Grid.ofRows
private theorem box12268_5_gram3_run0_eq : (box12268_5_gram2_left.bind (run row12268Orientation.signs 4 0x64ba64b965b7b386)) = box12268_5_gram3_run0 := by decide +kernel

private theorem box12268_5_gram3_run : box12268_5_gram2_left.bind (run row12268Orientation.signs 4 0x64ba64b965b7b386) = box12268_5_gram3_run0 :=
  box12268_5_gram3_run0_eq

private def box12268_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram3_run0 0 0 6 8 (-65738790323292) false).map Grid.toRows)
private def box12268_5_gram3_left : Option (Grid 12) := box12268_5_gram3_leftRows.map Grid.ofRows
private theorem box12268_5_gram3_left_eq : splitChild? row12268Orientation.signs box12268_5_gram3_run0 0 0 6 8 (-65738790323292) false = box12268_5_gram3_left := by decide +kernel

private def box12268_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram3_run0 0 0 6 8 (-65738790323292) true).map Grid.toRows)
private def box12268_5_gram3_right : Option (Grid 12) := box12268_5_gram3_rightRows.map Grid.ofRows
private theorem box12268_5_gram3_right_eq : splitChild? row12268Orientation.signs box12268_5_gram3_run0 0 0 6 8 (-65738790323292) true = box12268_5_gram3_right := by decide +kernel

private def box12268_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram3_left.bind (run row12268Orientation.signs 25 0xa17661a4a194a753a9b2a5b291b2b132a1326132213032b8a37682b5b285b183617363b7a7b692b682b6b386a3869286b685))).map Grid.toRows)
private def box12268_5_gram4_run0 : Option (Grid 12) := box12268_5_gram4_run0Rows.map Grid.ofRows
private theorem box12268_5_gram4_run0_eq : (box12268_5_gram3_left.bind (run row12268Orientation.signs 25 0xa17661a4a194a753a9b2a5b291b2b132a1326132213032b8a37682b5b285b183617363b7a7b692b682b6b386a3869286b685)) = box12268_5_gram4_run0 := by decide +kernel

private theorem box12268_5_gram4_run : box12268_5_gram3_left.bind (run row12268Orientation.signs 25 0xa17661a4a194a753a9b2a5b291b2b132a1326132213032b8a37682b5b285b183617363b7a7b692b682b6b386a3869286b685) = box12268_5_gram4_run0 :=
  box12268_5_gram4_run0_eq

def box12268_5_gram4 : Tree 12 := .close 25 0xa17661a4a194a753a9b2a5b291b2b132a1326132213032b8a37682b5b285b183617363b7a7b692b682b6b386a3869286b685
private theorem box12268_5_gram4_checked : box12268_5_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram4_run (by decide +kernel)

private theorem box12268_5_gram5_run : box12268_5_gram3_right.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram3_right :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram3_right

private def box12268_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram3_right 0 0 6 11 (-152502312496477) false).map Grid.toRows)
private def box12268_5_gram5_left : Option (Grid 12) := box12268_5_gram5_leftRows.map Grid.ofRows
private theorem box12268_5_gram5_left_eq : splitChild? row12268Orientation.signs box12268_5_gram3_right 0 0 6 11 (-152502312496477) false = box12268_5_gram5_left := by decide +kernel

private def box12268_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram3_right 0 0 6 11 (-152502312496477) true).map Grid.toRows)
private def box12268_5_gram5_right : Option (Grid 12) := box12268_5_gram5_rightRows.map Grid.ofRows
private theorem box12268_5_gram5_right_eq : splitChild? row12268Orientation.signs box12268_5_gram3_right 0 0 6 11 (-152502312496477) true = box12268_5_gram5_right := by decide +kernel

private def box12268_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12268_5_gram6_run0 : Option (Grid 12) := box12268_5_gram6_run0Rows.map Grid.ofRows
private theorem box12268_5_gram6_run0_eq : (box12268_5_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6)) = box12268_5_gram6_run0 := by decide +kernel

private theorem box12268_5_gram6_run : box12268_5_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6) = box12268_5_gram6_run0 :=
  box12268_5_gram6_run0_eq

def box12268_5_gram6 : Tree 12 := .close 3 0x82b5b28582b6
private theorem box12268_5_gram6_checked : box12268_5_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram6_run (by decide +kernel)

private def box12268_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram5_right.bind (run row12268Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box12268_5_gram7_run0 : Option (Grid 12) := box12268_5_gram7_run0Rows.map Grid.ofRows
private theorem box12268_5_gram7_run0_eq : (box12268_5_gram5_right.bind (run row12268Orientation.signs 1 0x63b7)) = box12268_5_gram7_run0 := by decide +kernel

private theorem box12268_5_gram7_run : box12268_5_gram5_right.bind (run row12268Orientation.signs 1 0x63b7) = box12268_5_gram7_run0 :=
  box12268_5_gram7_run0_eq

private def box12268_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram7_run0 0 0 6 8 (-42361172280489) false).map Grid.toRows)
private def box12268_5_gram7_left : Option (Grid 12) := box12268_5_gram7_leftRows.map Grid.ofRows
private theorem box12268_5_gram7_left_eq : splitChild? row12268Orientation.signs box12268_5_gram7_run0 0 0 6 8 (-42361172280489) false = box12268_5_gram7_left := by decide +kernel

private def box12268_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram7_run0 0 0 6 8 (-42361172280489) true).map Grid.toRows)
private def box12268_5_gram7_right : Option (Grid 12) := box12268_5_gram7_rightRows.map Grid.ofRows
private theorem box12268_5_gram7_right_eq : splitChild? row12268Orientation.signs box12268_5_gram7_run0 0 0 6 8 (-42361172280489) true = box12268_5_gram7_right := by decide +kernel

private def box12268_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram7_left.bind (run row12268Orientation.signs 32 0xa17661a4a194a753a9b2a5b291b2b132a132a321613021303210328682b5b285b1a4a194a9b291b2b1a26082a13260322130a386a28692863286a37682b5b285b17363b782b6b386))).map Grid.toRows)
private def box12268_5_gram8_run0 : Option (Grid 12) := box12268_5_gram8_run0Rows.map Grid.ofRows
private theorem box12268_5_gram8_run0_eq : (box12268_5_gram7_left.bind (run row12268Orientation.signs 32 0xa17661a4a194a753a9b2a5b291b2b132a132a321613021303210328682b5b285b1a4a194a9b291b2b1a26082a13260322130a386a28692863286a37682b5b285b17363b782b6b386)) = box12268_5_gram8_run0 := by decide +kernel

private def box12268_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram8_run0.bind (run row12268Orientation.signs 4 0xa17661a4a194a753))).map Grid.toRows)
private def box12268_5_gram8_run32 : Option (Grid 12) := box12268_5_gram8_run32Rows.map Grid.ofRows
private theorem box12268_5_gram8_run32_eq : (box12268_5_gram8_run0.bind (run row12268Orientation.signs 4 0xa17661a4a194a753)) = box12268_5_gram8_run32 := by decide +kernel

private theorem box12268_5_gram8_run : box12268_5_gram7_left.bind (run row12268Orientation.signs 36 0xa17661a4a194a753a9b2a5b291b2b132a132a321613021303210328682b5b285b1a4a194a9b291b2b1a26082a13260322130a386a28692863286a37682b5b285b17363b782b6b386) = box12268_5_gram8_run32 :=
  run_from_eq row12268Orientation.signs 32 4 0xa17661a4a194a753a9b2a5b291b2b132a132a321613021303210328682b5b285b1a4a194a9b291b2b1a26082a13260322130a386a28692863286a37682b5b285b17363b782b6b386 box12268_5_gram8_run0_eq (box12268_5_gram8_run32_eq)

def box12268_5_gram8 : Tree 12 := .close 36 0xa17661a4a194a753a9b2a5b291b2b132a132a321613021303210328682b5b285b1a4a194a9b291b2b1a26082a13260322130a386a28692863286a37682b5b285b17363b782b6b386
private theorem box12268_5_gram8_checked : box12268_5_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram8_run (by decide +kernel)

private theorem box12268_5_gram9_run : box12268_5_gram7_right.bind (run row12268Orientation.signs 0 0x0) = box12268_5_gram7_right :=
  run_from_zero row12268Orientation.signs 0 box12268_5_gram7_right

private def box12268_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram7_right 0 0 6 11 (-132498169452688) false).map Grid.toRows)
private def box12268_5_gram9_left : Option (Grid 12) := box12268_5_gram9_leftRows.map Grid.ofRows
private theorem box12268_5_gram9_left_eq : splitChild? row12268Orientation.signs box12268_5_gram7_right 0 0 6 11 (-132498169452688) false = box12268_5_gram9_left := by decide +kernel

private def box12268_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram7_right 0 0 6 11 (-132498169452688) true).map Grid.toRows)
private def box12268_5_gram9_right : Option (Grid 12) := box12268_5_gram9_rightRows.map Grid.ofRows
private theorem box12268_5_gram9_right_eq : splitChild? row12268Orientation.signs box12268_5_gram7_right 0 0 6 11 (-132498169452688) true = box12268_5_gram9_right := by decide +kernel

private def box12268_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram9_left.bind (run row12268Orientation.signs 25 0x61a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b376a37682b5b285617364ba64b963b792b682b6b386))).map Grid.toRows)
private def box12268_5_gram10_run0 : Option (Grid 12) := box12268_5_gram10_run0Rows.map Grid.ofRows
private theorem box12268_5_gram10_run0_eq : (box12268_5_gram9_left.bind (run row12268Orientation.signs 25 0x61a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b376a37682b5b285617364ba64b963b792b682b6b386)) = box12268_5_gram10_run0 := by decide +kernel

private theorem box12268_5_gram10_run : box12268_5_gram9_left.bind (run row12268Orientation.signs 25 0x61a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b376a37682b5b285617364ba64b963b792b682b6b386) = box12268_5_gram10_run0 :=
  box12268_5_gram10_run0_eq

def box12268_5_gram10 : Tree 12 := .close 25 0x61a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b376a37682b5b285617364ba64b963b792b682b6b386
private theorem box12268_5_gram10_checked : box12268_5_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram10_run (by decide +kernel)

private def box12268_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram9_right.bind (run row12268Orientation.signs 8 0x437554ba549774a6a586958665b8a7b6))).map Grid.toRows)
private def box12268_5_gram11_run0 : Option (Grid 12) := box12268_5_gram11_run0Rows.map Grid.ofRows
private theorem box12268_5_gram11_run0_eq : (box12268_5_gram9_right.bind (run row12268Orientation.signs 8 0x437554ba549774a6a586958665b8a7b6)) = box12268_5_gram11_run0 := by decide +kernel

private theorem box12268_5_gram11_run : box12268_5_gram9_right.bind (run row12268Orientation.signs 8 0x437554ba549774a6a586958665b8a7b6) = box12268_5_gram11_run0 :=
  box12268_5_gram11_run0_eq

private def box12268_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram11_run0 0 0 6 8 (-30672363259088) false).map Grid.toRows)
private def box12268_5_gram11_left : Option (Grid 12) := box12268_5_gram11_leftRows.map Grid.ofRows
private theorem box12268_5_gram11_left_eq : splitChild? row12268Orientation.signs box12268_5_gram11_run0 0 0 6 8 (-30672363259088) false = box12268_5_gram11_left := by decide +kernel

private def box12268_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_5_gram11_run0 0 0 6 8 (-30672363259088) true).map Grid.toRows)
private def box12268_5_gram11_right : Option (Grid 12) := box12268_5_gram11_rightRows.map Grid.ofRows
private theorem box12268_5_gram11_right_eq : splitChild? row12268Orientation.signs box12268_5_gram11_run0 0 0 6 8 (-30672363259088) true = box12268_5_gram11_right := by decide +kernel

private def box12268_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram11_left.bind (run row12268Orientation.signs 32 0x9431932143212130321021b9b197429692863286b18682b5b285b194619491747453213043103210549782b5b28591a48173a9b2a13240312130431054baa5869586a3865386a2869286328682b5b2854375403154ba75b865b853b8a3b763b75497a8b687b682b687a6a5869586b386))).map Grid.toRows)
private def box12268_5_gram12_run0 : Option (Grid 12) := box12268_5_gram12_run0Rows.map Grid.ofRows
private theorem box12268_5_gram12_run0_eq : (box12268_5_gram11_left.bind (run row12268Orientation.signs 32 0x9431932143212130321021b9b197429692863286b18682b5b285b194619491747453213043103210549782b5b28591a48173a9b2a13240312130431054baa5869586a3865386a2869286328682b5b2854375403154ba75b865b853b8a3b763b75497a8b687b682b687a6a5869586b386)) = box12268_5_gram12_run0 := by decide +kernel

private def box12268_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram12_run0.bind (run row12268Orientation.signs 24 0x9431932143212130321021b9b197429692863286b18682b5b285b194619491747453213043103210549782b5b28591a4))).map Grid.toRows)
private def box12268_5_gram12_run32 : Option (Grid 12) := box12268_5_gram12_run32Rows.map Grid.ofRows
private theorem box12268_5_gram12_run32_eq : (box12268_5_gram12_run0.bind (run row12268Orientation.signs 24 0x9431932143212130321021b9b197429692863286b18682b5b285b194619491747453213043103210549782b5b28591a4)) = box12268_5_gram12_run32 := by decide +kernel

private theorem box12268_5_gram12_run : box12268_5_gram11_left.bind (run row12268Orientation.signs 56 0x9431932143212130321021b9b197429692863286b18682b5b285b194619491747453213043103210549782b5b28591a48173a9b2a13240312130431054baa5869586a3865386a2869286328682b5b2854375403154ba75b865b853b8a3b763b75497a8b687b682b687a6a5869586b386) = box12268_5_gram12_run32 :=
  run_from_eq row12268Orientation.signs 32 24 0x9431932143212130321021b9b197429692863286b18682b5b285b194619491747453213043103210549782b5b28591a48173a9b2a13240312130431054baa5869586a3865386a2869286328682b5b2854375403154ba75b865b853b8a3b763b75497a8b687b682b687a6a5869586b386 box12268_5_gram12_run0_eq (box12268_5_gram12_run32_eq)

def box12268_5_gram12 : Tree 12 := .close 56 0x9431932143212130321021b9b197429692863286b18682b5b285b194619491747453213043103210549782b5b28591a48173a9b2a13240312130431054baa5869586a3865386a2869286328682b5b2854375403154ba75b865b853b8a3b763b75497a8b687b682b687a6a5869586b386
private theorem box12268_5_gram12_checked : box12268_5_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_5_gram12_run (by decide +kernel)

private def box12268_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram11_right.bind (run row12268Orientation.signs 32 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a5869586a3865386b286a2863286508643758265b073706360524031431054ba65b853b8a3b763b75497a8b687b687a684a684964296a5869586b386928650864031))).map Grid.toRows)
private def box12268_5_gram13_run0 : Option (Grid 12) := box12268_5_gram13_run0Rows.map Grid.ofRows
private theorem box12268_5_gram13_run0_eq : (box12268_5_gram11_right.bind (run row12268Orientation.signs 32 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a5869586a3865386b286a2863286508643758265b073706360524031431054ba65b853b8a3b763b75497a8b687b687a684a684964296a5869586b386928650864031)) = box12268_5_gram13_run0 := by decide +kernel

private def box12268_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram13_run0.bind (run row12268Orientation.signs 32 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a586))).map Grid.toRows)
private def box12268_5_gram13_run32 : Option (Grid 12) := box12268_5_gram13_run32Rows.map Grid.ofRows
private theorem box12268_5_gram13_run32_eq : (box12268_5_gram13_run0.bind (run row12268Orientation.signs 32 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a586)) = box12268_5_gram13_run32 := by decide +kernel

private def box12268_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_5_gram13_run32.bind (run row12268Orientation.signs 5 0x209690a4a09460949074))).map Grid.toRows)
private def box12268_5_gram13_run64 : Option (Grid 12) := box12268_5_gram13_run64Rows.map Grid.ofRows
private theorem box12268_5_gram13_run64_eq : (box12268_5_gram13_run32.bind (run row12268Orientation.signs 5 0x209690a4a09460949074)) = box12268_5_gram13_run64 := by decide +kernel

private theorem box12268_5_gram13_run : box12268_5_gram11_right.bind (run row12268Orientation.signs 69 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a5869586a3865386b286a2863286508643758265b073706360524031431054ba65b853b8a3b763b75497a8b687b687a684a684964296a5869586b386928650864031) = box12268_5_gram13_run64 :=
  run_from_eq row12268Orientation.signs 32 37 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a5869586a3865386b286a2863286508643758265b073706360524031431054ba65b853b8a3b763b75497a8b687b687a684a684964296a5869586b386928650864031 box12268_5_gram13_run0_eq (run_from_eq row12268Orientation.signs 32 5 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a586 box12268_5_gram13_run32_eq (box12268_5_gram13_run64_eq))

def box12268_5_gram13 : Tree 12 := .close 69 0x209690a4a09460949074745390b2b0a240a26052a0429041403142a064804310b086a08690865086a076437591a4b063745360826052a13240312130431054ba75b8549787a6a986a5869586a3865386b286a2863286508643758265b073706360524031431054ba65b853b8a3b763b75497a8b687b687a684a684964296a5869586b386928650864031
private theorem box12268_5_gram13_checked : box12268_5_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box12268_5_gram13_run (by decide +kernel)

def box12268_5_gram11 : Tree 12 := .split 8 0x437554ba549774a6a586958665b8a7b6 6 8 (-30672363259088) box12268_5_gram12 box12268_5_gram13
private theorem box12268_5_gram11_checked : box12268_5_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram11_run box12268_5_gram11_left_eq box12268_5_gram11_right_eq box12268_5_gram12_checked box12268_5_gram13_checked

def box12268_5_gram9 : Tree 12 := .split 0 0x0 6 11 (-132498169452688) box12268_5_gram10 box12268_5_gram11
private theorem box12268_5_gram9_checked : box12268_5_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram9_run box12268_5_gram9_left_eq box12268_5_gram9_right_eq box12268_5_gram10_checked box12268_5_gram11_checked

def box12268_5_gram7 : Tree 12 := .split 1 0x63b7 6 8 (-42361172280489) box12268_5_gram8 box12268_5_gram9
private theorem box12268_5_gram7_checked : box12268_5_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram7_run box12268_5_gram7_left_eq box12268_5_gram7_right_eq box12268_5_gram8_checked box12268_5_gram9_checked

def box12268_5_gram5 : Tree 12 := .split 0 0x0 6 11 (-152502312496477) box12268_5_gram6 box12268_5_gram7
private theorem box12268_5_gram5_checked : box12268_5_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_5_gram5_run box12268_5_gram5_left_eq box12268_5_gram5_right_eq box12268_5_gram6_checked box12268_5_gram7_checked

def box12268_5_gram3 : Tree 12 := .split 4 0x64ba64b965b7b386 6 8 (-65738790323292) box12268_5_gram4 box12268_5_gram5
theorem box12268_5_gram3_checked : box12268_5_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_5_gram3_run box12268_5_gram3_left_eq box12268_5_gram3_right_eq box12268_5_gram4_checked box12268_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

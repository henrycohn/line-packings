module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box03.Bounds

/-! # Gram checks for row 12268 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_3_gram2_run : box12268_3_gram0_right.bind (run row12268Orientation.signs 0 0x0) = box12268_3_gram0_right :=
  run_from_zero row12268Orientation.signs 0 box12268_3_gram0_right

private def box12268_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram0_right 0 0 6 11 (-111046945961444) false).map Grid.toRows)
private def box12268_3_gram2_left : Option (Grid 12) := box12268_3_gram2_leftRows.map Grid.ofRows
private theorem box12268_3_gram2_left_eq : splitChild? row12268Orientation.signs box12268_3_gram0_right 0 0 6 11 (-111046945961444) false = box12268_3_gram2_left := by decide +kernel

private def box12268_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram0_right 0 0 6 11 (-111046945961444) true).map Grid.toRows)
private def box12268_3_gram2_right : Option (Grid 12) := box12268_3_gram2_rightRows.map Grid.ofRows
private theorem box12268_3_gram2_right_eq : splitChild? row12268Orientation.signs box12268_3_gram0_right 0 0 6 11 (-111046945961444) true = box12268_3_gram2_right := by decide +kernel

private def box12268_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386))).map Grid.toRows)
private def box12268_3_gram3_run0 : Option (Grid 12) := box12268_3_gram3_run0Rows.map Grid.ofRows
private theorem box12268_3_gram3_run0_eq : (box12268_3_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386)) = box12268_3_gram3_run0 := by decide +kernel

private theorem box12268_3_gram3_run : box12268_3_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386) = box12268_3_gram3_run0 :=
  box12268_3_gram3_run0_eq

private def box12268_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram3_run0 0 0 6 8 (-63937605559043) false).map Grid.toRows)
private def box12268_3_gram3_left : Option (Grid 12) := box12268_3_gram3_leftRows.map Grid.ofRows
private theorem box12268_3_gram3_left_eq : splitChild? row12268Orientation.signs box12268_3_gram3_run0 0 0 6 8 (-63937605559043) false = box12268_3_gram3_left := by decide +kernel

private def box12268_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram3_run0 0 0 6 8 (-63937605559043) true).map Grid.toRows)
private def box12268_3_gram3_right : Option (Grid 12) := box12268_3_gram3_rightRows.map Grid.ofRows
private theorem box12268_3_gram3_right_eq : splitChild? row12268Orientation.signs box12268_3_gram3_run0 0 0 6 8 (-63937605559043) true = box12268_3_gram3_right := by decide +kernel

private def box12268_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram3_left.bind (run row12268Orientation.signs 15 0x21a7a7b6a19491b2a982b682213072b932b8928682b5b285b18382b6b386))).map Grid.toRows)
private def box12268_3_gram4_run0 : Option (Grid 12) := box12268_3_gram4_run0Rows.map Grid.ofRows
private theorem box12268_3_gram4_run0_eq : (box12268_3_gram3_left.bind (run row12268Orientation.signs 15 0x21a7a7b6a19491b2a982b682213072b932b8928682b5b285b18382b6b386)) = box12268_3_gram4_run0 := by decide +kernel

private theorem box12268_3_gram4_run : box12268_3_gram3_left.bind (run row12268Orientation.signs 15 0x21a7a7b6a19491b2a982b682213072b932b8928682b5b285b18382b6b386) = box12268_3_gram4_run0 :=
  box12268_3_gram4_run0_eq

def box12268_3_gram4 : Tree 12 := .close 15 0x21a7a7b6a19491b2a982b682213072b932b8928682b5b285b18382b6b386
private theorem box12268_3_gram4_checked : box12268_3_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram4_run (by decide +kernel)

private theorem box12268_3_gram5_run : box12268_3_gram3_right.bind (run row12268Orientation.signs 0 0x0) = box12268_3_gram3_right :=
  run_from_zero row12268Orientation.signs 0 box12268_3_gram3_right

private def box12268_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram3_right 0 0 6 11 (-153904062098063) false).map Grid.toRows)
private def box12268_3_gram5_left : Option (Grid 12) := box12268_3_gram5_leftRows.map Grid.ofRows
private theorem box12268_3_gram5_left_eq : splitChild? row12268Orientation.signs box12268_3_gram3_right 0 0 6 11 (-153904062098063) false = box12268_3_gram5_left := by decide +kernel

private def box12268_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram3_right 0 0 6 11 (-153904062098063) true).map Grid.toRows)
private def box12268_3_gram5_right : Option (Grid 12) := box12268_3_gram5_rightRows.map Grid.ofRows
private theorem box12268_3_gram5_right_eq : splitChild? row12268Orientation.signs box12268_3_gram3_right 0 0 6 11 (-153904062098063) true = box12268_3_gram5_right := by decide +kernel

private def box12268_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12268_3_gram6_run0 : Option (Grid 12) := box12268_3_gram6_run0Rows.map Grid.ofRows
private theorem box12268_3_gram6_run0_eq : (box12268_3_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6)) = box12268_3_gram6_run0 := by decide +kernel

private theorem box12268_3_gram6_run : box12268_3_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6) = box12268_3_gram6_run0 :=
  box12268_3_gram6_run0_eq

def box12268_3_gram6 : Tree 12 := .close 3 0x82b5b28582b6
private theorem box12268_3_gram6_checked : box12268_3_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram6_run (by decide +kernel)

private def box12268_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram5_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6))).map Grid.toRows)
private def box12268_3_gram7_run0 : Option (Grid 12) := box12268_3_gram7_run0Rows.map Grid.ofRows
private theorem box12268_3_gram7_run0_eq : (box12268_3_gram5_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6)) = box12268_3_gram7_run0 := by decide +kernel

private theorem box12268_3_gram7_run : box12268_3_gram5_right.bind (run row12268Orientation.signs 3 0xa3b763b7a7b6) = box12268_3_gram7_run0 :=
  box12268_3_gram7_run0_eq

private def box12268_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram7_run0 0 0 6 8 (-40382935357843) false).map Grid.toRows)
private def box12268_3_gram7_left : Option (Grid 12) := box12268_3_gram7_leftRows.map Grid.ofRows
private theorem box12268_3_gram7_left_eq : splitChild? row12268Orientation.signs box12268_3_gram7_run0 0 0 6 8 (-40382935357843) false = box12268_3_gram7_left := by decide +kernel

private def box12268_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram7_run0 0 0 6 8 (-40382935357843) true).map Grid.toRows)
private def box12268_3_gram7_right : Option (Grid 12) := box12268_3_gram7_rightRows.map Grid.ofRows
private theorem box12268_3_gram7_right_eq : splitChild? row12268Orientation.signs box12268_3_gram7_run0 0 0 6 8 (-40382935357843) true = box12268_3_gram7_right := by decide +kernel

private def box12268_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram7_left.bind (run row12268Orientation.signs 32 0x61bab186b176a17661a4a194a9b291b2b152b132a1326132213032105197a2869286328682b5b28591a4a9b2a132213051209586a3869286328682b5b28561735073706365b863b782b6b386))).map Grid.toRows)
private def box12268_3_gram8_run0 : Option (Grid 12) := box12268_3_gram8_run0Rows.map Grid.ofRows
private theorem box12268_3_gram8_run0_eq : (box12268_3_gram7_left.bind (run row12268Orientation.signs 32 0x61bab186b176a17661a4a194a9b291b2b152b132a1326132213032105197a2869286328682b5b28591a4a9b2a132213051209586a3869286328682b5b28561735073706365b863b782b6b386)) = box12268_3_gram8_run0 := by decide +kernel

private def box12268_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram8_run0.bind (run row12268Orientation.signs 6 0x61bab186b176a17661a4a194))).map Grid.toRows)
private def box12268_3_gram8_run32 : Option (Grid 12) := box12268_3_gram8_run32Rows.map Grid.ofRows
private theorem box12268_3_gram8_run32_eq : (box12268_3_gram8_run0.bind (run row12268Orientation.signs 6 0x61bab186b176a17661a4a194)) = box12268_3_gram8_run32 := by decide +kernel

private theorem box12268_3_gram8_run : box12268_3_gram7_left.bind (run row12268Orientation.signs 38 0x61bab186b176a17661a4a194a9b291b2b152b132a1326132213032105197a2869286328682b5b28591a4a9b2a132213051209586a3869286328682b5b28561735073706365b863b782b6b386) = box12268_3_gram8_run32 :=
  run_from_eq row12268Orientation.signs 32 6 0x61bab186b176a17661a4a194a9b291b2b152b132a1326132213032105197a2869286328682b5b28591a4a9b2a132213051209586a3869286328682b5b28561735073706365b863b782b6b386 box12268_3_gram8_run0_eq (box12268_3_gram8_run32_eq)

def box12268_3_gram8 : Tree 12 := .close 38 0x61bab186b176a17661a4a194a9b291b2b152b132a1326132213032105197a2869286328682b5b28591a4a9b2a132213051209586a3869286328682b5b28561735073706365b863b782b6b386
private theorem box12268_3_gram8_checked : box12268_3_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram8_run (by decide +kernel)

private def box12268_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram7_right.bind (run row12268Orientation.signs 1 0xb286))).map Grid.toRows)
private def box12268_3_gram9_run0 : Option (Grid 12) := box12268_3_gram9_run0Rows.map Grid.ofRows
private theorem box12268_3_gram9_run0_eq : (box12268_3_gram7_right.bind (run row12268Orientation.signs 1 0xb286)) = box12268_3_gram9_run0 := by decide +kernel

private theorem box12268_3_gram9_run : box12268_3_gram7_right.bind (run row12268Orientation.signs 1 0xb286) = box12268_3_gram9_run0 :=
  box12268_3_gram9_run0_eq

private def box12268_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram9_run0 0 0 6 11 (-132475504029754) false).map Grid.toRows)
private def box12268_3_gram9_left : Option (Grid 12) := box12268_3_gram9_leftRows.map Grid.ofRows
private theorem box12268_3_gram9_left_eq : splitChild? row12268Orientation.signs box12268_3_gram9_run0 0 0 6 11 (-132475504029754) false = box12268_3_gram9_left := by decide +kernel

private def box12268_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram9_run0 0 0 6 11 (-132475504029754) true).map Grid.toRows)
private def box12268_3_gram9_right : Option (Grid 12) := box12268_3_gram9_rightRows.map Grid.ofRows
private theorem box12268_3_gram9_right_eq : splitChild? row12268Orientation.signs box12268_3_gram9_run0 0 0 6 11 (-132475504029754) true = box12268_3_gram9_right := by decide +kernel

private def box12268_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram9_left.bind (run row12268Orientation.signs 29 0xb1a6b186b176b1a461a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b792b682b6b38682b5))).map Grid.toRows)
private def box12268_3_gram10_run0 : Option (Grid 12) := box12268_3_gram10_run0Rows.map Grid.ofRows
private theorem box12268_3_gram10_run0_eq : (box12268_3_gram9_left.bind (run row12268Orientation.signs 29 0xb1a6b186b176b1a461a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b792b682b6b38682b5)) = box12268_3_gram10_run0 := by decide +kernel

private theorem box12268_3_gram10_run : box12268_3_gram9_left.bind (run row12268Orientation.signs 29 0xb1a6b186b176b1a461a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b792b682b6b38682b5) = box12268_3_gram10_run0 :=
  box12268_3_gram10_run0_eq

def box12268_3_gram10 : Tree 12 := .close 29 0xb1a6b186b176b1a461a4618381a2a142a1323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b792b682b6b38682b5
private theorem box12268_3_gram10_checked : box12268_3_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram10_run (by decide +kernel)

private def box12268_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram9_right.bind (run row12268Orientation.signs 3 0x74a665b8a7b6))).map Grid.toRows)
private def box12268_3_gram11_run0 : Option (Grid 12) := box12268_3_gram11_run0Rows.map Grid.ofRows
private theorem box12268_3_gram11_run0_eq : (box12268_3_gram9_right.bind (run row12268Orientation.signs 3 0x74a665b8a7b6)) = box12268_3_gram11_run0 := by decide +kernel

private theorem box12268_3_gram11_run : box12268_3_gram9_right.bind (run row12268Orientation.signs 3 0x74a665b8a7b6) = box12268_3_gram11_run0 :=
  box12268_3_gram11_run0_eq

private def box12268_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram11_run0 0 0 6 8 (-28605600257243) false).map Grid.toRows)
private def box12268_3_gram11_left : Option (Grid 12) := box12268_3_gram11_leftRows.map Grid.ofRows
private theorem box12268_3_gram11_left_eq : splitChild? row12268Orientation.signs box12268_3_gram11_run0 0 0 6 8 (-28605600257243) false = box12268_3_gram11_left := by decide +kernel

private def box12268_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram11_run0 0 0 6 8 (-28605600257243) true).map Grid.toRows)
private def box12268_3_gram11_right : Option (Grid 12) := box12268_3_gram11_rightRows.map Grid.ofRows
private theorem box12268_3_gram11_right_eq : splitChild? row12268Orientation.signs box12268_3_gram11_run0 0 0 6 8 (-28605600257243) true = box12268_3_gram11_right := by decide +kernel

private def box12268_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram11_left.bind (run row12268Orientation.signs 32 0x926121303210619881b7b1972196328661949174745321304310321063b7403121304310321054974375b1a4a1324031213054ba75b8549787a6a5869586b386a38653869286328643758265617354ba75b865b853b863b75497a8b687b682b687a6a5869586b386))).map Grid.toRows)
private def box12268_3_gram12_run0 : Option (Grid 12) := box12268_3_gram12_run0Rows.map Grid.ofRows
private theorem box12268_3_gram12_run0_eq : (box12268_3_gram11_left.bind (run row12268Orientation.signs 32 0x926121303210619881b7b1972196328661949174745321304310321063b7403121304310321054974375b1a4a1324031213054ba75b8549787a6a5869586b386a38653869286328643758265617354ba75b865b853b863b75497a8b687b682b687a6a5869586b386)) = box12268_3_gram12_run0 := by decide +kernel

private def box12268_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram12_run0.bind (run row12268Orientation.signs 20 0x926121303210619881b7b1972196328661949174745321304310321063b740312130431032105497))).map Grid.toRows)
private def box12268_3_gram12_run32 : Option (Grid 12) := box12268_3_gram12_run32Rows.map Grid.ofRows
private theorem box12268_3_gram12_run32_eq : (box12268_3_gram12_run0.bind (run row12268Orientation.signs 20 0x926121303210619881b7b1972196328661949174745321304310321063b740312130431032105497)) = box12268_3_gram12_run32 := by decide +kernel

private theorem box12268_3_gram12_run : box12268_3_gram11_left.bind (run row12268Orientation.signs 52 0x926121303210619881b7b1972196328661949174745321304310321063b7403121304310321054974375b1a4a1324031213054ba75b8549787a6a5869586b386a38653869286328643758265617354ba75b865b853b863b75497a8b687b682b687a6a5869586b386) = box12268_3_gram12_run32 :=
  run_from_eq row12268Orientation.signs 32 20 0x926121303210619881b7b1972196328661949174745321304310321063b7403121304310321054974375b1a4a1324031213054ba75b8549787a6a5869586b386a38653869286328643758265617354ba75b865b853b863b75497a8b687b682b687a6a5869586b386 box12268_3_gram12_run0_eq (box12268_3_gram12_run32_eq)

def box12268_3_gram12 : Tree 12 := .close 52 0x926121303210619881b7b1972196328661949174745321304310321063b7403121304310321054974375b1a4a1324031213054ba75b8549787a6a5869586b386a38653869286328643758265617354ba75b865b853b863b75497a8b687b682b687a6a5869586b386
private theorem box12268_3_gram12_checked : box12268_3_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram12_run (by decide +kernel)

private def box12268_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram11_right.bind (run row12268Orientation.signs 32 0x219661a491747453a142a13242a06480613021304310321053863286a086a076608260524031213054ba63b75497a5869586b386a386a286328650864375826565b853b85498a3b763b7549784a6849642969586b3869286))).map Grid.toRows)
private def box12268_3_gram13_run0 : Option (Grid 12) := box12268_3_gram13_run0Rows.map Grid.ofRows
private theorem box12268_3_gram13_run0_eq : (box12268_3_gram11_right.bind (run row12268Orientation.signs 32 0x219661a491747453a142a13242a06480613021304310321053863286a086a076608260524031213054ba63b75497a5869586b386a386a286328650864375826565b853b85498a3b763b7549784a6849642969586b3869286)) = box12268_3_gram13_run0 := by decide +kernel

private def box12268_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram13_run0.bind (run row12268Orientation.signs 12 0x219661a491747453a142a13242a064806130213043103210))).map Grid.toRows)
private def box12268_3_gram13_run32 : Option (Grid 12) := box12268_3_gram13_run32Rows.map Grid.ofRows
private theorem box12268_3_gram13_run32_eq : (box12268_3_gram13_run0.bind (run row12268Orientation.signs 12 0x219661a491747453a142a13242a064806130213043103210)) = box12268_3_gram13_run32 := by decide +kernel

private theorem box12268_3_gram13_run : box12268_3_gram11_right.bind (run row12268Orientation.signs 44 0x219661a491747453a142a13242a06480613021304310321053863286a086a076608260524031213054ba63b75497a5869586b386a386a286328650864375826565b853b85498a3b763b7549784a6849642969586b3869286) = box12268_3_gram13_run32 :=
  run_from_eq row12268Orientation.signs 32 12 0x219661a491747453a142a13242a06480613021304310321053863286a086a076608260524031213054ba63b75497a5869586b386a386a286328650864375826565b853b85498a3b763b7549784a6849642969586b3869286 box12268_3_gram13_run0_eq (box12268_3_gram13_run32_eq)

def box12268_3_gram13 : Tree 12 := .close 44 0x219661a491747453a142a13242a06480613021304310321053863286a086a076608260524031213054ba63b75497a5869586b386a386a286328650864375826565b853b85498a3b763b7549784a6849642969586b3869286
private theorem box12268_3_gram13_checked : box12268_3_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram13_run (by decide +kernel)

def box12268_3_gram11 : Tree 12 := .split 3 0x74a665b8a7b6 6 8 (-28605600257243) box12268_3_gram12 box12268_3_gram13
private theorem box12268_3_gram11_checked : box12268_3_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram11_run box12268_3_gram11_left_eq box12268_3_gram11_right_eq box12268_3_gram12_checked box12268_3_gram13_checked

def box12268_3_gram9 : Tree 12 := .split 1 0xb286 6 11 (-132475504029754) box12268_3_gram10 box12268_3_gram11
private theorem box12268_3_gram9_checked : box12268_3_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram9_run box12268_3_gram9_left_eq box12268_3_gram9_right_eq box12268_3_gram10_checked box12268_3_gram11_checked

def box12268_3_gram7 : Tree 12 := .split 3 0xa3b763b7a7b6 6 8 (-40382935357843) box12268_3_gram8 box12268_3_gram9
private theorem box12268_3_gram7_checked : box12268_3_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram7_run box12268_3_gram7_left_eq box12268_3_gram7_right_eq box12268_3_gram8_checked box12268_3_gram9_checked

def box12268_3_gram5 : Tree 12 := .split 0 0x0 6 11 (-153904062098063) box12268_3_gram6 box12268_3_gram7
private theorem box12268_3_gram5_checked : box12268_3_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram5_run box12268_3_gram5_left_eq box12268_3_gram5_right_eq box12268_3_gram6_checked box12268_3_gram7_checked

def box12268_3_gram3 : Tree 12 := .split 3 0x64ba64b9b386 6 8 (-63937605559043) box12268_3_gram4 box12268_3_gram5
private theorem box12268_3_gram3_checked : box12268_3_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram3_run box12268_3_gram3_left_eq box12268_3_gram3_right_eq box12268_3_gram4_checked box12268_3_gram5_checked

private theorem box12268_3_gram14_run : box12268_3_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_3_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_3_gram2_right

private def box12268_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram2_right 0 0 6 8 (-63937605559043) false).map Grid.toRows)
private def box12268_3_gram14_left : Option (Grid 12) := box12268_3_gram14_leftRows.map Grid.ofRows
private theorem box12268_3_gram14_left_eq : splitChild? row12268Orientation.signs box12268_3_gram2_right 0 0 6 8 (-63937605559043) false = box12268_3_gram14_left := by decide +kernel

private def box12268_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram2_right 0 0 6 8 (-63937605559043) true).map Grid.toRows)
private def box12268_3_gram14_right : Option (Grid 12) := box12268_3_gram14_rightRows.map Grid.ofRows
private theorem box12268_3_gram14_right_eq : splitChild? row12268Orientation.signs box12268_3_gram2_right 0 0 6 8 (-63937605559043) true = box12268_3_gram14_right := by decide +kernel

private theorem box12268_3_gram15_run : box12268_3_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_3_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_3_gram14_left

private def box12268_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram14_left 0 0 6 11 (-63937605559043) false).map Grid.toRows)
private def box12268_3_gram15_left : Option (Grid 12) := box12268_3_gram15_leftRows.map Grid.ofRows
private theorem box12268_3_gram15_left_eq : splitChild? row12268Orientation.signs box12268_3_gram14_left 0 0 6 11 (-63937605559043) false = box12268_3_gram15_left := by decide +kernel

private def box12268_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram14_left 0 0 6 11 (-63937605559043) true).map Grid.toRows)
private def box12268_3_gram15_right : Option (Grid 12) := box12268_3_gram15_rightRows.map Grid.ofRows
private theorem box12268_3_gram15_right_eq : splitChild? row12268Orientation.signs box12268_3_gram14_left 0 0 6 11 (-63937605559043) true = box12268_3_gram15_right := by decide +kernel

private def box12268_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram15_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_3_gram16_run0 : Option (Grid 12) := box12268_3_gram16_run0Rows.map Grid.ofRows
private theorem box12268_3_gram16_run0_eq : (box12268_3_gram15_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_3_gram16_run0 := by decide +kernel

private theorem box12268_3_gram16_run : box12268_3_gram15_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_3_gram16_run0 :=
  box12268_3_gram16_run0_eq

private def box12268_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram16_run0 0 0 6 8 (-87492275760244) false).map Grid.toRows)
private def box12268_3_gram16_left : Option (Grid 12) := box12268_3_gram16_leftRows.map Grid.ofRows
private theorem box12268_3_gram16_left_eq : splitChild? row12268Orientation.signs box12268_3_gram16_run0 0 0 6 8 (-87492275760244) false = box12268_3_gram16_left := by decide +kernel

private def box12268_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram16_run0 0 0 6 8 (-87492275760244) true).map Grid.toRows)
private def box12268_3_gram16_right : Option (Grid 12) := box12268_3_gram16_rightRows.map Grid.ofRows
private theorem box12268_3_gram16_right_eq : splitChild? row12268Orientation.signs box12268_3_gram16_run0 0 0 6 8 (-87492275760244) true = box12268_3_gram16_right := by decide +kernel

private def box12268_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram16_left.bind (run row12268Orientation.signs 17 0x928682b5b28582b5b28582b5b28582b5b285b183b173817364a882b687a6b386a386))).map Grid.toRows)
private def box12268_3_gram17_run0 : Option (Grid 12) := box12268_3_gram17_run0Rows.map Grid.ofRows
private theorem box12268_3_gram17_run0_eq : (box12268_3_gram16_left.bind (run row12268Orientation.signs 17 0x928682b5b28582b5b28582b5b28582b5b285b183b173817364a882b687a6b386a386)) = box12268_3_gram17_run0 := by decide +kernel

private theorem box12268_3_gram17_run : box12268_3_gram16_left.bind (run row12268Orientation.signs 17 0x928682b5b28582b5b28582b5b28582b5b285b183b173817364a882b687a6b386a386) = box12268_3_gram17_run0 :=
  box12268_3_gram17_run0_eq

private def box12268_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram17_run0 0 0 6 11 (-87492275760244) false).map Grid.toRows)
private def box12268_3_gram17_left : Option (Grid 12) := box12268_3_gram17_leftRows.map Grid.ofRows
private theorem box12268_3_gram17_left_eq : splitChild? row12268Orientation.signs box12268_3_gram17_run0 0 0 6 11 (-87492275760244) false = box12268_3_gram17_left := by decide +kernel

private def box12268_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram17_run0 0 0 6 11 (-87492275760244) true).map Grid.toRows)
private def box12268_3_gram17_right : Option (Grid 12) := box12268_3_gram17_rightRows.map Grid.ofRows
private theorem box12268_3_gram17_right_eq : splitChild? row12268Orientation.signs box12268_3_gram17_run0 0 0 6 11 (-87492275760244) true = box12268_3_gram17_right := by decide +kernel

private def box12268_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram17_left.bind (run row12268Orientation.signs 23 0xb19797a6b1a671a6a986a17691a461a4a194b1836173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386))).map Grid.toRows)
private def box12268_3_gram18_run0 : Option (Grid 12) := box12268_3_gram18_run0Rows.map Grid.ofRows
private theorem box12268_3_gram18_run0_eq : (box12268_3_gram17_left.bind (run row12268Orientation.signs 23 0xb19797a6b1a671a6a986a17691a461a4a194b1836173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386)) = box12268_3_gram18_run0 := by decide +kernel

private theorem box12268_3_gram18_run : box12268_3_gram17_left.bind (run row12268Orientation.signs 23 0xb19797a6b1a671a6a986a17691a461a4a194b1836173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386) = box12268_3_gram18_run0 :=
  box12268_3_gram18_run0_eq

def box12268_3_gram18 : Tree 12 := .close 23 0xb19797a6b1a671a6a986a17691a461a4a194b1836173a9b291b2a132213032b8a3b763b7a7b692b682b6b296b386
private theorem box12268_3_gram18_checked : box12268_3_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram18_run (by decide +kernel)

private def box12268_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram17_right.bind (run row12268Orientation.signs 29 0x312032a82197928682b5b28591a482a3a1322130321032a8219782b5b28591a4a9b697a67296a986928682b5b285a9b7a3b7a9b6a7b682b672b6))).map Grid.toRows)
private def box12268_3_gram19_run0 : Option (Grid 12) := box12268_3_gram19_run0Rows.map Grid.ofRows
private theorem box12268_3_gram19_run0_eq : (box12268_3_gram17_right.bind (run row12268Orientation.signs 29 0x312032a82197928682b5b28591a482a3a1322130321032a8219782b5b28591a4a9b697a67296a986928682b5b285a9b7a3b7a9b6a7b682b672b6)) = box12268_3_gram19_run0 := by decide +kernel

private theorem box12268_3_gram19_run : box12268_3_gram17_right.bind (run row12268Orientation.signs 29 0x312032a82197928682b5b28591a482a3a1322130321032a8219782b5b28591a4a9b697a67296a986928682b5b285a9b7a3b7a9b6a7b682b672b6) = box12268_3_gram19_run0 :=
  box12268_3_gram19_run0_eq

def box12268_3_gram19 : Tree 12 := .close 29 0x312032a82197928682b5b28591a482a3a1322130321032a8219782b5b28591a4a9b697a67296a986928682b5b285a9b7a3b7a9b6a7b682b672b6
private theorem box12268_3_gram19_checked : box12268_3_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram19_run (by decide +kernel)

def box12268_3_gram17 : Tree 12 := .split 17 0x928682b5b28582b5b28582b5b28582b5b285b183b173817364a882b687a6b386a386 6 11 (-87492275760244) box12268_3_gram18 box12268_3_gram19
private theorem box12268_3_gram17_checked : box12268_3_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram17_run box12268_3_gram17_left_eq box12268_3_gram17_right_eq box12268_3_gram18_checked box12268_3_gram19_checked

private def box12268_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram16_right.bind (run row12268Orientation.signs 1 0xa386))).map Grid.toRows)
private def box12268_3_gram20_run0 : Option (Grid 12) := box12268_3_gram20_run0Rows.map Grid.ofRows
private theorem box12268_3_gram20_run0_eq : (box12268_3_gram16_right.bind (run row12268Orientation.signs 1 0xa386)) = box12268_3_gram20_run0 := by decide +kernel

private theorem box12268_3_gram20_run : box12268_3_gram16_right.bind (run row12268Orientation.signs 1 0xa386) = box12268_3_gram20_run0 :=
  box12268_3_gram20_run0_eq

private def box12268_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram20_run0 0 0 6 11 (-87492275760244) false).map Grid.toRows)
private def box12268_3_gram20_left : Option (Grid 12) := box12268_3_gram20_leftRows.map Grid.ofRows
private theorem box12268_3_gram20_left_eq : splitChild? row12268Orientation.signs box12268_3_gram20_run0 0 0 6 11 (-87492275760244) false = box12268_3_gram20_left := by decide +kernel

private def box12268_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram20_run0 0 0 6 11 (-87492275760244) true).map Grid.toRows)
private def box12268_3_gram20_right : Option (Grid 12) := box12268_3_gram20_rightRows.map Grid.ofRows
private theorem box12268_3_gram20_right_eq : splitChild? row12268Orientation.signs box12268_3_gram20_run0 0 0 6 11 (-87492275760244) true = box12268_3_gram20_right := by decide +kernel

private def box12268_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram20_left.bind (run row12268Orientation.signs 21 0xb1a4a13221303210328682b5b28521309286328682b5b28582b5b285b173a9b7a3b763b7a7b682b6b386))).map Grid.toRows)
private def box12268_3_gram21_run0 : Option (Grid 12) := box12268_3_gram21_run0Rows.map Grid.ofRows
private theorem box12268_3_gram21_run0_eq : (box12268_3_gram20_left.bind (run row12268Orientation.signs 21 0xb1a4a13221303210328682b5b28521309286328682b5b28582b5b285b173a9b7a3b763b7a7b682b6b386)) = box12268_3_gram21_run0 := by decide +kernel

private theorem box12268_3_gram21_run : box12268_3_gram20_left.bind (run row12268Orientation.signs 21 0xb1a4a13221303210328682b5b28521309286328682b5b28582b5b285b173a9b7a3b763b7a7b682b6b386) = box12268_3_gram21_run0 :=
  box12268_3_gram21_run0_eq

private def box12268_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram21_run0 0 0 6 8 (-75714940659644) false).map Grid.toRows)
private def box12268_3_gram21_left : Option (Grid 12) := box12268_3_gram21_leftRows.map Grid.ofRows
private theorem box12268_3_gram21_left_eq : splitChild? row12268Orientation.signs box12268_3_gram21_run0 0 0 6 8 (-75714940659644) false = box12268_3_gram21_left := by decide +kernel

private def box12268_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram21_run0 0 0 6 8 (-75714940659644) true).map Grid.toRows)
private def box12268_3_gram21_right : Option (Grid 12) := box12268_3_gram21_rightRows.map Grid.ofRows
private theorem box12268_3_gram21_right_eq : splitChild? row12268Orientation.signs box12268_3_gram21_run0 0 0 6 8 (-75714940659644) true = box12268_3_gram21_right := by decide +kernel

private def box12268_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram21_left.bind (run row12268Orientation.signs 13 0x972121303210219797a67296a9869286328691a4a13221303210))).map Grid.toRows)
private def box12268_3_gram22_run0 : Option (Grid 12) := box12268_3_gram22_run0Rows.map Grid.ofRows
private theorem box12268_3_gram22_run0_eq : (box12268_3_gram21_left.bind (run row12268Orientation.signs 13 0x972121303210219797a67296a9869286328691a4a13221303210)) = box12268_3_gram22_run0 := by decide +kernel

private theorem box12268_3_gram22_run : box12268_3_gram21_left.bind (run row12268Orientation.signs 13 0x972121303210219797a67296a9869286328691a4a13221303210) = box12268_3_gram22_run0 :=
  box12268_3_gram22_run0_eq

def box12268_3_gram22 : Tree 12 := .close 13 0x972121303210219797a67296a9869286328691a4a13221303210
private theorem box12268_3_gram22_checked : box12268_3_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram22_run (by decide +kernel)

private def box12268_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram21_right.bind (run row12268Orientation.signs 18 0xa19491a29172a132213072b9a3b7a9b6b986a986b3869286328691a4a19491b221303210))).map Grid.toRows)
private def box12268_3_gram23_run0 : Option (Grid 12) := box12268_3_gram23_run0Rows.map Grid.ofRows
private theorem box12268_3_gram23_run0_eq : (box12268_3_gram21_right.bind (run row12268Orientation.signs 18 0xa19491a29172a132213072b9a3b7a9b6b986a986b3869286328691a4a19491b221303210)) = box12268_3_gram23_run0 := by decide +kernel

private theorem box12268_3_gram23_run : box12268_3_gram21_right.bind (run row12268Orientation.signs 18 0xa19491a29172a132213072b9a3b7a9b6b986a986b3869286328691a4a19491b221303210) = box12268_3_gram23_run0 :=
  box12268_3_gram23_run0_eq

def box12268_3_gram23 : Tree 12 := .close 18 0xa19491a29172a132213072b9a3b7a9b6b986a986b3869286328691a4a19491b221303210
private theorem box12268_3_gram23_checked : box12268_3_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram23_run (by decide +kernel)

def box12268_3_gram21 : Tree 12 := .split 21 0xb1a4a13221303210328682b5b28521309286328682b5b28582b5b285b173a9b7a3b763b7a7b682b6b386 6 8 (-75714940659644) box12268_3_gram22 box12268_3_gram23
private theorem box12268_3_gram21_checked : box12268_3_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram21_run box12268_3_gram21_left_eq box12268_3_gram21_right_eq box12268_3_gram22_checked box12268_3_gram23_checked

private def box12268_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram20_right.bind (run row12268Orientation.signs 3 0xa9b7a3b7a7b6))).map Grid.toRows)
private def box12268_3_gram24_run0 : Option (Grid 12) := box12268_3_gram24_run0Rows.map Grid.ofRows
private theorem box12268_3_gram24_run0_eq : (box12268_3_gram20_right.bind (run row12268Orientation.signs 3 0xa9b7a3b7a7b6)) = box12268_3_gram24_run0 := by decide +kernel

private theorem box12268_3_gram24_run : box12268_3_gram20_right.bind (run row12268Orientation.signs 3 0xa9b7a3b7a7b6) = box12268_3_gram24_run0 :=
  box12268_3_gram24_run0_eq

private def box12268_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram24_run0 0 0 6 8 (-75714940659644) false).map Grid.toRows)
private def box12268_3_gram24_left : Option (Grid 12) := box12268_3_gram24_leftRows.map Grid.ofRows
private theorem box12268_3_gram24_left_eq : splitChild? row12268Orientation.signs box12268_3_gram24_run0 0 0 6 8 (-75714940659644) false = box12268_3_gram24_left := by decide +kernel

private def box12268_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram24_run0 0 0 6 8 (-75714940659644) true).map Grid.toRows)
private def box12268_3_gram24_right : Option (Grid 12) := box12268_3_gram24_rightRows.map Grid.ofRows
private theorem box12268_3_gram24_right_eq : splitChild? row12268Orientation.signs box12268_3_gram24_run0 0 0 6 8 (-75714940659644) true = box12268_3_gram24_right := by decide +kernel

private def box12268_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram24_left.bind (run row12268Orientation.signs 14 0x312032a8219772969286826591a465b8a9b6a8b697a6b986a986a386))).map Grid.toRows)
private def box12268_3_gram25_run0 : Option (Grid 12) := box12268_3_gram25_run0Rows.map Grid.ofRows
private theorem box12268_3_gram25_run0_eq : (box12268_3_gram24_left.bind (run row12268Orientation.signs 14 0x312032a8219772969286826591a465b8a9b6a8b697a6b986a986a386)) = box12268_3_gram25_run0 := by decide +kernel

private theorem box12268_3_gram25_run : box12268_3_gram24_left.bind (run row12268Orientation.signs 14 0x312032a8219772969286826591a465b8a9b6a8b697a6b986a986a386) = box12268_3_gram25_run0 :=
  box12268_3_gram25_run0_eq

def box12268_3_gram25 : Tree 12 := .close 14 0x312032a8219772969286826591a465b8a9b6a8b697a6b986a986a386
private theorem box12268_3_gram25_checked : box12268_3_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram25_run (by decide +kernel)

private def box12268_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram24_right.bind (run row12268Orientation.signs 11 0x312032a8219772969286826591a465b8a8b697a6a986))).map Grid.toRows)
private def box12268_3_gram26_run0 : Option (Grid 12) := box12268_3_gram26_run0Rows.map Grid.ofRows
private theorem box12268_3_gram26_run0_eq : (box12268_3_gram24_right.bind (run row12268Orientation.signs 11 0x312032a8219772969286826591a465b8a8b697a6a986)) = box12268_3_gram26_run0 := by decide +kernel

private theorem box12268_3_gram26_run : box12268_3_gram24_right.bind (run row12268Orientation.signs 11 0x312032a8219772969286826591a465b8a8b697a6a986) = box12268_3_gram26_run0 :=
  box12268_3_gram26_run0_eq

def box12268_3_gram26 : Tree 12 := .close 11 0x312032a8219772969286826591a465b8a8b697a6a986
private theorem box12268_3_gram26_checked : box12268_3_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram26_run (by decide +kernel)

def box12268_3_gram24 : Tree 12 := .split 3 0xa9b7a3b7a7b6 6 8 (-75714940659644) box12268_3_gram25 box12268_3_gram26
private theorem box12268_3_gram24_checked : box12268_3_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram24_run box12268_3_gram24_left_eq box12268_3_gram24_right_eq box12268_3_gram25_checked box12268_3_gram26_checked

def box12268_3_gram20 : Tree 12 := .split 1 0xa386 6 11 (-87492275760244) box12268_3_gram21 box12268_3_gram24
private theorem box12268_3_gram20_checked : box12268_3_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram20_run box12268_3_gram20_left_eq box12268_3_gram20_right_eq box12268_3_gram21_checked box12268_3_gram24_checked

def box12268_3_gram16 : Tree 12 := .split 1 0xb386 6 8 (-87492275760244) box12268_3_gram17 box12268_3_gram20
private theorem box12268_3_gram16_checked : box12268_3_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram16_run box12268_3_gram16_left_eq box12268_3_gram16_right_eq box12268_3_gram17_checked box12268_3_gram20_checked

private def box12268_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram15_right.bind (run row12268Orientation.signs 17 0x5073b6a7a9b67083a7b687b6a5b697a6b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_3_gram27_run0 : Option (Grid 12) := box12268_3_gram27_run0Rows.map Grid.ofRows
private theorem box12268_3_gram27_run0_eq : (box12268_3_gram15_right.bind (run row12268Orientation.signs 17 0x5073b6a7a9b67083a7b687b6a5b697a6b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6)) = box12268_3_gram27_run0 := by decide +kernel

private theorem box12268_3_gram27_run : box12268_3_gram15_right.bind (run row12268Orientation.signs 17 0x5073b6a7a9b67083a7b687b6a5b697a6b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6) = box12268_3_gram27_run0 :=
  box12268_3_gram27_run0_eq

private def box12268_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram27_run0 0 0 6 8 (-87492275760244) false).map Grid.toRows)
private def box12268_3_gram27_left : Option (Grid 12) := box12268_3_gram27_leftRows.map Grid.ofRows
private theorem box12268_3_gram27_left_eq : splitChild? row12268Orientation.signs box12268_3_gram27_run0 0 0 6 8 (-87492275760244) false = box12268_3_gram27_left := by decide +kernel

private def box12268_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram27_run0 0 0 6 8 (-87492275760244) true).map Grid.toRows)
private def box12268_3_gram27_right : Option (Grid 12) := box12268_3_gram27_rightRows.map Grid.ofRows
private theorem box12268_3_gram27_right_eq : splitChild? row12268Orientation.signs box12268_3_gram27_run0 0 0 6 8 (-87492275760244) true = box12268_3_gram27_right := by decide +kernel

private def box12268_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram27_left.bind (run row12268Orientation.signs 12 0x312032a8a3b72197a8b672b67296b386928682b5b2a591a4))).map Grid.toRows)
private def box12268_3_gram28_run0 : Option (Grid 12) := box12268_3_gram28_run0Rows.map Grid.ofRows
private theorem box12268_3_gram28_run0_eq : (box12268_3_gram27_left.bind (run row12268Orientation.signs 12 0x312032a8a3b72197a8b672b67296b386928682b5b2a591a4)) = box12268_3_gram28_run0 := by decide +kernel

private theorem box12268_3_gram28_run : box12268_3_gram27_left.bind (run row12268Orientation.signs 12 0x312032a8a3b72197a8b672b67296b386928682b5b2a591a4) = box12268_3_gram28_run0 :=
  box12268_3_gram28_run0_eq

def box12268_3_gram28 : Tree 12 := .close 12 0x312032a8a3b72197a8b672b67296b386928682b5b2a591a4
private theorem box12268_3_gram28_checked : box12268_3_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram28_run (by decide +kernel)

private def box12268_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram27_right.bind (run row12268Orientation.signs 28 0x217661a4a194a183817391a29172a1326130213064a932a8a3b763b7b387a9b6a8b6a7b687b672b67296b986928682b5b2a591a4a1946052))).map Grid.toRows)
private def box12268_3_gram29_run0 : Option (Grid 12) := box12268_3_gram29_run0Rows.map Grid.ofRows
private theorem box12268_3_gram29_run0_eq : (box12268_3_gram27_right.bind (run row12268Orientation.signs 28 0x217661a4a194a183817391a29172a1326130213064a932a8a3b763b7b387a9b6a8b6a7b687b672b67296b986928682b5b2a591a4a1946052)) = box12268_3_gram29_run0 := by decide +kernel

private theorem box12268_3_gram29_run : box12268_3_gram27_right.bind (run row12268Orientation.signs 28 0x217661a4a194a183817391a29172a1326130213064a932a8a3b763b7b387a9b6a8b6a7b687b672b67296b986928682b5b2a591a4a1946052) = box12268_3_gram29_run0 :=
  box12268_3_gram29_run0_eq

def box12268_3_gram29 : Tree 12 := .close 28 0x217661a4a194a183817391a29172a1326130213064a932a8a3b763b7b387a9b6a8b6a7b687b672b67296b986928682b5b2a591a4a1946052
private theorem box12268_3_gram29_checked : box12268_3_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram29_run (by decide +kernel)

def box12268_3_gram27 : Tree 12 := .split 17 0x5073b6a7a9b67083a7b687b6a5b697a6b6a7a9b6a7b665b8b6a7a7b6a9b7b6a7a7b6 6 8 (-87492275760244) box12268_3_gram28 box12268_3_gram29
private theorem box12268_3_gram27_checked : box12268_3_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram27_run box12268_3_gram27_left_eq box12268_3_gram27_right_eq box12268_3_gram28_checked box12268_3_gram29_checked

def box12268_3_gram15 : Tree 12 := .split 0 0x0 6 11 (-63937605559043) box12268_3_gram16 box12268_3_gram27
private theorem box12268_3_gram15_checked : box12268_3_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram15_run box12268_3_gram15_left_eq box12268_3_gram15_right_eq box12268_3_gram16_checked box12268_3_gram27_checked

private theorem box12268_3_gram30_run : box12268_3_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_3_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_3_gram14_right

private def box12268_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram14_right 0 0 6 11 (-63937605559043) false).map Grid.toRows)
private def box12268_3_gram30_left : Option (Grid 12) := box12268_3_gram30_leftRows.map Grid.ofRows
private theorem box12268_3_gram30_left_eq : splitChild? row12268Orientation.signs box12268_3_gram14_right 0 0 6 11 (-63937605559043) false = box12268_3_gram30_left := by decide +kernel

private def box12268_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram14_right 0 0 6 11 (-63937605559043) true).map Grid.toRows)
private def box12268_3_gram30_right : Option (Grid 12) := box12268_3_gram30_rightRows.map Grid.ofRows
private theorem box12268_3_gram30_right_eq : splitChild? row12268Orientation.signs box12268_3_gram14_right 0 0 6 11 (-63937605559043) true = box12268_3_gram30_right := by decide +kernel

private def box12268_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram30_left.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_3_gram31_run0 : Option (Grid 12) := box12268_3_gram31_run0Rows.map Grid.ofRows
private theorem box12268_3_gram31_run0_eq : (box12268_3_gram30_left.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_3_gram31_run0 := by decide +kernel

private theorem box12268_3_gram31_run : box12268_3_gram30_left.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_3_gram31_run0 :=
  box12268_3_gram31_run0_eq

private def box12268_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram31_run0 0 0 6 8 (-40382935357843) false).map Grid.toRows)
private def box12268_3_gram31_left : Option (Grid 12) := box12268_3_gram31_leftRows.map Grid.ofRows
private theorem box12268_3_gram31_left_eq : splitChild? row12268Orientation.signs box12268_3_gram31_run0 0 0 6 8 (-40382935357843) false = box12268_3_gram31_left := by decide +kernel

private def box12268_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram31_run0 0 0 6 8 (-40382935357843) true).map Grid.toRows)
private def box12268_3_gram31_right : Option (Grid 12) := box12268_3_gram31_rightRows.map Grid.ofRows
private theorem box12268_3_gram31_right_eq : splitChild? row12268Orientation.signs box12268_3_gram31_run0 0 0 6 8 (-40382935357843) true = box12268_3_gram31_right := by decide +kernel

private def box12268_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram31_left.bind (run row12268Orientation.signs 2 0x87a6b386))).map Grid.toRows)
private def box12268_3_gram32_run0 : Option (Grid 12) := box12268_3_gram32_run0Rows.map Grid.ofRows
private theorem box12268_3_gram32_run0_eq : (box12268_3_gram31_left.bind (run row12268Orientation.signs 2 0x87a6b386)) = box12268_3_gram32_run0 := by decide +kernel

private theorem box12268_3_gram32_run : box12268_3_gram31_left.bind (run row12268Orientation.signs 2 0x87a6b386) = box12268_3_gram32_run0 :=
  box12268_3_gram32_run0_eq

private def box12268_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram32_run0 0 0 6 11 (-87492275760244) false).map Grid.toRows)
private def box12268_3_gram32_left : Option (Grid 12) := box12268_3_gram32_leftRows.map Grid.ofRows
private theorem box12268_3_gram32_left_eq : splitChild? row12268Orientation.signs box12268_3_gram32_run0 0 0 6 11 (-87492275760244) false = box12268_3_gram32_left := by decide +kernel

private def box12268_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram32_run0 0 0 6 11 (-87492275760244) true).map Grid.toRows)
private def box12268_3_gram32_right : Option (Grid 12) := box12268_3_gram32_rightRows.map Grid.ofRows
private theorem box12268_3_gram32_right_eq : splitChild? row12268Orientation.signs box12268_3_gram32_run0 0 0 6 11 (-87492275760244) true = box12268_3_gram32_right := by decide +kernel

private def box12268_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram32_left.bind (run row12268Orientation.signs 6 0x6173a9b763b7a7b672b6b386))).map Grid.toRows)
private def box12268_3_gram33_run0 : Option (Grid 12) := box12268_3_gram33_run0Rows.map Grid.ofRows
private theorem box12268_3_gram33_run0_eq : (box12268_3_gram32_left.bind (run row12268Orientation.signs 6 0x6173a9b763b7a7b672b6b386)) = box12268_3_gram33_run0 := by decide +kernel

private theorem box12268_3_gram33_run : box12268_3_gram32_left.bind (run row12268Orientation.signs 6 0x6173a9b763b7a7b672b6b386) = box12268_3_gram33_run0 :=
  box12268_3_gram33_run0_eq

private def box12268_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram33_run0 0 0 6 8 (-52160270458443) false).map Grid.toRows)
private def box12268_3_gram33_left : Option (Grid 12) := box12268_3_gram33_leftRows.map Grid.ofRows
private theorem box12268_3_gram33_left_eq : splitChild? row12268Orientation.signs box12268_3_gram33_run0 0 0 6 8 (-52160270458443) false = box12268_3_gram33_left := by decide +kernel

private def box12268_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram33_run0 0 0 6 8 (-52160270458443) true).map Grid.toRows)
private def box12268_3_gram33_right : Option (Grid 12) := box12268_3_gram33_rightRows.map Grid.ofRows
private theorem box12268_3_gram33_right_eq : splitChild? row12268Orientation.signs box12268_3_gram33_run0 0 0 6 8 (-52160270458443) true = box12268_3_gram33_right := by decide +kernel

private def box12268_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram33_left.bind (run row12268Orientation.signs 32 0xb19891a781a7b197a17691a461a4a19491b2b1a281a2a132213064a9a3b7b19797a687a6b296a986b386a28692863286826591a4a19465b863b7a9b6a8b6b986b386a386))).map Grid.toRows)
private def box12268_3_gram34_run0 : Option (Grid 12) := box12268_3_gram34_run0Rows.map Grid.ofRows
private theorem box12268_3_gram34_run0_eq : (box12268_3_gram33_left.bind (run row12268Orientation.signs 32 0xb19891a781a7b197a17691a461a4a19491b2b1a281a2a132213064a9a3b7b19797a687a6b296a986b386a28692863286826591a4a19465b863b7a9b6a8b6b986b386a386)) = box12268_3_gram34_run0 := by decide +kernel

private def box12268_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram34_run0.bind (run row12268Orientation.signs 2 0xb19891a7))).map Grid.toRows)
private def box12268_3_gram34_run32 : Option (Grid 12) := box12268_3_gram34_run32Rows.map Grid.ofRows
private theorem box12268_3_gram34_run32_eq : (box12268_3_gram34_run0.bind (run row12268Orientation.signs 2 0xb19891a7)) = box12268_3_gram34_run32 := by decide +kernel

private theorem box12268_3_gram34_run : box12268_3_gram33_left.bind (run row12268Orientation.signs 34 0xb19891a781a7b197a17691a461a4a19491b2b1a281a2a132213064a9a3b7b19797a687a6b296a986b386a28692863286826591a4a19465b863b7a9b6a8b6b986b386a386) = box12268_3_gram34_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0xb19891a781a7b197a17691a461a4a19491b2b1a281a2a132213064a9a3b7b19797a687a6b296a986b386a28692863286826591a4a19465b863b7a9b6a8b6b986b386a386 box12268_3_gram34_run0_eq (box12268_3_gram34_run32_eq)

def box12268_3_gram34 : Tree 12 := .close 34 0xb19891a781a7b197a17691a461a4a19491b2b1a281a2a132213064a9a3b7b19797a687a6b296a986b386a28692863286826591a4a19465b863b7a9b6a8b6b986b386a386
private theorem box12268_3_gram34_checked : box12268_3_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram34_run (by decide +kernel)

private def box12268_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram33_right.bind (run row12268Orientation.signs 23 0xa17661a4a19491a29172a132213072b964a997a6a986b286a286928632868265a19465b8a3b7a9b6a8b6b986b386))).map Grid.toRows)
private def box12268_3_gram35_run0 : Option (Grid 12) := box12268_3_gram35_run0Rows.map Grid.ofRows
private theorem box12268_3_gram35_run0_eq : (box12268_3_gram33_right.bind (run row12268Orientation.signs 23 0xa17661a4a19491a29172a132213072b964a997a6a986b286a286928632868265a19465b8a3b7a9b6a8b6b986b386)) = box12268_3_gram35_run0 := by decide +kernel

private theorem box12268_3_gram35_run : box12268_3_gram33_right.bind (run row12268Orientation.signs 23 0xa17661a4a19491a29172a132213072b964a997a6a986b286a286928632868265a19465b8a3b7a9b6a8b6b986b386) = box12268_3_gram35_run0 :=
  box12268_3_gram35_run0_eq

def box12268_3_gram35 : Tree 12 := .close 23 0xa17661a4a19491a29172a132213072b964a997a6a986b286a286928632868265a19465b8a3b7a9b6a8b6b986b386
private theorem box12268_3_gram35_checked : box12268_3_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram35_run (by decide +kernel)

def box12268_3_gram33 : Tree 12 := .split 6 0x6173a9b763b7a7b672b6b386 6 8 (-52160270458443) box12268_3_gram34 box12268_3_gram35
private theorem box12268_3_gram33_checked : box12268_3_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram33_run box12268_3_gram33_left_eq box12268_3_gram33_right_eq box12268_3_gram34_checked box12268_3_gram35_checked

private def box12268_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram32_right.bind (run row12268Orientation.signs 4 0x826565b8a9b7a7b6))).map Grid.toRows)
private def box12268_3_gram36_run0 : Option (Grid 12) := box12268_3_gram36_run0Rows.map Grid.ofRows
private theorem box12268_3_gram36_run0_eq : (box12268_3_gram32_right.bind (run row12268Orientation.signs 4 0x826565b8a9b7a7b6)) = box12268_3_gram36_run0 := by decide +kernel

private theorem box12268_3_gram36_run : box12268_3_gram32_right.bind (run row12268Orientation.signs 4 0x826565b8a9b7a7b6) = box12268_3_gram36_run0 :=
  box12268_3_gram36_run0_eq

private def box12268_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram36_run0 0 0 6 11 (-75714940659644) false).map Grid.toRows)
private def box12268_3_gram36_left : Option (Grid 12) := box12268_3_gram36_leftRows.map Grid.ofRows
private theorem box12268_3_gram36_left_eq : splitChild? row12268Orientation.signs box12268_3_gram36_run0 0 0 6 11 (-75714940659644) false = box12268_3_gram36_left := by decide +kernel

private def box12268_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram36_run0 0 0 6 11 (-75714940659644) true).map Grid.toRows)
private def box12268_3_gram36_right : Option (Grid 12) := box12268_3_gram36_rightRows.map Grid.ofRows
private theorem box12268_3_gram36_right_eq : splitChild? row12268Orientation.signs box12268_3_gram36_run0 0 0 6 11 (-75714940659644) true = box12268_3_gram36_right := by decide +kernel

private def box12268_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram36_left.bind (run row12268Orientation.signs 19 0x312032a82197a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b386))).map Grid.toRows)
private def box12268_3_gram37_run0 : Option (Grid 12) := box12268_3_gram37_run0Rows.map Grid.ofRows
private theorem box12268_3_gram37_run0_eq : (box12268_3_gram36_left.bind (run row12268Orientation.signs 19 0x312032a82197a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b386)) = box12268_3_gram37_run0 := by decide +kernel

private theorem box12268_3_gram37_run : box12268_3_gram36_left.bind (run row12268Orientation.signs 19 0x312032a82197a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b386) = box12268_3_gram37_run0 :=
  box12268_3_gram37_run0_eq

def box12268_3_gram37 : Tree 12 := .close 19 0x312032a82197a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b386
private theorem box12268_3_gram37_checked : box12268_3_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram37_run (by decide +kernel)

private def box12268_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram36_right.bind (run row12268Orientation.signs 17 0x321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6))).map Grid.toRows)
private def box12268_3_gram38_run0 : Option (Grid 12) := box12268_3_gram38_run0Rows.map Grid.ofRows
private theorem box12268_3_gram38_run0_eq : (box12268_3_gram36_right.bind (run row12268Orientation.signs 17 0x321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6)) = box12268_3_gram38_run0 := by decide +kernel

private theorem box12268_3_gram38_run : box12268_3_gram36_right.bind (run row12268Orientation.signs 17 0x321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6) = box12268_3_gram38_run0 :=
  box12268_3_gram38_run0_eq

def box12268_3_gram38 : Tree 12 := .close 17 0x321032a821979286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6
private theorem box12268_3_gram38_checked : box12268_3_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram38_run (by decide +kernel)

def box12268_3_gram36 : Tree 12 := .split 4 0x826565b8a9b7a7b6 6 11 (-75714940659644) box12268_3_gram37 box12268_3_gram38
private theorem box12268_3_gram36_checked : box12268_3_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram36_run box12268_3_gram36_left_eq box12268_3_gram36_right_eq box12268_3_gram37_checked box12268_3_gram38_checked

def box12268_3_gram32 : Tree 12 := .split 2 0x87a6b386 6 11 (-87492275760244) box12268_3_gram33 box12268_3_gram36
private theorem box12268_3_gram32_checked : box12268_3_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram32_run box12268_3_gram32_left_eq box12268_3_gram32_right_eq box12268_3_gram33_checked box12268_3_gram36_checked

private def box12268_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram31_right.bind (run row12268Orientation.signs 3 0xa58665b8a986))).map Grid.toRows)
private def box12268_3_gram39_run0 : Option (Grid 12) := box12268_3_gram39_run0Rows.map Grid.ofRows
private theorem box12268_3_gram39_run0_eq : (box12268_3_gram31_right.bind (run row12268Orientation.signs 3 0xa58665b8a986)) = box12268_3_gram39_run0 := by decide +kernel

private theorem box12268_3_gram39_run : box12268_3_gram31_right.bind (run row12268Orientation.signs 3 0xa58665b8a986) = box12268_3_gram39_run0 :=
  box12268_3_gram39_run0_eq

private def box12268_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram39_run0 0 0 6 11 (-87492275760244) false).map Grid.toRows)
private def box12268_3_gram39_left : Option (Grid 12) := box12268_3_gram39_leftRows.map Grid.ofRows
private theorem box12268_3_gram39_left_eq : splitChild? row12268Orientation.signs box12268_3_gram39_run0 0 0 6 11 (-87492275760244) false = box12268_3_gram39_left := by decide +kernel

private def box12268_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram39_run0 0 0 6 11 (-87492275760244) true).map Grid.toRows)
private def box12268_3_gram39_right : Option (Grid 12) := box12268_3_gram39_rightRows.map Grid.ofRows
private theorem box12268_3_gram39_right_eq : splitChild? row12268Orientation.signs box12268_3_gram39_run0 0 0 6 11 (-87492275760244) true = box12268_3_gram39_right := by decide +kernel

private def box12268_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram39_left.bind (run row12268Orientation.signs 5 0x65b8a9b763b7a7b6b386))).map Grid.toRows)
private def box12268_3_gram40_run0 : Option (Grid 12) := box12268_3_gram40_run0Rows.map Grid.ofRows
private theorem box12268_3_gram40_run0_eq : (box12268_3_gram39_left.bind (run row12268Orientation.signs 5 0x65b8a9b763b7a7b6b386)) = box12268_3_gram40_run0 := by decide +kernel

private theorem box12268_3_gram40_run : box12268_3_gram39_left.bind (run row12268Orientation.signs 5 0x65b8a9b763b7a7b6b386) = box12268_3_gram40_run0 :=
  box12268_3_gram40_run0_eq

private def box12268_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram40_run0 0 0 6 8 (-28605600257243) false).map Grid.toRows)
private def box12268_3_gram40_left : Option (Grid 12) := box12268_3_gram40_leftRows.map Grid.ofRows
private theorem box12268_3_gram40_left_eq : splitChild? row12268Orientation.signs box12268_3_gram40_run0 0 0 6 8 (-28605600257243) false = box12268_3_gram40_left := by decide +kernel

private def box12268_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram40_run0 0 0 6 8 (-28605600257243) true).map Grid.toRows)
private def box12268_3_gram40_right : Option (Grid 12) := box12268_3_gram40_rightRows.map Grid.ofRows
private theorem box12268_3_gram40_right_eq : splitChild? row12268Orientation.signs box12268_3_gram40_run0 0 0 6 8 (-28605600257243) true = box12268_3_gram40_right := by decide +kernel

private def box12268_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram40_left.bind (run row12268Orientation.signs 32 0xa196a98691a461a4a19491b2b1a2a1326130213064a9a3b7b197a9b6b386a386b286a2869286328682656082605265b8a9b763b7a8b697a6b986a986b38650868265))).map Grid.toRows)
private def box12268_3_gram41_run0 : Option (Grid 12) := box12268_3_gram41_run0Rows.map Grid.ofRows
private theorem box12268_3_gram41_run0_eq : (box12268_3_gram40_left.bind (run row12268Orientation.signs 32 0xa196a98691a461a4a19491b2b1a2a1326130213064a9a3b7b197a9b6b386a386b286a2869286328682656082605265b8a9b763b7a8b697a6b986a986b38650868265)) = box12268_3_gram41_run0 := by decide +kernel

private def box12268_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram41_run0.bind (run row12268Orientation.signs 1 0xa196))).map Grid.toRows)
private def box12268_3_gram41_run32 : Option (Grid 12) := box12268_3_gram41_run32Rows.map Grid.ofRows
private theorem box12268_3_gram41_run32_eq : (box12268_3_gram41_run0.bind (run row12268Orientation.signs 1 0xa196)) = box12268_3_gram41_run32 := by decide +kernel

private theorem box12268_3_gram41_run : box12268_3_gram40_left.bind (run row12268Orientation.signs 33 0xa196a98691a461a4a19491b2b1a2a1326130213064a9a3b7b197a9b6b386a386b286a2869286328682656082605265b8a9b763b7a8b697a6b986a986b38650868265) = box12268_3_gram41_run32 :=
  run_from_eq row12268Orientation.signs 32 1 0xa196a98691a461a4a19491b2b1a2a1326130213064a9a3b7b197a9b6b386a386b286a2869286328682656082605265b8a9b763b7a8b697a6b986a986b38650868265 box12268_3_gram41_run0_eq (box12268_3_gram41_run32_eq)

def box12268_3_gram41 : Tree 12 := .close 33 0xa196a98691a461a4a19491b2b1a2a1326130213064a9a3b7b197a9b6b386a386b286a2869286328682656082605265b8a9b763b7a8b697a6b986a986b38650868265
private theorem box12268_3_gram41_checked : box12268_3_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box12268_3_gram41_run (by decide +kernel)

private def box12268_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram40_right.bind (run row12268Orientation.signs 32 0x321021b932a8b198b19791a481a2a3212130a1203210a9b73286a086b18381a26082213063b797a6b386a386b286a28692863286a0768265605265b8a9b7a3b763b7a8b697a6b986a986b3865086))).map Grid.toRows)
private def box12268_3_gram42_run0 : Option (Grid 12) := box12268_3_gram42_run0Rows.map Grid.ofRows
private theorem box12268_3_gram42_run0_eq : (box12268_3_gram40_right.bind (run row12268Orientation.signs 32 0x321021b932a8b198b19791a481a2a3212130a1203210a9b73286a086b18381a26082213063b797a6b386a386b286a28692863286a0768265605265b8a9b7a3b763b7a8b697a6b986a986b3865086)) = box12268_3_gram42_run0 := by decide +kernel

private def box12268_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram42_run0.bind (run row12268Orientation.signs 7 0x321021b932a8b198b19791a481a2))).map Grid.toRows)
private def box12268_3_gram42_run32 : Option (Grid 12) := box12268_3_gram42_run32Rows.map Grid.ofRows
private theorem box12268_3_gram42_run32_eq : (box12268_3_gram42_run0.bind (run row12268Orientation.signs 7 0x321021b932a8b198b19791a481a2)) = box12268_3_gram42_run32 := by decide +kernel

private theorem box12268_3_gram42_run : box12268_3_gram40_right.bind (run row12268Orientation.signs 39 0x321021b932a8b198b19791a481a2a3212130a1203210a9b73286a086b18381a26082213063b797a6b386a386b286a28692863286a0768265605265b8a9b7a3b763b7a8b697a6b986a986b3865086) = box12268_3_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 7 0x321021b932a8b198b19791a481a2a3212130a1203210a9b73286a086b18381a26082213063b797a6b386a386b286a28692863286a0768265605265b8a9b7a3b763b7a8b697a6b986a986b3865086 box12268_3_gram42_run0_eq (box12268_3_gram42_run32_eq)

def box12268_3_gram42 : Tree 12 := .close 39 0x321021b932a8b198b19791a481a2a3212130a1203210a9b73286a086b18381a26082213063b797a6b386a386b286a28692863286a0768265605265b8a9b7a3b763b7a8b697a6b986a986b3865086
private theorem box12268_3_gram42_checked : box12268_3_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram42_run (by decide +kernel)

def box12268_3_gram40 : Tree 12 := .split 5 0x65b8a9b763b7a7b6b386 6 8 (-28605600257243) box12268_3_gram41 box12268_3_gram42
private theorem box12268_3_gram40_checked : box12268_3_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram40_run box12268_3_gram40_left_eq box12268_3_gram40_right_eq box12268_3_gram41_checked box12268_3_gram42_checked

private def box12268_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram39_right.bind (run row12268Orientation.signs 28 0x861081b961b9b1986198b197b1a491a481a22130a1206120321097a6a086a076a1946082213032a8a9b6a286a375826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_3_gram43_run0 : Option (Grid 12) := box12268_3_gram43_run0Rows.map Grid.ofRows
private theorem box12268_3_gram43_run0_eq : (box12268_3_gram39_right.bind (run row12268Orientation.signs 28 0x861081b961b9b1986198b197b1a491a481a22130a1206120321097a6a086a076a1946082213032a8a9b6a286a375826565b8a9b7a3b7a7b6)) = box12268_3_gram43_run0 := by decide +kernel

private theorem box12268_3_gram43_run : box12268_3_gram39_right.bind (run row12268Orientation.signs 28 0x861081b961b9b1986198b197b1a491a481a22130a1206120321097a6a086a076a1946082213032a8a9b6a286a375826565b8a9b7a3b7a7b6) = box12268_3_gram43_run0 :=
  box12268_3_gram43_run0_eq

def box12268_3_gram43 : Tree 12 := .close 28 0x861081b961b9b1986198b197b1a491a481a22130a1206120321097a6a086a076a1946082213032a8a9b6a286a375826565b8a9b7a3b7a7b6
private theorem box12268_3_gram43_checked : box12268_3_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram43_run (by decide +kernel)

def box12268_3_gram39 : Tree 12 := .split 3 0xa58665b8a986 6 11 (-87492275760244) box12268_3_gram40 box12268_3_gram43
private theorem box12268_3_gram39_checked : box12268_3_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram39_run box12268_3_gram39_left_eq box12268_3_gram39_right_eq box12268_3_gram40_checked box12268_3_gram43_checked

def box12268_3_gram31 : Tree 12 := .split 1 0xa7b6 6 8 (-40382935357843) box12268_3_gram32 box12268_3_gram39
private theorem box12268_3_gram31_checked : box12268_3_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box12268_3_gram31_run box12268_3_gram31_left_eq box12268_3_gram31_right_eq box12268_3_gram32_checked box12268_3_gram39_checked

private def box12268_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram30_right.bind (run row12268Orientation.signs 32 0x96529271726121306120321061b932a8b198b19772b6b296a296a3758265b1a491a461a481a29562a13292712130321064a932a865a7a9b6a7b6a5b672b697a6a375826591a4a194213032a8b6a765a7a9b6a7b6a5b6a375826565b8b6a7a7b6a5b6605265b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_3_gram44_run0 : Option (Grid 12) := box12268_3_gram44_run0Rows.map Grid.ofRows
private theorem box12268_3_gram44_run0_eq : (box12268_3_gram30_right.bind (run row12268Orientation.signs 32 0x96529271726121306120321061b932a8b198b19772b6b296a296a3758265b1a491a461a481a29562a13292712130321064a932a865a7a9b6a7b6a5b672b697a6a375826591a4a194213032a8b6a765a7a9b6a7b6a5b6a375826565b8b6a7a7b6a5b6605265b8a9b7b6a7a7b6)) = box12268_3_gram44_run0 := by decide +kernel

private def box12268_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_gram44_run0.bind (run row12268Orientation.signs 22 0x96529271726121306120321061b932a8b198b19772b6b296a296a3758265b1a491a461a481a29562a1329271))).map Grid.toRows)
private def box12268_3_gram44_run32 : Option (Grid 12) := box12268_3_gram44_run32Rows.map Grid.ofRows
private theorem box12268_3_gram44_run32_eq : (box12268_3_gram44_run0.bind (run row12268Orientation.signs 22 0x96529271726121306120321061b932a8b198b19772b6b296a296a3758265b1a491a461a481a29562a1329271)) = box12268_3_gram44_run32 := by decide +kernel

private theorem box12268_3_gram44_run : box12268_3_gram30_right.bind (run row12268Orientation.signs 54 0x96529271726121306120321061b932a8b198b19772b6b296a296a3758265b1a491a461a481a29562a13292712130321064a932a865a7a9b6a7b6a5b672b697a6a375826591a4a194213032a8b6a765a7a9b6a7b6a5b6a375826565b8b6a7a7b6a5b6605265b8a9b7b6a7a7b6) = box12268_3_gram44_run32 :=
  run_from_eq row12268Orientation.signs 32 22 0x96529271726121306120321061b932a8b198b19772b6b296a296a3758265b1a491a461a481a29562a13292712130321064a932a865a7a9b6a7b6a5b672b697a6a375826591a4a194213032a8b6a765a7a9b6a7b6a5b6a375826565b8b6a7a7b6a5b6605265b8a9b7b6a7a7b6 box12268_3_gram44_run0_eq (box12268_3_gram44_run32_eq)

def box12268_3_gram44 : Tree 12 := .close 54 0x96529271726121306120321061b932a8b198b19772b6b296a296a3758265b1a491a461a481a29562a13292712130321064a932a865a7a9b6a7b6a5b672b697a6a375826591a4a194213032a8b6a765a7a9b6a7b6a5b6a375826565b8b6a7a7b6a5b6605265b8a9b7b6a7a7b6
private theorem box12268_3_gram44_checked : box12268_3_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box12268_3_gram44_run (by decide +kernel)

def box12268_3_gram30 : Tree 12 := .split 0 0x0 6 11 (-63937605559043) box12268_3_gram31 box12268_3_gram44
private theorem box12268_3_gram30_checked : box12268_3_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram30_run box12268_3_gram30_left_eq box12268_3_gram30_right_eq box12268_3_gram31_checked box12268_3_gram44_checked

def box12268_3_gram14 : Tree 12 := .split 0 0x0 6 8 (-63937605559043) box12268_3_gram15 box12268_3_gram30
private theorem box12268_3_gram14_checked : box12268_3_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram14_run box12268_3_gram14_left_eq box12268_3_gram14_right_eq box12268_3_gram15_checked box12268_3_gram30_checked

def box12268_3_gram2 : Tree 12 := .split 0 0x0 6 11 (-111046945961444) box12268_3_gram3 box12268_3_gram14
theorem box12268_3_gram2_checked : box12268_3_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_3_gram2_run box12268_3_gram2_left_eq box12268_3_gram2_right_eq box12268_3_gram3_checked box12268_3_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

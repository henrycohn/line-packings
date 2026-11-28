module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box06.Bounds

/-! # Gram checks for row 12268 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram2_left.bind (run row12268Orientation.signs 4 0x64ba64b965b7b386))).map Grid.toRows)
private def box12268_6_gram3_run0 : Option (Grid 12) := box12268_6_gram3_run0Rows.map Grid.ofRows
private theorem box12268_6_gram3_run0_eq : (box12268_6_gram2_left.bind (run row12268Orientation.signs 4 0x64ba64b965b7b386)) = box12268_6_gram3_run0 := by decide +kernel

private theorem box12268_6_gram3_run : box12268_6_gram2_left.bind (run row12268Orientation.signs 4 0x64ba64b965b7b386) = box12268_6_gram3_run0 :=
  box12268_6_gram3_run0_eq

private def box12268_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram3_run0 0 0 6 8 (-66641564686245) false).map Grid.toRows)
private def box12268_6_gram3_left : Option (Grid 12) := box12268_6_gram3_leftRows.map Grid.ofRows
private theorem box12268_6_gram3_left_eq : splitChild? row12268Orientation.signs box12268_6_gram3_run0 0 0 6 8 (-66641564686245) false = box12268_6_gram3_left := by decide +kernel

private def box12268_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram3_run0 0 0 6 8 (-66641564686245) true).map Grid.toRows)
private def box12268_6_gram3_right : Option (Grid 12) := box12268_6_gram3_rightRows.map Grid.ofRows
private theorem box12268_6_gram3_right_eq : splitChild? row12268Orientation.signs box12268_6_gram3_run0 0 0 6 8 (-66641564686245) true = box12268_6_gram3_right := by decide +kernel

private def box12268_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram3_left.bind (run row12268Orientation.signs 23 0x61a4a194a9b291b2a13261323241213032b842969286a37682b5b285b183617363b7a7b692b682b6b386a386b685))).map Grid.toRows)
private def box12268_6_gram4_run0 : Option (Grid 12) := box12268_6_gram4_run0Rows.map Grid.ofRows
private theorem box12268_6_gram4_run0_eq : (box12268_6_gram3_left.bind (run row12268Orientation.signs 23 0x61a4a194a9b291b2a13261323241213032b842969286a37682b5b285b183617363b7a7b692b682b6b386a386b685)) = box12268_6_gram4_run0 := by decide +kernel

private theorem box12268_6_gram4_run : box12268_6_gram3_left.bind (run row12268Orientation.signs 23 0x61a4a194a9b291b2a13261323241213032b842969286a37682b5b285b183617363b7a7b692b682b6b386a386b685) = box12268_6_gram4_run0 :=
  box12268_6_gram4_run0_eq

def box12268_6_gram4 : Tree 12 := .close 23 0x61a4a194a9b291b2a13261323241213032b842969286a37682b5b285b183617363b7a7b692b682b6b386a386b685
private theorem box12268_6_gram4_checked : box12268_6_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram4_run (by decide +kernel)

private theorem box12268_6_gram5_run : box12268_6_gram3_right.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram3_right :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram3_right

private def box12268_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram3_right 0 0 6 11 (-151782002402975) false).map Grid.toRows)
private def box12268_6_gram5_left : Option (Grid 12) := box12268_6_gram5_leftRows.map Grid.ofRows
private theorem box12268_6_gram5_left_eq : splitChild? row12268Orientation.signs box12268_6_gram3_right 0 0 6 11 (-151782002402975) false = box12268_6_gram5_left := by decide +kernel

private def box12268_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram3_right 0 0 6 11 (-151782002402975) true).map Grid.toRows)
private def box12268_6_gram5_right : Option (Grid 12) := box12268_6_gram5_rightRows.map Grid.ofRows
private theorem box12268_6_gram5_right_eq : splitChild? row12268Orientation.signs box12268_6_gram3_right 0 0 6 11 (-151782002402975) true = box12268_6_gram5_right := by decide +kernel

private def box12268_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12268_6_gram6_run0 : Option (Grid 12) := box12268_6_gram6_run0Rows.map Grid.ofRows
private theorem box12268_6_gram6_run0_eq : (box12268_6_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6)) = box12268_6_gram6_run0 := by decide +kernel

private theorem box12268_6_gram6_run : box12268_6_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6) = box12268_6_gram6_run0 :=
  box12268_6_gram6_run0_eq

def box12268_6_gram6 : Tree 12 := .close 3 0x82b5b28582b6
private theorem box12268_6_gram6_checked : box12268_6_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram6_run (by decide +kernel)

private def box12268_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram5_right.bind (run row12268Orientation.signs 3 0x63b7a7b692b6))).map Grid.toRows)
private def box12268_6_gram7_run0 : Option (Grid 12) := box12268_6_gram7_run0Rows.map Grid.ofRows
private theorem box12268_6_gram7_run0_eq : (box12268_6_gram5_right.bind (run row12268Orientation.signs 3 0x63b7a7b692b6)) = box12268_6_gram7_run0 := by decide +kernel

private theorem box12268_6_gram7_run : box12268_6_gram5_right.bind (run row12268Orientation.signs 3 0x63b7a7b692b6) = box12268_6_gram7_run0 :=
  box12268_6_gram7_run0_eq

private def box12268_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram7_run0 0 0 6 8 (-43352836386112) false).map Grid.toRows)
private def box12268_6_gram7_left : Option (Grid 12) := box12268_6_gram7_leftRows.map Grid.ofRows
private theorem box12268_6_gram7_left_eq : splitChild? row12268Orientation.signs box12268_6_gram7_run0 0 0 6 8 (-43352836386112) false = box12268_6_gram7_left := by decide +kernel

private def box12268_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram7_run0 0 0 6 8 (-43352836386112) true).map Grid.toRows)
private def box12268_6_gram7_right : Option (Grid 12) := box12268_6_gram7_rightRows.map Grid.ofRows
private theorem box12268_6_gram7_right_eq : splitChild? row12268Orientation.signs box12268_6_gram7_run0 0 0 6 8 (-43352836386112) true = box12268_6_gram7_right := by decide +kernel

private def box12268_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram7_left.bind (run row12268Orientation.signs 32 0xa24142a021303210429692863286a086a176a07682b5b28561a4a194a9b291b2b1a26082a13260323241213043a64296a386a28692863286a37682b5b285b173617363b782b6b386))).map Grid.toRows)
private def box12268_6_gram8_run0 : Option (Grid 12) := box12268_6_gram8_run0Rows.map Grid.ofRows
private theorem box12268_6_gram8_run0_eq : (box12268_6_gram7_left.bind (run row12268Orientation.signs 32 0xa24142a021303210429692863286a086a176a07682b5b28561a4a194a9b291b2b1a26082a13260323241213043a64296a386a28692863286a37682b5b285b173617363b782b6b386)) = box12268_6_gram8_run0 := by decide +kernel

private def box12268_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram8_run0.bind (run row12268Orientation.signs 4 0xa24142a021303210))).map Grid.toRows)
private def box12268_6_gram8_run32 : Option (Grid 12) := box12268_6_gram8_run32Rows.map Grid.ofRows
private theorem box12268_6_gram8_run32_eq : (box12268_6_gram8_run0.bind (run row12268Orientation.signs 4 0xa24142a021303210)) = box12268_6_gram8_run32 := by decide +kernel

private theorem box12268_6_gram8_run : box12268_6_gram7_left.bind (run row12268Orientation.signs 36 0xa24142a021303210429692863286a086a176a07682b5b28561a4a194a9b291b2b1a26082a13260323241213043a64296a386a28692863286a37682b5b285b173617363b782b6b386) = box12268_6_gram8_run32 :=
  run_from_eq row12268Orientation.signs 32 4 0xa24142a021303210429692863286a086a176a07682b5b28561a4a194a9b291b2b1a26082a13260323241213043a64296a386a28692863286a37682b5b285b173617363b782b6b386 box12268_6_gram8_run0_eq (box12268_6_gram8_run32_eq)

def box12268_6_gram8 : Tree 12 := .close 36 0xa24142a021303210429692863286a086a176a07682b5b28561a4a194a9b291b2b1a26082a13260323241213043a64296a386a28692863286a37682b5b285b173617363b782b6b386
private theorem box12268_6_gram8_checked : box12268_6_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram8_run (by decide +kernel)

private theorem box12268_6_gram9_run : box12268_6_gram7_right.bind (run row12268Orientation.signs 0 0x0) = box12268_6_gram7_right :=
  run_from_zero row12268Orientation.signs 0 box12268_6_gram7_right

private def box12268_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram7_right 0 0 6 11 (-132500511844743) false).map Grid.toRows)
private def box12268_6_gram9_left : Option (Grid 12) := box12268_6_gram9_leftRows.map Grid.ofRows
private theorem box12268_6_gram9_left_eq : splitChild? row12268Orientation.signs box12268_6_gram7_right 0 0 6 11 (-132500511844743) false = box12268_6_gram9_left := by decide +kernel

private def box12268_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram7_right 0 0 6 11 (-132500511844743) true).map Grid.toRows)
private def box12268_6_gram9_right : Option (Grid 12) := box12268_6_gram9_rightRows.map Grid.ofRows
private theorem box12268_6_gram9_right_eq : splitChild? row12268Orientation.signs box12268_6_gram7_right 0 0 6 11 (-132500511844743) true = box12268_6_gram9_right := by decide +kernel

private def box12268_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram9_left.bind (run row12268Orientation.signs 19 0xa142a13232414231213043a64296a386a2863286a37682b5b28564ba64b963b792b682b6b386))).map Grid.toRows)
private def box12268_6_gram10_run0 : Option (Grid 12) := box12268_6_gram10_run0Rows.map Grid.ofRows
private theorem box12268_6_gram10_run0_eq : (box12268_6_gram9_left.bind (run row12268Orientation.signs 19 0xa142a13232414231213043a64296a386a2863286a37682b5b28564ba64b963b792b682b6b386)) = box12268_6_gram10_run0 := by decide +kernel

private theorem box12268_6_gram10_run : box12268_6_gram9_left.bind (run row12268Orientation.signs 19 0xa142a13232414231213043a64296a386a2863286a37682b5b28564ba64b963b792b682b6b386) = box12268_6_gram10_run0 :=
  box12268_6_gram10_run0_eq

def box12268_6_gram10 : Tree 12 := .close 19 0xa142a13232414231213043a64296a386a2863286a37682b5b28564ba64b963b792b682b6b386
private theorem box12268_6_gram10_checked : box12268_6_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram10_run (by decide +kernel)

private def box12268_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram9_right.bind (run row12268Orientation.signs 18 0x4031431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b6b386))).map Grid.toRows)
private def box12268_6_gram11_run0 : Option (Grid 12) := box12268_6_gram11_run0Rows.map Grid.ofRows
private theorem box12268_6_gram11_run0_eq : (box12268_6_gram9_right.bind (run row12268Orientation.signs 18 0x4031431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b6b386)) = box12268_6_gram11_run0 := by decide +kernel

private theorem box12268_6_gram11_run : box12268_6_gram9_right.bind (run row12268Orientation.signs 18 0x4031431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b6b386) = box12268_6_gram11_run0 :=
  box12268_6_gram11_run0_eq

private def box12268_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram11_run0 0 0 6 8 (-31708472236045) false).map Grid.toRows)
private def box12268_6_gram11_left : Option (Grid 12) := box12268_6_gram11_leftRows.map Grid.ofRows
private theorem box12268_6_gram11_left_eq : splitChild? row12268Orientation.signs box12268_6_gram11_run0 0 0 6 8 (-31708472236045) false = box12268_6_gram11_left := by decide +kernel

private def box12268_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_6_gram11_run0 0 0 6 8 (-31708472236045) true).map Grid.toRows)
private def box12268_6_gram11_right : Option (Grid 12) := box12268_6_gram11_rightRows.map Grid.ofRows
private theorem box12268_6_gram11_right_eq : splitChild? row12268Orientation.signs box12268_6_gram11_run0 0 0 6 8 (-31708472236045) true = box12268_6_gram11_right := by decide +kernel

private def box12268_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram11_left.bind (run row12268Orientation.signs 32 0x312021b9b19792863286b18682b5b2856194917474534310549782b5b2854375b1a491a48173a9b2a1324031213054ba75b853b8a586b386a386a286328682b5b285437553b8a3b763b787b682b687a6b386))).map Grid.toRows)
private def box12268_6_gram12_run0 : Option (Grid 12) := box12268_6_gram12_run0Rows.map Grid.ofRows
private theorem box12268_6_gram12_run0_eq : (box12268_6_gram11_left.bind (run row12268Orientation.signs 32 0x312021b9b19792863286b18682b5b2856194917474534310549782b5b2854375b1a491a48173a9b2a1324031213054ba75b853b8a586b386a386a286328682b5b285437553b8a3b763b787b682b687a6b386)) = box12268_6_gram12_run0 := by decide +kernel

private def box12268_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram12_run0.bind (run row12268Orientation.signs 9 0x312021b9b19792863286b18682b5b2856194))).map Grid.toRows)
private def box12268_6_gram12_run32 : Option (Grid 12) := box12268_6_gram12_run32Rows.map Grid.ofRows
private theorem box12268_6_gram12_run32_eq : (box12268_6_gram12_run0.bind (run row12268Orientation.signs 9 0x312021b9b19792863286b18682b5b2856194)) = box12268_6_gram12_run32 := by decide +kernel

private theorem box12268_6_gram12_run : box12268_6_gram11_left.bind (run row12268Orientation.signs 41 0x312021b9b19792863286b18682b5b2856194917474534310549782b5b2854375b1a491a48173a9b2a1324031213054ba75b853b8a586b386a386a286328682b5b285437553b8a3b763b787b682b687a6b386) = box12268_6_gram12_run32 :=
  run_from_eq row12268Orientation.signs 32 9 0x312021b9b19792863286b18682b5b2856194917474534310549782b5b2854375b1a491a48173a9b2a1324031213054ba75b853b8a586b386a386a286328682b5b285437553b8a3b763b787b682b687a6b386 box12268_6_gram12_run0_eq (box12268_6_gram12_run32_eq)

def box12268_6_gram12 : Tree 12 := .close 41 0x312021b9b19792863286b18682b5b2856194917474534310549782b5b2854375b1a491a48173a9b2a1324031213054ba75b853b8a586b386a386a286328682b5b285437553b8a3b763b787b682b687a6b386
private theorem box12268_6_gram12_checked : box12268_6_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram12_run (by decide +kernel)

private def box12268_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram11_right.bind (run row12268Orientation.signs 32 0xa832829132919271a3419341a24143212130321081b921b972a9b198b197a19742964375a974917474536453213043103210549753863286437574534031213075b8a3b763b7549787a6a9869586b3865386b286328643758265b1737453431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310))).map Grid.toRows)
private def box12268_6_gram13_run0 : Option (Grid 12) := box12268_6_gram13_run0Rows.map Grid.ofRows
private theorem box12268_6_gram13_run0_eq : (box12268_6_gram11_right.bind (run row12268Orientation.signs 32 0xa832829132919271a3419341a24143212130321081b921b972a9b198b197a19742964375a974917474536453213043103210549753863286437574534031213075b8a3b763b7549787a6a9869586b3865386b286328643758265b1737453431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310)) = box12268_6_gram13_run0 := by decide +kernel

private def box12268_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram13_run0.bind (run row12268Orientation.signs 30 0xa832829132919271a3419341a24143212130321081b921b972a9b198b197a19742964375a97491747453645321304310321054975386328643757453))).map Grid.toRows)
private def box12268_6_gram13_run32 : Option (Grid 12) := box12268_6_gram13_run32Rows.map Grid.ofRows
private theorem box12268_6_gram13_run32_eq : (box12268_6_gram13_run0.bind (run row12268Orientation.signs 30 0xa832829132919271a3419341a24143212130321081b921b972a9b198b197a19742964375a97491747453645321304310321054975386328643757453)) = box12268_6_gram13_run32 := by decide +kernel

private theorem box12268_6_gram13_run : box12268_6_gram11_right.bind (run row12268Orientation.signs 62 0xa832829132919271a3419341a24143212130321081b921b972a9b198b197a19742964375a974917474536453213043103210549753863286437574534031213075b8a3b763b7549787a6a9869586b3865386b286328643758265b1737453431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310) = box12268_6_gram13_run32 :=
  run_from_eq row12268Orientation.signs 32 30 0xa832829132919271a3419341a24143212130321081b921b972a9b198b197a19742964375a974917474536453213043103210549753863286437574534031213075b8a3b763b7549787a6a9869586b3865386b286328643758265b1737453431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310 box12268_6_gram13_run0_eq (box12268_6_gram13_run32_eq)

def box12268_6_gram13 : Tree 12 := .close 62 0xa832829132919271a3419341a24143212130321081b921b972a9b198b197a19742964375a974917474536453213043103210549753863286437574534031213075b8a3b763b7549787a6a9869586b3865386b286328643758265b1737453431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310
private theorem box12268_6_gram13_checked : box12268_6_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box12268_6_gram13_run (by decide +kernel)

def box12268_6_gram11 : Tree 12 := .split 18 0x4031431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b6b386 6 8 (-31708472236045) box12268_6_gram12 box12268_6_gram13
private theorem box12268_6_gram11_checked : box12268_6_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram11_run box12268_6_gram11_left_eq box12268_6_gram11_right_eq box12268_6_gram12_checked box12268_6_gram13_checked

def box12268_6_gram9 : Tree 12 := .split 0 0x0 6 11 (-132500511844743) box12268_6_gram10 box12268_6_gram11
private theorem box12268_6_gram9_checked : box12268_6_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram9_run box12268_6_gram9_left_eq box12268_6_gram9_right_eq box12268_6_gram10_checked box12268_6_gram11_checked

def box12268_6_gram7 : Tree 12 := .split 3 0x63b7a7b692b6 6 8 (-43352836386112) box12268_6_gram8 box12268_6_gram9
private theorem box12268_6_gram7_checked : box12268_6_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram7_run box12268_6_gram7_left_eq box12268_6_gram7_right_eq box12268_6_gram8_checked box12268_6_gram9_checked

def box12268_6_gram5 : Tree 12 := .split 0 0x0 6 11 (-151782002402975) box12268_6_gram6 box12268_6_gram7
private theorem box12268_6_gram5_checked : box12268_6_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_6_gram5_run box12268_6_gram5_left_eq box12268_6_gram5_right_eq box12268_6_gram6_checked box12268_6_gram7_checked

def box12268_6_gram3 : Tree 12 := .split 4 0x64ba64b965b7b386 6 8 (-66641564686245) box12268_6_gram4 box12268_6_gram5
theorem box12268_6_gram3_checked : box12268_6_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_6_gram3_run box12268_6_gram3_left_eq box12268_6_gram3_right_eq box12268_6_gram4_checked box12268_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

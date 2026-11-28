module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box09.Bounds

/-! # Gram checks for row 12268 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram2_left.bind (run row12268Orientation.signs 9 0x63b782b5b685b28564ba64b965b782b6b386))).map Grid.toRows)
private def box12268_9_gram3_run0 : Option (Grid 12) := box12268_9_gram3_run0Rows.map Grid.ofRows
private theorem box12268_9_gram3_run0_eq : (box12268_9_gram2_left.bind (run row12268Orientation.signs 9 0x63b782b5b685b28564ba64b965b782b6b386)) = box12268_9_gram3_run0 := by decide +kernel

private theorem box12268_9_gram3_run : box12268_9_gram2_left.bind (run row12268Orientation.signs 9 0x63b782b5b685b28564ba64b965b782b6b386) = box12268_9_gram3_run0 :=
  box12268_9_gram3_run0_eq

private def box12268_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram3_run0 0 0 6 8 (-66912318150567) false).map Grid.toRows)
private def box12268_9_gram3_left : Option (Grid 12) := box12268_9_gram3_leftRows.map Grid.ofRows
private theorem box12268_9_gram3_left_eq : splitChild? row12268Orientation.signs box12268_9_gram3_run0 0 0 6 8 (-66912318150567) false = box12268_9_gram3_left := by decide +kernel

private def box12268_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram3_run0 0 0 6 8 (-66912318150567) true).map Grid.toRows)
private def box12268_9_gram3_right : Option (Grid 12) := box12268_9_gram3_rightRows.map Grid.ofRows
private theorem box12268_9_gram3_right_eq : splitChild? row12268Orientation.signs box12268_9_gram3_run0 0 0 6 8 (-66912318150567) true = box12268_9_gram3_right := by decide +kernel

private def box12268_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram3_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12268_9_gram4_run0 : Option (Grid 12) := box12268_9_gram4_run0Rows.map Grid.ofRows
private theorem box12268_9_gram4_run0_eq : (box12268_9_gram3_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6)) = box12268_9_gram4_run0 := by decide +kernel

private theorem box12268_9_gram4_run : box12268_9_gram3_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6) = box12268_9_gram4_run0 :=
  box12268_9_gram4_run0_eq

def box12268_9_gram4 : Tree 12 := .close 3 0x82b5b28582b6
private theorem box12268_9_gram4_checked : box12268_9_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram4_run (by decide +kernel)

private theorem box12268_9_gram5_run : box12268_9_gram3_right.bind (run row12268Orientation.signs 0 0x0) = box12268_9_gram3_right :=
  run_from_zero row12268Orientation.signs 0 box12268_9_gram3_right

private def box12268_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram3_right 0 0 6 11 (-149098714127715) false).map Grid.toRows)
private def box12268_9_gram5_left : Option (Grid 12) := box12268_9_gram5_leftRows.map Grid.ofRows
private theorem box12268_9_gram5_left_eq : splitChild? row12268Orientation.signs box12268_9_gram3_right 0 0 6 11 (-149098714127715) false = box12268_9_gram5_left := by decide +kernel

private def box12268_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram3_right 0 0 6 11 (-149098714127715) true).map Grid.toRows)
private def box12268_9_gram5_right : Option (Grid 12) := box12268_9_gram5_rightRows.map Grid.ofRows
private theorem box12268_9_gram5_right_eq : splitChild? row12268Orientation.signs box12268_9_gram3_right 0 0 6 11 (-149098714127715) true = box12268_9_gram5_right := by decide +kernel

private def box12268_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram5_left.bind (run row12268Orientation.signs 4 0xb85282b6b28686b2))).map Grid.toRows)
private def box12268_9_gram6_run0 : Option (Grid 12) := box12268_9_gram6_run0Rows.map Grid.ofRows
private theorem box12268_9_gram6_run0_eq : (box12268_9_gram5_left.bind (run row12268Orientation.signs 4 0xb85282b6b28686b2)) = box12268_9_gram6_run0 := by decide +kernel

private theorem box12268_9_gram6_run : box12268_9_gram5_left.bind (run row12268Orientation.signs 4 0xb85282b6b28686b2) = box12268_9_gram6_run0 :=
  box12268_9_gram6_run0_eq

def box12268_9_gram6 : Tree 12 := .close 4 0xb85282b6b28686b2
private theorem box12268_9_gram6_checked : box12268_9_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram6_run (by decide +kernel)

private def box12268_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6))).map Grid.toRows)
private def box12268_9_gram7_run0 : Option (Grid 12) := box12268_9_gram7_run0Rows.map Grid.ofRows
private theorem box12268_9_gram7_run0_eq : (box12268_9_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6)) = box12268_9_gram7_run0 := by decide +kernel

private theorem box12268_9_gram7_run : box12268_9_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6) = box12268_9_gram7_run0 :=
  box12268_9_gram7_run0_eq

private def box12268_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram7_run0 0 0 6 8 (-45114862506241) false).map Grid.toRows)
private def box12268_9_gram7_left : Option (Grid 12) := box12268_9_gram7_leftRows.map Grid.ofRows
private theorem box12268_9_gram7_left_eq : splitChild? row12268Orientation.signs box12268_9_gram7_run0 0 0 6 8 (-45114862506241) false = box12268_9_gram7_left := by decide +kernel

private def box12268_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram7_run0 0 0 6 8 (-45114862506241) true).map Grid.toRows)
private def box12268_9_gram7_right : Option (Grid 12) := box12268_9_gram7_rightRows.map Grid.ofRows
private theorem box12268_9_gram7_right_eq : splitChild? row12268Orientation.signs box12268_9_gram7_run0 0 0 6 8 (-45114862506241) true = box12268_9_gram7_right := by decide +kernel

private def box12268_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram7_left.bind (run row12268Orientation.signs 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386))).map Grid.toRows)
private def box12268_9_gram8_run0 : Option (Grid 12) := box12268_9_gram8_run0Rows.map Grid.ofRows
private theorem box12268_9_gram8_run0_eq : (box12268_9_gram7_left.bind (run row12268Orientation.signs 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386)) = box12268_9_gram8_run0 := by decide +kernel

private theorem box12268_9_gram8_run : box12268_9_gram7_left.bind (run row12268Orientation.signs 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386) = box12268_9_gram8_run0 :=
  box12268_9_gram8_run0_eq

def box12268_9_gram8 : Tree 12 := .close 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386
private theorem box12268_9_gram8_checked : box12268_9_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram8_run (by decide +kernel)

private def box12268_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram7_right.bind (run row12268Orientation.signs 1 0xa386))).map Grid.toRows)
private def box12268_9_gram9_run0 : Option (Grid 12) := box12268_9_gram9_run0Rows.map Grid.ofRows
private theorem box12268_9_gram9_run0_eq : (box12268_9_gram7_right.bind (run row12268Orientation.signs 1 0xa386)) = box12268_9_gram9_run0 := by decide +kernel

private theorem box12268_9_gram9_run : box12268_9_gram7_right.bind (run row12268Orientation.signs 1 0xa386) = box12268_9_gram9_run0 :=
  box12268_9_gram9_run0_eq

private def box12268_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram9_run0 0 0 6 11 (-131985535749835) false).map Grid.toRows)
private def box12268_9_gram9_left : Option (Grid 12) := box12268_9_gram9_leftRows.map Grid.ofRows
private theorem box12268_9_gram9_left_eq : splitChild? row12268Orientation.signs box12268_9_gram9_run0 0 0 6 11 (-131985535749835) false = box12268_9_gram9_left := by decide +kernel

private def box12268_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram9_run0 0 0 6 11 (-131985535749835) true).map Grid.toRows)
private def box12268_9_gram9_right : Option (Grid 12) := box12268_9_gram9_rightRows.map Grid.ofRows
private theorem box12268_9_gram9_right_eq : splitChild? row12268Orientation.signs box12268_9_gram9_run0 0 0 6 11 (-131985535749835) true = box12268_9_gram9_right := by decide +kernel

private def box12268_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram9_left.bind (run row12268Orientation.signs 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286))).map Grid.toRows)
private def box12268_9_gram10_run0 : Option (Grid 12) := box12268_9_gram10_run0Rows.map Grid.ofRows
private theorem box12268_9_gram10_run0_eq : (box12268_9_gram9_left.bind (run row12268Orientation.signs 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286)) = box12268_9_gram10_run0 := by decide +kernel

private theorem box12268_9_gram10_run : box12268_9_gram9_left.bind (run row12268Orientation.signs 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286) = box12268_9_gram10_run0 :=
  box12268_9_gram10_run0_eq

def box12268_9_gram10 : Tree 12 := .close 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286
private theorem box12268_9_gram10_checked : box12268_9_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram10_run (by decide +kernel)

private def box12268_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram9_right.bind (run row12268Orientation.signs 29 0x40314310403143104375745340314310403143757453431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b672b6b386))).map Grid.toRows)
private def box12268_9_gram11_run0 : Option (Grid 12) := box12268_9_gram11_run0Rows.map Grid.ofRows
private theorem box12268_9_gram11_run0_eq : (box12268_9_gram9_right.bind (run row12268Orientation.signs 29 0x40314310403143104375745340314310403143757453431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b672b6b386)) = box12268_9_gram11_run0 := by decide +kernel

private theorem box12268_9_gram11_run : box12268_9_gram9_right.bind (run row12268Orientation.signs 29 0x40314310403143104375745340314310403143757453431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b672b6b386) = box12268_9_gram11_run0 :=
  box12268_9_gram11_run0_eq

private def box12268_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram11_run0 0 0 6 8 (-34216134684078) false).map Grid.toRows)
private def box12268_9_gram11_left : Option (Grid 12) := box12268_9_gram11_leftRows.map Grid.ofRows
private theorem box12268_9_gram11_left_eq : splitChild? row12268Orientation.signs box12268_9_gram11_run0 0 0 6 8 (-34216134684078) false = box12268_9_gram11_left := by decide +kernel

private def box12268_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_9_gram11_run0 0 0 6 8 (-34216134684078) true).map Grid.toRows)
private def box12268_9_gram11_right : Option (Grid 12) := box12268_9_gram11_rightRows.map Grid.ofRows
private theorem box12268_9_gram11_right_eq : splitChild? row12268Orientation.signs box12268_9_gram11_run0 0 0 6 8 (-34216134684078) true = box12268_9_gram11_right := by decide +kernel

private def box12268_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram11_left.bind (run row12268Orientation.signs 13 0x312021b9b1979286328682b5b285b19491747453549782b69586))).map Grid.toRows)
private def box12268_9_gram12_run0 : Option (Grid 12) := box12268_9_gram12_run0Rows.map Grid.ofRows
private theorem box12268_9_gram12_run0_eq : (box12268_9_gram11_left.bind (run row12268Orientation.signs 13 0x312021b9b1979286328682b5b285b19491747453549782b69586)) = box12268_9_gram12_run0 := by decide +kernel

private theorem box12268_9_gram12_run : box12268_9_gram11_left.bind (run row12268Orientation.signs 13 0x312021b9b1979286328682b5b285b19491747453549782b69586) = box12268_9_gram12_run0 :=
  box12268_9_gram12_run0_eq

def box12268_9_gram12 : Tree 12 := .close 13 0x312021b9b1979286328682b5b285b19491747453549782b69586
private theorem box12268_9_gram12_checked : box12268_9_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_9_gram12_run (by decide +kernel)

private def box12268_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram11_right.bind (run row12268Orientation.signs 32 0x312032a8a27682b5b28521a4a3947294a17442a38263745343a2a34242719341423121304310321021b972a8a3b763b75497b197a197a9869586b386a286b1864375b19461949174817374534031431075b865b893b853b863b75497a8b687b687a642969586b3869286745340314310))).map Grid.toRows)
private def box12268_9_gram13_run0 : Option (Grid 12) := box12268_9_gram13_run0Rows.map Grid.ofRows
private theorem box12268_9_gram13_run0_eq : (box12268_9_gram11_right.bind (run row12268Orientation.signs 32 0x312032a8a27682b5b28521a4a3947294a17442a38263745343a2a34242719341423121304310321021b972a8a3b763b75497b197a197a9869586b386a286b1864375b19461949174817374534031431075b865b893b853b863b75497a8b687b687a642969586b3869286745340314310)) = box12268_9_gram13_run0 := by decide +kernel

private def box12268_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_9_gram13_run0.bind (run row12268Orientation.signs 24 0x312032a8a27682b5b28521a4a3947294a17442a38263745343a2a34242719341423121304310321021b972a8a3b763b7))).map Grid.toRows)
private def box12268_9_gram13_run32 : Option (Grid 12) := box12268_9_gram13_run32Rows.map Grid.ofRows
private theorem box12268_9_gram13_run32_eq : (box12268_9_gram13_run0.bind (run row12268Orientation.signs 24 0x312032a8a27682b5b28521a4a3947294a17442a38263745343a2a34242719341423121304310321021b972a8a3b763b7)) = box12268_9_gram13_run32 := by decide +kernel

private theorem box12268_9_gram13_run : box12268_9_gram11_right.bind (run row12268Orientation.signs 56 0x312032a8a27682b5b28521a4a3947294a17442a38263745343a2a34242719341423121304310321021b972a8a3b763b75497b197a197a9869586b386a286b1864375b19461949174817374534031431075b865b893b853b863b75497a8b687b687a642969586b3869286745340314310) = box12268_9_gram13_run32 :=
  run_from_eq row12268Orientation.signs 32 24 0x312032a8a27682b5b28521a4a3947294a17442a38263745343a2a34242719341423121304310321021b972a8a3b763b75497b197a197a9869586b386a286b1864375b19461949174817374534031431075b865b893b853b863b75497a8b687b687a642969586b3869286745340314310 box12268_9_gram13_run0_eq (box12268_9_gram13_run32_eq)

def box12268_9_gram13 : Tree 12 := .close 56 0x312032a8a27682b5b28521a4a3947294a17442a38263745343a2a34242719341423121304310321021b972a8a3b763b75497b197a197a9869586b386a286b1864375b19461949174817374534031431075b865b893b853b863b75497a8b687b687a642969586b3869286745340314310
private theorem box12268_9_gram13_checked : box12268_9_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box12268_9_gram13_run (by decide +kernel)

def box12268_9_gram11 : Tree 12 := .split 29 0x40314310403143104375745340314310403143757453431040314310403143104031437554ba549774a6a586958665b853b8a8b6a7b672b6b386 6 8 (-34216134684078) box12268_9_gram12 box12268_9_gram13
private theorem box12268_9_gram11_checked : box12268_9_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram11_run box12268_9_gram11_left_eq box12268_9_gram11_right_eq box12268_9_gram12_checked box12268_9_gram13_checked

def box12268_9_gram9 : Tree 12 := .split 1 0xa386 6 11 (-131985535749835) box12268_9_gram10 box12268_9_gram11
private theorem box12268_9_gram9_checked : box12268_9_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram9_run box12268_9_gram9_left_eq box12268_9_gram9_right_eq box12268_9_gram10_checked box12268_9_gram11_checked

def box12268_9_gram7 : Tree 12 := .split 3 0xa3b7a7b692b6 6 8 (-45114862506241) box12268_9_gram8 box12268_9_gram9
private theorem box12268_9_gram7_checked : box12268_9_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram7_run box12268_9_gram7_left_eq box12268_9_gram7_right_eq box12268_9_gram8_checked box12268_9_gram9_checked

def box12268_9_gram5 : Tree 12 := .split 0 0x0 6 11 (-149098714127715) box12268_9_gram6 box12268_9_gram7
private theorem box12268_9_gram5_checked : box12268_9_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_9_gram5_run box12268_9_gram5_left_eq box12268_9_gram5_right_eq box12268_9_gram6_checked box12268_9_gram7_checked

def box12268_9_gram3 : Tree 12 := .split 9 0x63b782b5b685b28564ba64b965b782b6b386 6 8 (-66912318150567) box12268_9_gram4 box12268_9_gram5
theorem box12268_9_gram3_checked : box12268_9_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_9_gram3_run box12268_9_gram3_left_eq box12268_9_gram3_right_eq box12268_9_gram4_checked box12268_9_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

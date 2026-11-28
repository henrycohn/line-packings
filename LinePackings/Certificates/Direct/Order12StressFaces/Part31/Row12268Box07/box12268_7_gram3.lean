module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.Bounds

/-! # Gram checks for row 12268 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram2_left.bind (run row12268Orientation.signs 8 0x82b5b28582b5b28564ba64b982b6b386))).map Grid.toRows)
private def box12268_7_gram3_run0 : Option (Grid 12) := box12268_7_gram3_run0Rows.map Grid.ofRows
private theorem box12268_7_gram3_run0_eq : (box12268_7_gram2_left.bind (run row12268Orientation.signs 8 0x82b5b28582b5b28564ba64b982b6b386)) = box12268_7_gram3_run0 := by decide +kernel

private theorem box12268_7_gram3_run : box12268_7_gram2_left.bind (run row12268Orientation.signs 8 0x82b5b28582b5b28564ba64b982b6b386) = box12268_7_gram3_run0 :=
  box12268_7_gram3_run0_eq

private def box12268_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram3_run0 0 0 6 8 (-67545793703079) false).map Grid.toRows)
private def box12268_7_gram3_left : Option (Grid 12) := box12268_7_gram3_leftRows.map Grid.ofRows
private theorem box12268_7_gram3_left_eq : splitChild? row12268Orientation.signs box12268_7_gram3_run0 0 0 6 8 (-67545793703079) false = box12268_7_gram3_left := by decide +kernel

private def box12268_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram3_run0 0 0 6 8 (-67545793703079) true).map Grid.toRows)
private def box12268_7_gram3_right : Option (Grid 12) := box12268_7_gram3_rightRows.map Grid.ofRows
private theorem box12268_7_gram3_right_eq : splitChild? row12268Orientation.signs box12268_7_gram3_run0 0 0 6 8 (-67545793703079) true = box12268_7_gram3_right := by decide +kernel

private def box12268_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram3_left.bind (run row12268Orientation.signs 25 0x106361b2b192b9826082b142b1326032213042b932b863b792b6b4a64296928682b5b685b285617365b863b792b682b6b386))).map Grid.toRows)
private def box12268_7_gram4_run0 : Option (Grid 12) := box12268_7_gram4_run0Rows.map Grid.ofRows
private theorem box12268_7_gram4_run0_eq : (box12268_7_gram3_left.bind (run row12268Orientation.signs 25 0x106361b2b192b9826082b142b1326032213042b932b863b792b6b4a64296928682b5b685b285617365b863b792b682b6b386)) = box12268_7_gram4_run0 := by decide +kernel

private theorem box12268_7_gram4_run : box12268_7_gram3_left.bind (run row12268Orientation.signs 25 0x106361b2b192b9826082b142b1326032213042b932b863b792b6b4a64296928682b5b685b285617365b863b792b682b6b386) = box12268_7_gram4_run0 :=
  box12268_7_gram4_run0_eq

def box12268_7_gram4 : Tree 12 := .close 25 0x106361b2b192b9826082b142b1326032213042b932b863b792b6b4a64296928682b5b685b285617365b863b792b682b6b386
private theorem box12268_7_gram4_checked : box12268_7_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram4_run (by decide +kernel)

private def box12268_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram3_right.bind (run row12268Orientation.signs 3 0x63b7b68565b8))).map Grid.toRows)
private def box12268_7_gram5_run0 : Option (Grid 12) := box12268_7_gram5_run0Rows.map Grid.ofRows
private theorem box12268_7_gram5_run0_eq : (box12268_7_gram3_right.bind (run row12268Orientation.signs 3 0x63b7b68565b8)) = box12268_7_gram5_run0 := by decide +kernel

private theorem box12268_7_gram5_run : box12268_7_gram3_right.bind (run row12268Orientation.signs 3 0x63b7b68565b8) = box12268_7_gram5_run0 :=
  box12268_7_gram5_run0_eq

private def box12268_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram5_run0 0 0 6 11 (-151048215218191) false).map Grid.toRows)
private def box12268_7_gram5_left : Option (Grid 12) := box12268_7_gram5_leftRows.map Grid.ofRows
private theorem box12268_7_gram5_left_eq : splitChild? row12268Orientation.signs box12268_7_gram5_run0 0 0 6 11 (-151048215218191) false = box12268_7_gram5_left := by decide +kernel

private def box12268_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram5_run0 0 0 6 11 (-151048215218191) true).map Grid.toRows)
private def box12268_7_gram5_right : Option (Grid 12) := box12268_7_gram5_rightRows.map Grid.ofRows
private theorem box12268_7_gram5_right_eq : splitChild? row12268Orientation.signs box12268_7_gram5_run0 0 0 6 11 (-151048215218191) true = box12268_7_gram5_right := by decide +kernel

private def box12268_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12268_7_gram6_run0 : Option (Grid 12) := box12268_7_gram6_run0Rows.map Grid.ofRows
private theorem box12268_7_gram6_run0_eq : (box12268_7_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6)) = box12268_7_gram6_run0 := by decide +kernel

private theorem box12268_7_gram6_run : box12268_7_gram5_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6) = box12268_7_gram6_run0 :=
  box12268_7_gram6_run0_eq

def box12268_7_gram6 : Tree 12 := .close 3 0x82b5b28582b6
private theorem box12268_7_gram6_checked : box12268_7_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram6_run (by decide +kernel)

private def box12268_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6))).map Grid.toRows)
private def box12268_7_gram7_run0 : Option (Grid 12) := box12268_7_gram7_run0Rows.map Grid.ofRows
private theorem box12268_7_gram7_run0_eq : (box12268_7_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6)) = box12268_7_gram7_run0 := by decide +kernel

private theorem box12268_7_gram7_run : box12268_7_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6) = box12268_7_gram7_run0 :=
  box12268_7_gram7_run0_eq

private def box12268_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram7_run0 0 0 6 8 (-44346197587930) false).map Grid.toRows)
private def box12268_7_gram7_left : Option (Grid 12) := box12268_7_gram7_leftRows.map Grid.ofRows
private theorem box12268_7_gram7_left_eq : splitChild? row12268Orientation.signs box12268_7_gram7_run0 0 0 6 8 (-44346197587930) false = box12268_7_gram7_left := by decide +kernel

private def box12268_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram7_run0 0 0 6 8 (-44346197587930) true).map Grid.toRows)
private def box12268_7_gram7_right : Option (Grid 12) := box12268_7_gram7_rightRows.map Grid.ofRows
private theorem box12268_7_gram7_right_eq : splitChild? row12268Orientation.signs box12268_7_gram7_run0 0 0 6 8 (-44346197587930) true = box12268_7_gram7_right := by decide +kernel

private def box12268_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram7_left.bind (run row12268Orientation.signs 22 0x71a661a4a194a9b291b2b1a2a1323241213043a64296a386a2869286328682b5b285b173617363b782b6b386))).map Grid.toRows)
private def box12268_7_gram8_run0 : Option (Grid 12) := box12268_7_gram8_run0Rows.map Grid.ofRows
private theorem box12268_7_gram8_run0_eq : (box12268_7_gram7_left.bind (run row12268Orientation.signs 22 0x71a661a4a194a9b291b2b1a2a1323241213043a64296a386a2869286328682b5b285b173617363b782b6b386)) = box12268_7_gram8_run0 := by decide +kernel

private theorem box12268_7_gram8_run : box12268_7_gram7_left.bind (run row12268Orientation.signs 22 0x71a661a4a194a9b291b2b1a2a1323241213043a64296a386a2869286328682b5b285b173617363b782b6b386) = box12268_7_gram8_run0 :=
  box12268_7_gram8_run0_eq

def box12268_7_gram8 : Tree 12 := .close 22 0x71a661a4a194a9b291b2b1a2a1323241213043a64296a386a2869286328682b5b285b173617363b782b6b386
private theorem box12268_7_gram8_checked : box12268_7_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram8_run (by decide +kernel)

private theorem box12268_7_gram9_run : box12268_7_gram7_right.bind (run row12268Orientation.signs 0 0x0) = box12268_7_gram7_right :=
  run_from_zero row12268Orientation.signs 0 box12268_7_gram7_right

private def box12268_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram7_right 0 0 6 11 (-132496600575785) false).map Grid.toRows)
private def box12268_7_gram9_left : Option (Grid 12) := box12268_7_gram9_leftRows.map Grid.ofRows
private theorem box12268_7_gram9_left_eq : splitChild? row12268Orientation.signs box12268_7_gram7_right 0 0 6 11 (-132496600575785) false = box12268_7_gram9_left := by decide +kernel

private def box12268_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram7_right 0 0 6 11 (-132496600575785) true).map Grid.toRows)
private def box12268_7_gram9_right : Option (Grid 12) := box12268_7_gram9_rightRows.map Grid.ofRows
private theorem box12268_7_gram9_right_eq : splitChild? row12268Orientation.signs box12268_7_gram7_right 0 0 6 11 (-132496600575785) true = box12268_7_gram9_right := by decide +kernel

private def box12268_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram9_left.bind (run row12268Orientation.signs 14 0x86323241213043a64296a386328682b5b28564ba64b963b782b6b386))).map Grid.toRows)
private def box12268_7_gram10_run0 : Option (Grid 12) := box12268_7_gram10_run0Rows.map Grid.ofRows
private theorem box12268_7_gram10_run0_eq : (box12268_7_gram9_left.bind (run row12268Orientation.signs 14 0x86323241213043a64296a386328682b5b28564ba64b963b782b6b386)) = box12268_7_gram10_run0 := by decide +kernel

private theorem box12268_7_gram10_run : box12268_7_gram9_left.bind (run row12268Orientation.signs 14 0x86323241213043a64296a386328682b5b28564ba64b963b782b6b386) = box12268_7_gram10_run0 :=
  box12268_7_gram10_run0_eq

def box12268_7_gram10 : Tree 12 := .close 14 0x86323241213043a64296a386328682b5b28564ba64b963b782b6b386
private theorem box12268_7_gram10_checked : box12268_7_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram10_run (by decide +kernel)

private def box12268_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram9_right.bind (run row12268Orientation.signs 15 0x403143104031437554ba549774a6a586958665b853b8a8b6a7b692b6b386))).map Grid.toRows)
private def box12268_7_gram11_run0 : Option (Grid 12) := box12268_7_gram11_run0Rows.map Grid.ofRows
private theorem box12268_7_gram11_run0_eq : (box12268_7_gram9_right.bind (run row12268Orientation.signs 15 0x403143104031437554ba549774a6a586958665b853b8a8b6a7b692b6b386)) = box12268_7_gram11_run0 := by decide +kernel

private theorem box12268_7_gram11_run : box12268_7_gram9_right.bind (run row12268Orientation.signs 15 0x403143104031437554ba549774a6a586958665b853b8a8b6a7b692b6b386) = box12268_7_gram11_run0 :=
  box12268_7_gram11_run0_eq

private def box12268_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram11_run0 0 0 6 8 (-32746399530355) false).map Grid.toRows)
private def box12268_7_gram11_left : Option (Grid 12) := box12268_7_gram11_leftRows.map Grid.ofRows
private theorem box12268_7_gram11_left_eq : splitChild? row12268Orientation.signs box12268_7_gram11_run0 0 0 6 8 (-32746399530355) false = box12268_7_gram11_left := by decide +kernel

private def box12268_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_7_gram11_run0 0 0 6 8 (-32746399530355) true).map Grid.toRows)
private def box12268_7_gram11_right : Option (Grid 12) := box12268_7_gram11_rightRows.map Grid.ofRows
private theorem box12268_7_gram11_right_eq : splitChild? row12268Orientation.signs box12268_7_gram11_run0 0 0 6 8 (-32746399530355) true = box12268_7_gram11_right := by decide +kernel

private def box12268_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram11_left.bind (run row12268Orientation.signs 32 0xa15454a354735463a5b2a1325132a34132412130432032105497a197519742969286328682b5b28591a47453a9b2a132403121305120431075b853b8a3b743a6a5869586b386a386a2869286328682b5b2854375507370634031431065b853b863b7a8b687b682b687a6a986b38640314310))).map Grid.toRows)
private def box12268_7_gram12_run0 : Option (Grid 12) := box12268_7_gram12_run0Rows.map Grid.ofRows
private theorem box12268_7_gram12_run0_eq : (box12268_7_gram11_left.bind (run row12268Orientation.signs 32 0xa15454a354735463a5b2a1325132a34132412130432032105497a197519742969286328682b5b28591a47453a9b2a132403121305120431075b853b8a3b743a6a5869586b386a386a2869286328682b5b2854375507370634031431065b853b863b7a8b687b682b687a6a986b38640314310)) = box12268_7_gram12_run0 := by decide +kernel

private def box12268_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram12_run0.bind (run row12268Orientation.signs 25 0xa15454a354735463a5b2a1325132a34132412130432032105497a197519742969286328682b5b28591a47453a9b2a1324031))).map Grid.toRows)
private def box12268_7_gram12_run32 : Option (Grid 12) := box12268_7_gram12_run32Rows.map Grid.ofRows
private theorem box12268_7_gram12_run32_eq : (box12268_7_gram12_run0.bind (run row12268Orientation.signs 25 0xa15454a354735463a5b2a1325132a34132412130432032105497a197519742969286328682b5b28591a47453a9b2a1324031)) = box12268_7_gram12_run32 := by decide +kernel

private theorem box12268_7_gram12_run : box12268_7_gram11_left.bind (run row12268Orientation.signs 57 0xa15454a354735463a5b2a1325132a34132412130432032105497a197519742969286328682b5b28591a47453a9b2a132403121305120431075b853b8a3b743a6a5869586b386a386a2869286328682b5b2854375507370634031431065b853b863b7a8b687b682b687a6a986b38640314310) = box12268_7_gram12_run32 :=
  run_from_eq row12268Orientation.signs 32 25 0xa15454a354735463a5b2a1325132a34132412130432032105497a197519742969286328682b5b28591a47453a9b2a132403121305120431075b853b8a3b743a6a5869586b386a386a2869286328682b5b2854375507370634031431065b853b863b7a8b687b682b687a6a986b38640314310 box12268_7_gram12_run0_eq (box12268_7_gram12_run32_eq)

def box12268_7_gram12 : Tree 12 := .close 57 0xa15454a354735463a5b2a1325132a34132412130432032105497a197519742969286328682b5b28591a47453a9b2a132403121305120431075b853b8a3b743a6a5869586b386a386a2869286328682b5b2854375507370634031431065b853b863b7a8b687b682b687a6a986b38640314310
private theorem box12268_7_gram12_checked : box12268_7_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram12_run (by decide +kernel)

private def box12268_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram11_right.bind (run row12268Orientation.signs 32 0xa042a0414231403121304310321021b943b7b4a7b197a197b4a674a64296a974917474536453403143104031431075b863b7549787a6a9869586b38653864375b17374534031431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310))).map Grid.toRows)
private def box12268_7_gram13_run0 : Option (Grid 12) := box12268_7_gram13_run0Rows.map Grid.ofRows
private theorem box12268_7_gram13_run0_eq : (box12268_7_gram11_right.bind (run row12268Orientation.signs 32 0xa042a0414231403121304310321021b943b7b4a7b197a197b4a674a64296a974917474536453403143104031431075b863b7549787a6a9869586b38653864375b17374534031431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310)) = box12268_7_gram13_run0 := by decide +kernel

private def box12268_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram13_run0.bind (run row12268Orientation.signs 18 0xa042a0414231403121304310321021b943b7b4a7b197a197b4a674a64296a97491747453))).map Grid.toRows)
private def box12268_7_gram13_run32 : Option (Grid 12) := box12268_7_gram13_run32Rows.map Grid.ofRows
private theorem box12268_7_gram13_run32_eq : (box12268_7_gram13_run0.bind (run row12268Orientation.signs 18 0xa042a0414231403121304310321021b943b7b4a7b197a197b4a674a64296a97491747453)) = box12268_7_gram13_run32 := by decide +kernel

private theorem box12268_7_gram13_run : box12268_7_gram11_right.bind (run row12268Orientation.signs 50 0xa042a0414231403121304310321021b943b7b4a7b197a197b4a674a64296a974917474536453403143104031431075b863b7549787a6a9869586b38653864375b17374534031431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310) = box12268_7_gram13_run32 :=
  run_from_eq row12268Orientation.signs 32 18 0xa042a0414231403121304310321021b943b7b4a7b197a197b4a674a64296a974917474536453403143104031431075b863b7549787a6a9869586b38653864375b17374534031431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310 box12268_7_gram13_run0_eq (box12268_7_gram13_run32_eq)

def box12268_7_gram13 : Tree 12 := .close 50 0xa042a0414231403121304310321021b943b7b4a7b197a197b4a674a64296a974917474536453403143104031431075b863b7549787a6a9869586b38653864375b17374534031431054ba75b865b853b863b75497a8b687b687a6a5869586b38640314310
private theorem box12268_7_gram13_checked : box12268_7_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box12268_7_gram13_run (by decide +kernel)

def box12268_7_gram11 : Tree 12 := .split 15 0x403143104031437554ba549774a6a586958665b853b8a8b6a7b692b6b386 6 8 (-32746399530355) box12268_7_gram12 box12268_7_gram13
private theorem box12268_7_gram11_checked : box12268_7_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram11_run box12268_7_gram11_left_eq box12268_7_gram11_right_eq box12268_7_gram12_checked box12268_7_gram13_checked

def box12268_7_gram9 : Tree 12 := .split 0 0x0 6 11 (-132496600575785) box12268_7_gram10 box12268_7_gram11
private theorem box12268_7_gram9_checked : box12268_7_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram9_run box12268_7_gram9_left_eq box12268_7_gram9_right_eq box12268_7_gram10_checked box12268_7_gram11_checked

def box12268_7_gram7 : Tree 12 := .split 3 0xa3b7a7b692b6 6 8 (-44346197587930) box12268_7_gram8 box12268_7_gram9
private theorem box12268_7_gram7_checked : box12268_7_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram7_run box12268_7_gram7_left_eq box12268_7_gram7_right_eq box12268_7_gram8_checked box12268_7_gram9_checked

def box12268_7_gram5 : Tree 12 := .split 3 0x63b7b68565b8 6 11 (-151048215218191) box12268_7_gram6 box12268_7_gram7
private theorem box12268_7_gram5_checked : box12268_7_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram5_run box12268_7_gram5_left_eq box12268_7_gram5_right_eq box12268_7_gram6_checked box12268_7_gram7_checked

def box12268_7_gram3 : Tree 12 := .split 8 0x82b5b28582b5b28564ba64b982b6b386 6 8 (-67545793703079) box12268_7_gram4 box12268_7_gram5
theorem box12268_7_gram3_checked : box12268_7_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_7_gram3_run box12268_7_gram3_left_eq box12268_7_gram3_right_eq box12268_7_gram4_checked box12268_7_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

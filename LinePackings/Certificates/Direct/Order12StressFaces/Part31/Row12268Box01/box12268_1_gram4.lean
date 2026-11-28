module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box01.Bounds

/-! # Gram checks for row 12268 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_1_gram4_run : box12268_1_gram0_right.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram0_right :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram0_right

private def box12268_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram0_right 0 0 6 11 (-109603744591010) false).map Grid.toRows)
private def box12268_1_gram4_left : Option (Grid 12) := box12268_1_gram4_leftRows.map Grid.ofRows
private theorem box12268_1_gram4_left_eq : splitChild? row12268Orientation.signs box12268_1_gram0_right 0 0 6 11 (-109603744591010) false = box12268_1_gram4_left := by decide +kernel

private def box12268_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram0_right 0 0 6 11 (-109603744591010) true).map Grid.toRows)
private def box12268_1_gram4_right : Option (Grid 12) := box12268_1_gram4_rightRows.map Grid.ofRows
private theorem box12268_1_gram4_right_eq : splitChild? row12268Orientation.signs box12268_1_gram0_right 0 0 6 11 (-109603744591010) true = box12268_1_gram4_right := by decide +kernel

private def box12268_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram4_left.bind (run row12268Orientation.signs 2 0x64ba64b9))).map Grid.toRows)
private def box12268_1_gram5_run0 : Option (Grid 12) := box12268_1_gram5_run0Rows.map Grid.ofRows
private theorem box12268_1_gram5_run0_eq : (box12268_1_gram4_left.bind (run row12268Orientation.signs 2 0x64ba64b9)) = box12268_1_gram5_run0 := by decide +kernel

private theorem box12268_1_gram5_run : box12268_1_gram4_left.bind (run row12268Orientation.signs 2 0x64ba64b9) = box12268_1_gram5_run0 :=
  box12268_1_gram5_run0_eq

private def box12268_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram5_run0 0 0 6 8 (-62142239410325) false).map Grid.toRows)
private def box12268_1_gram5_left : Option (Grid 12) := box12268_1_gram5_leftRows.map Grid.ofRows
private theorem box12268_1_gram5_left_eq : splitChild? row12268Orientation.signs box12268_1_gram5_run0 0 0 6 8 (-62142239410325) false = box12268_1_gram5_left := by decide +kernel

private def box12268_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram5_run0 0 0 6 8 (-62142239410325) true).map Grid.toRows)
private def box12268_1_gram5_right : Option (Grid 12) := box12268_1_gram5_rightRows.map Grid.ofRows
private theorem box12268_1_gram5_right_eq : splitChild? row12268Orientation.signs box12268_1_gram5_run0 0 0 6 8 (-62142239410325) true = box12268_1_gram5_right := by decide +kernel

private def box12268_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram5_left.bind (run row12268Orientation.signs 28 0x21a7a7b671a661a4a194a753a9b2a5b291b2b682213072b932b892b69286a37682b5b685b285b183b173617365b863b782b6b386a386b685))).map Grid.toRows)
private def box12268_1_gram6_run0 : Option (Grid 12) := box12268_1_gram6_run0Rows.map Grid.ofRows
private theorem box12268_1_gram6_run0_eq : (box12268_1_gram5_left.bind (run row12268Orientation.signs 28 0x21a7a7b671a661a4a194a753a9b2a5b291b2b682213072b932b892b69286a37682b5b685b285b183b173617365b863b782b6b386a386b685)) = box12268_1_gram6_run0 := by decide +kernel

private theorem box12268_1_gram6_run : box12268_1_gram5_left.bind (run row12268Orientation.signs 28 0x21a7a7b671a661a4a194a753a9b2a5b291b2b682213072b932b892b69286a37682b5b685b285b183b173617365b863b782b6b386a386b685) = box12268_1_gram6_run0 :=
  box12268_1_gram6_run0_eq

def box12268_1_gram6 : Tree 12 := .close 28 0x21a7a7b671a661a4a194a753a9b2a5b291b2b682213072b932b892b69286a37682b5b685b285b183b173617365b863b782b6b386a386b685
private theorem box12268_1_gram6_checked : box12268_1_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram6_run (by decide +kernel)

private theorem box12268_1_gram7_run : box12268_1_gram5_right.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram5_right :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram5_right

private def box12268_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram5_right 0 0 6 11 (-155256318930102) false).map Grid.toRows)
private def box12268_1_gram7_left : Option (Grid 12) := box12268_1_gram7_leftRows.map Grid.ofRows
private theorem box12268_1_gram7_left_eq : splitChild? row12268Orientation.signs box12268_1_gram5_right 0 0 6 11 (-155256318930102) false = box12268_1_gram7_left := by decide +kernel

private def box12268_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram5_right 0 0 6 11 (-155256318930102) true).map Grid.toRows)
private def box12268_1_gram7_right : Option (Grid 12) := box12268_1_gram7_rightRows.map Grid.ofRows
private theorem box12268_1_gram7_right_eq : splitChild? row12268Orientation.signs box12268_1_gram5_right 0 0 6 11 (-155256318930102) true = box12268_1_gram7_right := by decide +kernel

private def box12268_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram7_left.bind (run row12268Orientation.signs 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386))).map Grid.toRows)
private def box12268_1_gram8_run0 : Option (Grid 12) := box12268_1_gram8_run0Rows.map Grid.ofRows
private theorem box12268_1_gram8_run0_eq : (box12268_1_gram7_left.bind (run row12268Orientation.signs 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386)) = box12268_1_gram8_run0 := by decide +kernel

private theorem box12268_1_gram8_run : box12268_1_gram7_left.bind (run row12268Orientation.signs 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386) = box12268_1_gram8_run0 :=
  box12268_1_gram8_run0_eq

def box12268_1_gram8 : Tree 12 := .close 18 0x3241213042b932b843b6b4a6b37682b5b685b28564ba64b965b863b792b682b6b4a6b386
private theorem box12268_1_gram8_checked : box12268_1_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram8_run (by decide +kernel)

private def box12268_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram7_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6))).map Grid.toRows)
private def box12268_1_gram9_run0 : Option (Grid 12) := box12268_1_gram9_run0Rows.map Grid.ofRows
private theorem box12268_1_gram9_run0_eq : (box12268_1_gram7_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6)) = box12268_1_gram9_run0 := by decide +kernel

private theorem box12268_1_gram9_run : box12268_1_gram7_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6) = box12268_1_gram9_run0 :=
  box12268_1_gram9_run0_eq

private def box12268_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram9_run0 0 0 6 8 (-38411486819983) false).map Grid.toRows)
private def box12268_1_gram9_left : Option (Grid 12) := box12268_1_gram9_leftRows.map Grid.ofRows
private theorem box12268_1_gram9_left_eq : splitChild? row12268Orientation.signs box12268_1_gram9_run0 0 0 6 8 (-38411486819983) false = box12268_1_gram9_left := by decide +kernel

private def box12268_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram9_run0 0 0 6 8 (-38411486819983) true).map Grid.toRows)
private def box12268_1_gram9_right : Option (Grid 12) := box12268_1_gram9_rightRows.map Grid.ofRows
private theorem box12268_1_gram9_right_eq : splitChild? row12268Orientation.signs box12268_1_gram9_run0 0 0 6 8 (-38411486819983) true = box12268_1_gram9_right := by decide +kernel

private def box12268_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram9_left.bind (run row12268Orientation.signs 32 0x9271726197212130321061bab197219692863286b186a17682b5b28591a4a1946194a9b291b2b192a1326132729192712130321072b9b1979286328682b5b285b1a491a4a9b2a132213032109286328682b5b2852130a386328682b5b285617363b782b6b386))).map Grid.toRows)
private def box12268_1_gram10_run0 : Option (Grid 12) := box12268_1_gram10_run0Rows.map Grid.ofRows
private theorem box12268_1_gram10_run0_eq : (box12268_1_gram9_left.bind (run row12268Orientation.signs 32 0x9271726197212130321061bab197219692863286b186a17682b5b28591a4a1946194a9b291b2b192a1326132729192712130321072b9b1979286328682b5b285b1a491a4a9b2a132213032109286328682b5b2852130a386328682b5b285617363b782b6b386)) = box12268_1_gram10_run0 := by decide +kernel

private def box12268_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram10_run0.bind (run row12268Orientation.signs 19 0x9271726197212130321061bab197219692863286b186a17682b5b28591a4a1946194a9b291b2))).map Grid.toRows)
private def box12268_1_gram10_run32 : Option (Grid 12) := box12268_1_gram10_run32Rows.map Grid.ofRows
private theorem box12268_1_gram10_run32_eq : (box12268_1_gram10_run0.bind (run row12268Orientation.signs 19 0x9271726197212130321061bab197219692863286b186a17682b5b28591a4a1946194a9b291b2)) = box12268_1_gram10_run32 := by decide +kernel

private theorem box12268_1_gram10_run : box12268_1_gram9_left.bind (run row12268Orientation.signs 51 0x9271726197212130321061bab197219692863286b186a17682b5b28591a4a1946194a9b291b2b192a1326132729192712130321072b9b1979286328682b5b285b1a491a4a9b2a132213032109286328682b5b2852130a386328682b5b285617363b782b6b386) = box12268_1_gram10_run32 :=
  run_from_eq row12268Orientation.signs 32 19 0x9271726197212130321061bab197219692863286b186a17682b5b28591a4a1946194a9b291b2b192a1326132729192712130321072b9b1979286328682b5b285b1a491a4a9b2a132213032109286328682b5b2852130a386328682b5b285617363b782b6b386 box12268_1_gram10_run0_eq (box12268_1_gram10_run32_eq)

def box12268_1_gram10 : Tree 12 := .close 51 0x9271726197212130321061bab197219692863286b186a17682b5b28591a4a1946194a9b291b2b192a1326132729192712130321072b9b1979286328682b5b285b1a491a4a9b2a132213032109286328682b5b2852130a386328682b5b285617363b782b6b386
private theorem box12268_1_gram10_checked : box12268_1_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram10_run (by decide +kernel)

private def box12268_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram9_right.bind (run row12268Orientation.signs 1 0xb286))).map Grid.toRows)
private def box12268_1_gram11_run0 : Option (Grid 12) := box12268_1_gram11_run0Rows.map Grid.ofRows
private theorem box12268_1_gram11_run0_eq : (box12268_1_gram9_right.bind (run row12268Orientation.signs 1 0xb286)) = box12268_1_gram11_run0 := by decide +kernel

private theorem box12268_1_gram11_run : box12268_1_gram9_right.bind (run row12268Orientation.signs 1 0xb286) = box12268_1_gram11_run0 :=
  box12268_1_gram11_run0_eq

private def box12268_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram11_run0 0 0 6 11 (-132430031760556) false).map Grid.toRows)
private def box12268_1_gram11_left : Option (Grid 12) := box12268_1_gram11_leftRows.map Grid.ofRows
private theorem box12268_1_gram11_left_eq : splitChild? row12268Orientation.signs box12268_1_gram11_run0 0 0 6 11 (-132430031760556) false = box12268_1_gram11_left := by decide +kernel

private def box12268_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram11_run0 0 0 6 11 (-132430031760556) true).map Grid.toRows)
private def box12268_1_gram11_right : Option (Grid 12) := box12268_1_gram11_rightRows.map Grid.ofRows
private theorem box12268_1_gram11_right_eq : splitChild? row12268Orientation.signs box12268_1_gram11_run0 0 0 6 11 (-132430031760556) true = box12268_1_gram11_right := by decide +kernel

private def box12268_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram11_left.bind (run row12268Orientation.signs 32 0x432142a021304310321043a621963286a086a07682b5b285437591a461a4a9b26082a142a13260323241403121305498549743b6b4a674a6849642969586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5))).map Grid.toRows)
private def box12268_1_gram12_run0 : Option (Grid 12) := box12268_1_gram12_run0Rows.map Grid.ofRows
private theorem box12268_1_gram12_run0_eq : (box12268_1_gram11_left.bind (run row12268Orientation.signs 32 0x432142a021304310321043a621963286a086a07682b5b285437591a461a4a9b26082a142a13260323241403121305498549743b6b4a674a6849642969586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5)) = box12268_1_gram12_run0 := by decide +kernel

private def box12268_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram12_run0.bind (run row12268Orientation.signs 17 0x432142a021304310321043a621963286a086a07682b5b285437591a461a4a9b26082))).map Grid.toRows)
private def box12268_1_gram12_run32 : Option (Grid 12) := box12268_1_gram12_run32Rows.map Grid.ofRows
private theorem box12268_1_gram12_run32_eq : (box12268_1_gram12_run0.bind (run row12268Orientation.signs 17 0x432142a021304310321043a621963286a086a07682b5b285437591a461a4a9b26082)) = box12268_1_gram12_run32 := by decide +kernel

private theorem box12268_1_gram12_run : box12268_1_gram11_left.bind (run row12268Orientation.signs 49 0x432142a021304310321043a621963286a086a07682b5b285437591a461a4a9b26082a142a13260323241403121305498549743b6b4a674a6849642969586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5) = box12268_1_gram12_run32 :=
  run_from_eq row12268Orientation.signs 32 17 0x432142a021304310321043a621963286a086a07682b5b285437591a461a4a9b26082a142a13260323241403121305498549743b6b4a674a6849642969586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5 box12268_1_gram12_run0_eq (box12268_1_gram12_run32_eq)

def box12268_1_gram12 : Tree 12 := .close 49 0x432142a021304310321043a621963286a086a07682b5b285437591a461a4a9b26082a142a13260323241403121305498549743b6b4a674a6849642969586b386a3865386a2863286b37682b5b285617364ba64b965b863b7a7b692b682b6b38682b5
private theorem box12268_1_gram12_checked : box12268_1_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram12_run (by decide +kernel)

private def box12268_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram11_right.bind (run row12268Orientation.signs 4 0x74a665b8a8b6a7b6))).map Grid.toRows)
private def box12268_1_gram13_run0 : Option (Grid 12) := box12268_1_gram13_run0Rows.map Grid.ofRows
private theorem box12268_1_gram13_run0_eq : (box12268_1_gram11_right.bind (run row12268Orientation.signs 4 0x74a665b8a8b6a7b6)) = box12268_1_gram13_run0 := by decide +kernel

private theorem box12268_1_gram13_run : box12268_1_gram11_right.bind (run row12268Orientation.signs 4 0x74a665b8a8b6a7b6) = box12268_1_gram13_run0 :=
  box12268_1_gram13_run0_eq

private def box12268_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram13_run0 0 0 6 8 (-26546110524812) false).map Grid.toRows)
private def box12268_1_gram13_left : Option (Grid 12) := box12268_1_gram13_leftRows.map Grid.ofRows
private theorem box12268_1_gram13_left_eq : splitChild? row12268Orientation.signs box12268_1_gram13_run0 0 0 6 8 (-26546110524812) false = box12268_1_gram13_left := by decide +kernel

private def box12268_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram13_run0 0 0 6 8 (-26546110524812) true).map Grid.toRows)
private def box12268_1_gram13_right : Option (Grid 12) := box12268_1_gram13_rightRows.map Grid.ofRows
private theorem box12268_1_gram13_right_eq : splitChild? row12268Orientation.signs box12268_1_gram13_run0 0 0 6 8 (-26546110524812) true = box12268_1_gram13_right := by decide +kernel

private def box12268_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram13_left.bind (run row12268Orientation.signs 32 0xa17661a47183618381a2a142a13242a064806130213032103286a086a076608260524031213063b784a64296b386a386a2869286328650864375826554ba75b865b863b75497a8b687b687a6a5869586b386))).map Grid.toRows)
private def box12268_1_gram14_run0 : Option (Grid 12) := box12268_1_gram14_run0Rows.map Grid.ofRows
private theorem box12268_1_gram14_run0_eq : (box12268_1_gram13_left.bind (run row12268Orientation.signs 32 0xa17661a47183618381a2a142a13242a064806130213032103286a086a076608260524031213063b784a64296b386a386a2869286328650864375826554ba75b865b863b75497a8b687b687a6a5869586b386)) = box12268_1_gram14_run0 := by decide +kernel

private def box12268_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram14_run0.bind (run row12268Orientation.signs 9 0xa17661a47183618381a2a142a13242a06480))).map Grid.toRows)
private def box12268_1_gram14_run32 : Option (Grid 12) := box12268_1_gram14_run32Rows.map Grid.ofRows
private theorem box12268_1_gram14_run32_eq : (box12268_1_gram14_run0.bind (run row12268Orientation.signs 9 0xa17661a47183618381a2a142a13242a06480)) = box12268_1_gram14_run32 := by decide +kernel

private theorem box12268_1_gram14_run : box12268_1_gram13_left.bind (run row12268Orientation.signs 41 0xa17661a47183618381a2a142a13242a064806130213032103286a086a076608260524031213063b784a64296b386a386a2869286328650864375826554ba75b865b863b75497a8b687b687a6a5869586b386) = box12268_1_gram14_run32 :=
  run_from_eq row12268Orientation.signs 32 9 0xa17661a47183618381a2a142a13242a064806130213032103286a086a076608260524031213063b784a64296b386a386a2869286328650864375826554ba75b865b863b75497a8b687b687a6a5869586b386 box12268_1_gram14_run0_eq (box12268_1_gram14_run32_eq)

def box12268_1_gram14 : Tree 12 := .close 41 0xa17661a47183618381a2a142a13242a064806130213032103286a086a076608260524031213063b784a64296b386a386a2869286328650864375826554ba75b865b863b75497a8b687b687a6a5869586b386
private theorem box12268_1_gram14_checked : box12268_1_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram14_run (by decide +kernel)

private def box12268_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram13_right.bind (run row12268Orientation.signs 32 0x91747183745391b243a2b1a281a2a142a132a32142a02130431032103286b186a08691a461a481a26082a052a1324031213063b7a586b386a386b286a286328650864375826565b8549863b75497a8b687a684a6849642969586b386))).map Grid.toRows)
private def box12268_1_gram15_run0 : Option (Grid 12) := box12268_1_gram15_run0Rows.map Grid.ofRows
private theorem box12268_1_gram15_run0_eq : (box12268_1_gram13_right.bind (run row12268Orientation.signs 32 0x91747183745391b243a2b1a281a2a142a132a32142a02130431032103286b186a08691a461a481a26082a052a1324031213063b7a586b386a386b286a286328650864375826565b8549863b75497a8b687a684a6849642969586b386)) = box12268_1_gram15_run0 := by decide +kernel

private def box12268_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram15_run0.bind (run row12268Orientation.signs 14 0x91747183745391b243a2b1a281a2a142a132a32142a0213043103210))).map Grid.toRows)
private def box12268_1_gram15_run32 : Option (Grid 12) := box12268_1_gram15_run32Rows.map Grid.ofRows
private theorem box12268_1_gram15_run32_eq : (box12268_1_gram15_run0.bind (run row12268Orientation.signs 14 0x91747183745391b243a2b1a281a2a142a132a32142a0213043103210)) = box12268_1_gram15_run32 := by decide +kernel

private theorem box12268_1_gram15_run : box12268_1_gram13_right.bind (run row12268Orientation.signs 46 0x91747183745391b243a2b1a281a2a142a132a32142a02130431032103286b186a08691a461a481a26082a052a1324031213063b7a586b386a386b286a286328650864375826565b8549863b75497a8b687a684a6849642969586b386) = box12268_1_gram15_run32 :=
  run_from_eq row12268Orientation.signs 32 14 0x91747183745391b243a2b1a281a2a142a132a32142a02130431032103286b186a08691a461a481a26082a052a1324031213063b7a586b386a386b286a286328650864375826565b8549863b75497a8b687a684a6849642969586b386 box12268_1_gram15_run0_eq (box12268_1_gram15_run32_eq)

def box12268_1_gram15 : Tree 12 := .close 46 0x91747183745391b243a2b1a281a2a142a132a32142a02130431032103286b186a08691a461a481a26082a052a1324031213063b7a586b386a386b286a286328650864375826565b8549863b75497a8b687a684a6849642969586b386
private theorem box12268_1_gram15_checked : box12268_1_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram15_run (by decide +kernel)

def box12268_1_gram13 : Tree 12 := .split 4 0x74a665b8a8b6a7b6 6 8 (-26546110524812) box12268_1_gram14 box12268_1_gram15
private theorem box12268_1_gram13_checked : box12268_1_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram13_run box12268_1_gram13_left_eq box12268_1_gram13_right_eq box12268_1_gram14_checked box12268_1_gram15_checked

def box12268_1_gram11 : Tree 12 := .split 1 0xb286 6 11 (-132430031760556) box12268_1_gram12 box12268_1_gram13
private theorem box12268_1_gram11_checked : box12268_1_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram11_run box12268_1_gram11_left_eq box12268_1_gram11_right_eq box12268_1_gram12_checked box12268_1_gram13_checked

def box12268_1_gram9 : Tree 12 := .split 3 0xa3b7a7b692b6 6 8 (-38411486819983) box12268_1_gram10 box12268_1_gram11
private theorem box12268_1_gram9_checked : box12268_1_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram9_run box12268_1_gram9_left_eq box12268_1_gram9_right_eq box12268_1_gram10_checked box12268_1_gram11_checked

def box12268_1_gram7 : Tree 12 := .split 0 0x0 6 11 (-155256318930102) box12268_1_gram8 box12268_1_gram9
private theorem box12268_1_gram7_checked : box12268_1_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram7_run box12268_1_gram7_left_eq box12268_1_gram7_right_eq box12268_1_gram8_checked box12268_1_gram9_checked

def box12268_1_gram5 : Tree 12 := .split 2 0x64ba64b9 6 8 (-62142239410325) box12268_1_gram6 box12268_1_gram7
private theorem box12268_1_gram5_checked : box12268_1_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram5_run box12268_1_gram5_left_eq box12268_1_gram5_right_eq box12268_1_gram6_checked box12268_1_gram7_checked

private theorem box12268_1_gram16_run : box12268_1_gram4_right.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram4_right :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram4_right

private def box12268_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram4_right 0 0 6 8 (-62142239410325) false).map Grid.toRows)
private def box12268_1_gram16_left : Option (Grid 12) := box12268_1_gram16_leftRows.map Grid.ofRows
private theorem box12268_1_gram16_left_eq : splitChild? row12268Orientation.signs box12268_1_gram4_right 0 0 6 8 (-62142239410325) false = box12268_1_gram16_left := by decide +kernel

private def box12268_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram4_right 0 0 6 8 (-62142239410325) true).map Grid.toRows)
private def box12268_1_gram16_right : Option (Grid 12) := box12268_1_gram16_rightRows.map Grid.ofRows
private theorem box12268_1_gram16_right_eq : splitChild? row12268Orientation.signs box12268_1_gram4_right 0 0 6 8 (-62142239410325) true = box12268_1_gram16_right := by decide +kernel

private theorem box12268_1_gram17_run : box12268_1_gram16_left.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram16_left :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram16_left

private def box12268_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram16_left 0 0 6 11 (-62142239410325) false).map Grid.toRows)
private def box12268_1_gram17_left : Option (Grid 12) := box12268_1_gram17_leftRows.map Grid.ofRows
private theorem box12268_1_gram17_left_eq : splitChild? row12268Orientation.signs box12268_1_gram16_left 0 0 6 11 (-62142239410325) false = box12268_1_gram17_left := by decide +kernel

private def box12268_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram16_left 0 0 6 11 (-62142239410325) true).map Grid.toRows)
private def box12268_1_gram17_right : Option (Grid 12) := box12268_1_gram17_rightRows.map Grid.ofRows
private theorem box12268_1_gram17_right_eq : splitChild? row12268Orientation.signs box12268_1_gram16_left 0 0 6 11 (-62142239410325) true = box12268_1_gram17_right := by decide +kernel

private theorem box12268_1_gram18_run : box12268_1_gram17_left.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram17_left :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram17_left

private def box12268_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram17_left 0 0 6 8 (-85872992000668) false).map Grid.toRows)
private def box12268_1_gram18_left : Option (Grid 12) := box12268_1_gram18_leftRows.map Grid.ofRows
private theorem box12268_1_gram18_left_eq : splitChild? row12268Orientation.signs box12268_1_gram17_left 0 0 6 8 (-85872992000668) false = box12268_1_gram18_left := by decide +kernel

private def box12268_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram17_left 0 0 6 8 (-85872992000668) true).map Grid.toRows)
private def box12268_1_gram18_right : Option (Grid 12) := box12268_1_gram18_rightRows.map Grid.ofRows
private theorem box12268_1_gram18_right_eq : splitChild? row12268Orientation.signs box12268_1_gram17_left 0 0 6 8 (-85872992000668) true = box12268_1_gram18_right := by decide +kernel

private def box12268_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram18_left.bind (run row12268Orientation.signs 13 0x82b5b296928682b5b296928682b564a863b7b296b386a3869286))).map Grid.toRows)
private def box12268_1_gram19_run0 : Option (Grid 12) := box12268_1_gram19_run0Rows.map Grid.ofRows
private theorem box12268_1_gram19_run0_eq : (box12268_1_gram18_left.bind (run row12268Orientation.signs 13 0x82b5b296928682b5b296928682b564a863b7b296b386a3869286)) = box12268_1_gram19_run0 := by decide +kernel

private theorem box12268_1_gram19_run : box12268_1_gram18_left.bind (run row12268Orientation.signs 13 0x82b5b296928682b5b296928682b564a863b7b296b386a3869286) = box12268_1_gram19_run0 :=
  box12268_1_gram19_run0_eq

private def box12268_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram19_run0 0 0 6 11 (-85872992000668) false).map Grid.toRows)
private def box12268_1_gram19_left : Option (Grid 12) := box12268_1_gram19_leftRows.map Grid.ofRows
private theorem box12268_1_gram19_left_eq : splitChild? row12268Orientation.signs box12268_1_gram19_run0 0 0 6 11 (-85872992000668) false = box12268_1_gram19_left := by decide +kernel

private def box12268_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram19_run0 0 0 6 11 (-85872992000668) true).map Grid.toRows)
private def box12268_1_gram19_right : Option (Grid 12) := box12268_1_gram19_rightRows.map Grid.ofRows
private theorem box12268_1_gram19_right_eq : splitChild? row12268Orientation.signs box12268_1_gram19_run0 0 0 6 11 (-85872992000668) true = box12268_1_gram19_right := by decide +kernel

private def box12268_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram19_left.bind (run row12268Orientation.signs 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386))).map Grid.toRows)
private def box12268_1_gram20_run0 : Option (Grid 12) := box12268_1_gram20_run0Rows.map Grid.ofRows
private theorem box12268_1_gram20_run0_eq : (box12268_1_gram19_left.bind (run row12268Orientation.signs 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386)) = box12268_1_gram20_run0 := by decide +kernel

private theorem box12268_1_gram20_run : box12268_1_gram19_left.bind (run row12268Orientation.signs 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386) = box12268_1_gram20_run0 :=
  box12268_1_gram20_run0_eq

def box12268_1_gram20 : Tree 12 := .close 14 0x312032b8219772b697a67296a986928682b5b285a9b7a7b682b6b386
private theorem box12268_1_gram20_checked : box12268_1_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram20_run (by decide +kernel)

private def box12268_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram19_right.bind (run row12268Orientation.signs 32 0x916591a461a4a1946173517391b2956253626352b1526532a132213032105197219772969586928682b5b28591a482a36532a13221305120321021977296928682b5b28591a45073a9b682b5b285b1837083817365b8a9b7a3b7a7b687b682b672b6))).map Grid.toRows)
private def box12268_1_gram21_run0 : Option (Grid 12) := box12268_1_gram21_run0Rows.map Grid.ofRows
private theorem box12268_1_gram21_run0_eq : (box12268_1_gram19_right.bind (run row12268Orientation.signs 32 0x916591a461a4a1946173517391b2956253626352b1526532a132213032105197219772969586928682b5b28591a482a36532a13221305120321021977296928682b5b28591a45073a9b682b5b285b1837083817365b8a9b7a3b7a7b687b682b672b6)) = box12268_1_gram21_run0 := by decide +kernel

private def box12268_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram21_run0.bind (run row12268Orientation.signs 17 0x916591a461a4a1946173517391b2956253626352b1526532a1322130321051972197))).map Grid.toRows)
private def box12268_1_gram21_run32 : Option (Grid 12) := box12268_1_gram21_run32Rows.map Grid.ofRows
private theorem box12268_1_gram21_run32_eq : (box12268_1_gram21_run0.bind (run row12268Orientation.signs 17 0x916591a461a4a1946173517391b2956253626352b1526532a1322130321051972197)) = box12268_1_gram21_run32 := by decide +kernel

private theorem box12268_1_gram21_run : box12268_1_gram19_right.bind (run row12268Orientation.signs 49 0x916591a461a4a1946173517391b2956253626352b1526532a132213032105197219772969586928682b5b28591a482a36532a13221305120321021977296928682b5b28591a45073a9b682b5b285b1837083817365b8a9b7a3b7a7b687b682b672b6) = box12268_1_gram21_run32 :=
  run_from_eq row12268Orientation.signs 32 17 0x916591a461a4a1946173517391b2956253626352b1526532a132213032105197219772969586928682b5b28591a482a36532a13221305120321021977296928682b5b28591a45073a9b682b5b285b1837083817365b8a9b7a3b7a7b687b682b672b6 box12268_1_gram21_run0_eq (box12268_1_gram21_run32_eq)

def box12268_1_gram21 : Tree 12 := .close 49 0x916591a461a4a1946173517391b2956253626352b1526532a132213032105197219772969586928682b5b28591a482a36532a13221305120321021977296928682b5b28591a45073a9b682b5b285b1837083817365b8a9b7a3b7a7b687b682b672b6
private theorem box12268_1_gram21_checked : box12268_1_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram21_run (by decide +kernel)

def box12268_1_gram19 : Tree 12 := .split 13 0x82b5b296928682b5b296928682b564a863b7b296b386a3869286 6 11 (-85872992000668) box12268_1_gram20 box12268_1_gram21
private theorem box12268_1_gram19_checked : box12268_1_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram19_run box12268_1_gram19_left_eq box12268_1_gram19_right_eq box12268_1_gram20_checked box12268_1_gram21_checked

private theorem box12268_1_gram22_run : box12268_1_gram18_right.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram18_right :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram18_right

private def box12268_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram18_right 0 0 6 11 (-85872992000668) false).map Grid.toRows)
private def box12268_1_gram22_left : Option (Grid 12) := box12268_1_gram22_leftRows.map Grid.ofRows
private theorem box12268_1_gram22_left_eq : splitChild? row12268Orientation.signs box12268_1_gram18_right 0 0 6 11 (-85872992000668) false = box12268_1_gram22_left := by decide +kernel

private def box12268_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram18_right 0 0 6 11 (-85872992000668) true).map Grid.toRows)
private def box12268_1_gram22_right : Option (Grid 12) := box12268_1_gram22_rightRows.map Grid.ofRows
private theorem box12268_1_gram22_right_eq : splitChild? row12268Orientation.signs box12268_1_gram18_right 0 0 6 11 (-85872992000668) true = box12268_1_gram22_right := by decide +kernel

private def box12268_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram22_left.bind (run row12268Orientation.signs 22 0x82b5b296928682b5b296928682b5b29697a6a986928682b591a4a9b6b2969286a9b763b7a7b682b672b6b386))).map Grid.toRows)
private def box12268_1_gram23_run0 : Option (Grid 12) := box12268_1_gram23_run0Rows.map Grid.ofRows
private theorem box12268_1_gram23_run0_eq : (box12268_1_gram22_left.bind (run row12268Orientation.signs 22 0x82b5b296928682b5b296928682b5b29697a6a986928682b591a4a9b6b2969286a9b763b7a7b682b672b6b386)) = box12268_1_gram23_run0 := by decide +kernel

private theorem box12268_1_gram23_run : box12268_1_gram22_left.bind (run row12268Orientation.signs 22 0x82b5b296928682b5b296928682b5b29697a6a986928682b591a4a9b6b2969286a9b763b7a7b682b672b6b386) = box12268_1_gram23_run0 :=
  box12268_1_gram23_run0_eq

private def box12268_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram23_run0 0 0 6 8 (-74007615705497) false).map Grid.toRows)
private def box12268_1_gram23_left : Option (Grid 12) := box12268_1_gram23_leftRows.map Grid.ofRows
private theorem box12268_1_gram23_left_eq : splitChild? row12268Orientation.signs box12268_1_gram23_run0 0 0 6 8 (-74007615705497) false = box12268_1_gram23_left := by decide +kernel

private def box12268_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram23_run0 0 0 6 8 (-74007615705497) true).map Grid.toRows)
private def box12268_1_gram23_right : Option (Grid 12) := box12268_1_gram23_rightRows.map Grid.ofRows
private theorem box12268_1_gram23_right_eq : splitChild? row12268Orientation.signs box12268_1_gram23_run0 0 0 6 8 (-74007615705497) true = box12268_1_gram23_right := by decide +kernel

private def box12268_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram23_left.bind (run row12268Orientation.signs 18 0xa19491b2b1a2b132a13221303210a3b7219797a6b2967296b986a986b386a38692863286))).map Grid.toRows)
private def box12268_1_gram24_run0 : Option (Grid 12) := box12268_1_gram24_run0Rows.map Grid.ofRows
private theorem box12268_1_gram24_run0_eq : (box12268_1_gram23_left.bind (run row12268Orientation.signs 18 0xa19491b2b1a2b132a13221303210a3b7219797a6b2967296b986a986b386a38692863286)) = box12268_1_gram24_run0 := by decide +kernel

private theorem box12268_1_gram24_run : box12268_1_gram23_left.bind (run row12268Orientation.signs 18 0xa19491b2b1a2b132a13221303210a3b7219797a6b2967296b986a986b386a38692863286) = box12268_1_gram24_run0 :=
  box12268_1_gram24_run0_eq

def box12268_1_gram24 : Tree 12 := .close 18 0xa19491b2b1a2b132a13221303210a3b7219797a6b2967296b986a986b386a38692863286
private theorem box12268_1_gram24_checked : box12268_1_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram24_run (by decide +kernel)

private def box12268_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram23_right.bind (run row12268Orientation.signs 21 0x321021b9b197b18691a461a4a19491b2b1a2a132213064b964a9a3b7b197b986a986b386a38692863286))).map Grid.toRows)
private def box12268_1_gram25_run0 : Option (Grid 12) := box12268_1_gram25_run0Rows.map Grid.ofRows
private theorem box12268_1_gram25_run0_eq : (box12268_1_gram23_right.bind (run row12268Orientation.signs 21 0x321021b9b197b18691a461a4a19491b2b1a2a132213064b964a9a3b7b197b986a986b386a38692863286)) = box12268_1_gram25_run0 := by decide +kernel

private theorem box12268_1_gram25_run : box12268_1_gram23_right.bind (run row12268Orientation.signs 21 0x321021b9b197b18691a461a4a19491b2b1a2a132213064b964a9a3b7b197b986a986b386a38692863286) = box12268_1_gram25_run0 :=
  box12268_1_gram25_run0_eq

def box12268_1_gram25 : Tree 12 := .close 21 0x321021b9b197b18691a461a4a19491b2b1a2a132213064b964a9a3b7b197b986a986b386a38692863286
private theorem box12268_1_gram25_checked : box12268_1_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram25_run (by decide +kernel)

def box12268_1_gram23 : Tree 12 := .split 22 0x82b5b296928682b5b296928682b5b29697a6a986928682b591a4a9b6b2969286a9b763b7a7b682b672b6b386 6 8 (-74007615705497) box12268_1_gram24 box12268_1_gram25
private theorem box12268_1_gram23_checked : box12268_1_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram23_run box12268_1_gram23_left_eq box12268_1_gram23_right_eq box12268_1_gram24_checked box12268_1_gram25_checked

private def box12268_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram22_right.bind (run row12268Orientation.signs 7 0x91a4a98665b8a9b7a3b7a8b6a7b6))).map Grid.toRows)
private def box12268_1_gram26_run0 : Option (Grid 12) := box12268_1_gram26_run0Rows.map Grid.ofRows
private theorem box12268_1_gram26_run0_eq : (box12268_1_gram22_right.bind (run row12268Orientation.signs 7 0x91a4a98665b8a9b7a3b7a8b6a7b6)) = box12268_1_gram26_run0 := by decide +kernel

private theorem box12268_1_gram26_run : box12268_1_gram22_right.bind (run row12268Orientation.signs 7 0x91a4a98665b8a9b7a3b7a8b6a7b6) = box12268_1_gram26_run0 :=
  box12268_1_gram26_run0_eq

private def box12268_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram26_run0 0 0 6 8 (-74007615705497) false).map Grid.toRows)
private def box12268_1_gram26_left : Option (Grid 12) := box12268_1_gram26_leftRows.map Grid.ofRows
private theorem box12268_1_gram26_left_eq : splitChild? row12268Orientation.signs box12268_1_gram26_run0 0 0 6 8 (-74007615705497) false = box12268_1_gram26_left := by decide +kernel

private def box12268_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram26_run0 0 0 6 8 (-74007615705497) true).map Grid.toRows)
private def box12268_1_gram26_right : Option (Grid 12) := box12268_1_gram26_rightRows.map Grid.ofRows
private theorem box12268_1_gram26_right_eq : splitChild? row12268Orientation.signs box12268_1_gram26_run0 0 0 6 8 (-74007615705497) true = box12268_1_gram26_right := by decide +kernel

private def box12268_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram26_left.bind (run row12268Orientation.signs 13 0x865353626352321065b863b7219797a67296a986b38692868265))).map Grid.toRows)
private def box12268_1_gram27_run0 : Option (Grid 12) := box12268_1_gram27_run0Rows.map Grid.ofRows
private theorem box12268_1_gram27_run0_eq : (box12268_1_gram26_left.bind (run row12268Orientation.signs 13 0x865353626352321065b863b7219797a67296a986b38692868265)) = box12268_1_gram27_run0 := by decide +kernel

private theorem box12268_1_gram27_run : box12268_1_gram26_left.bind (run row12268Orientation.signs 13 0x865353626352321065b863b7219797a67296a986b38692868265) = box12268_1_gram27_run0 :=
  box12268_1_gram27_run0_eq

def box12268_1_gram27 : Tree 12 := .close 13 0x865353626352321065b863b7219797a67296a986b38692868265
private theorem box12268_1_gram27_checked : box12268_1_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram27_run (by decide +kernel)

private def box12268_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram26_right.bind (run row12268Orientation.signs 8 0x312032a8219772969286826565b8a386))).map Grid.toRows)
private def box12268_1_gram28_run0 : Option (Grid 12) := box12268_1_gram28_run0Rows.map Grid.ofRows
private theorem box12268_1_gram28_run0_eq : (box12268_1_gram26_right.bind (run row12268Orientation.signs 8 0x312032a8219772969286826565b8a386)) = box12268_1_gram28_run0 := by decide +kernel

private theorem box12268_1_gram28_run : box12268_1_gram26_right.bind (run row12268Orientation.signs 8 0x312032a8219772969286826565b8a386) = box12268_1_gram28_run0 :=
  box12268_1_gram28_run0_eq

def box12268_1_gram28 : Tree 12 := .close 8 0x312032a8219772969286826565b8a386
private theorem box12268_1_gram28_checked : box12268_1_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram28_run (by decide +kernel)

def box12268_1_gram26 : Tree 12 := .split 7 0x91a4a98665b8a9b7a3b7a8b6a7b6 6 8 (-74007615705497) box12268_1_gram27 box12268_1_gram28
private theorem box12268_1_gram26_checked : box12268_1_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram26_run box12268_1_gram26_left_eq box12268_1_gram26_right_eq box12268_1_gram27_checked box12268_1_gram28_checked

def box12268_1_gram22 : Tree 12 := .split 0 0x0 6 11 (-85872992000668) box12268_1_gram23 box12268_1_gram26
private theorem box12268_1_gram22_checked : box12268_1_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram22_run box12268_1_gram22_left_eq box12268_1_gram22_right_eq box12268_1_gram23_checked box12268_1_gram26_checked

def box12268_1_gram18 : Tree 12 := .split 0 0x0 6 8 (-85872992000668) box12268_1_gram19 box12268_1_gram22
private theorem box12268_1_gram18_checked : box12268_1_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram18_run box12268_1_gram18_left_eq box12268_1_gram18_right_eq box12268_1_gram19_checked box12268_1_gram22_checked

private def box12268_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram17_right.bind (run row12268Orientation.signs 21 0xb6a7a9b6a7b6a5b6b6a765a7a7b697a6b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_1_gram29_run0 : Option (Grid 12) := box12268_1_gram29_run0Rows.map Grid.ofRows
private theorem box12268_1_gram29_run0_eq : (box12268_1_gram17_right.bind (run row12268Orientation.signs 21 0xb6a7a9b6a7b6a5b6b6a765a7a7b697a6b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6)) = box12268_1_gram29_run0 := by decide +kernel

private theorem box12268_1_gram29_run : box12268_1_gram17_right.bind (run row12268Orientation.signs 21 0xb6a7a9b6a7b6a5b6b6a765a7a7b697a6b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6) = box12268_1_gram29_run0 :=
  box12268_1_gram29_run0_eq

private def box12268_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram29_run0 0 0 6 8 (-85872992000668) false).map Grid.toRows)
private def box12268_1_gram29_left : Option (Grid 12) := box12268_1_gram29_leftRows.map Grid.ofRows
private theorem box12268_1_gram29_left_eq : splitChild? row12268Orientation.signs box12268_1_gram29_run0 0 0 6 8 (-85872992000668) false = box12268_1_gram29_left := by decide +kernel

private def box12268_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram29_run0 0 0 6 8 (-85872992000668) true).map Grid.toRows)
private def box12268_1_gram29_right : Option (Grid 12) := box12268_1_gram29_rightRows.map Grid.ofRows
private theorem box12268_1_gram29_right_eq : splitChild? row12268Orientation.signs box12268_1_gram29_run0 0 0 6 8 (-85872992000668) true = box12268_1_gram29_right := by decide +kernel

private def box12268_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram29_left.bind (run row12268Orientation.signs 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4))).map Grid.toRows)
private def box12268_1_gram30_run0 : Option (Grid 12) := box12268_1_gram30_run0Rows.map Grid.ofRows
private theorem box12268_1_gram30_run0_eq : (box12268_1_gram29_left.bind (run row12268Orientation.signs 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4)) = box12268_1_gram30_run0 := by decide +kernel

private theorem box12268_1_gram30_run : box12268_1_gram29_left.bind (run row12268Orientation.signs 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4) = box12268_1_gram30_run0 :=
  box12268_1_gram30_run0_eq

def box12268_1_gram30 : Tree 12 := .close 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4
private theorem box12268_1_gram30_checked : box12268_1_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram30_run (by decide +kernel)

private def box12268_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram29_right.bind (run row12268Orientation.signs 19 0x53626352321065b853b863b72197b38797b687b672b697a67296b986928682b5b2a591a4a194))).map Grid.toRows)
private def box12268_1_gram31_run0 : Option (Grid 12) := box12268_1_gram31_run0Rows.map Grid.ofRows
private theorem box12268_1_gram31_run0_eq : (box12268_1_gram29_right.bind (run row12268Orientation.signs 19 0x53626352321065b853b863b72197b38797b687b672b697a67296b986928682b5b2a591a4a194)) = box12268_1_gram31_run0 := by decide +kernel

private theorem box12268_1_gram31_run : box12268_1_gram29_right.bind (run row12268Orientation.signs 19 0x53626352321065b853b863b72197b38797b687b672b697a67296b986928682b5b2a591a4a194) = box12268_1_gram31_run0 :=
  box12268_1_gram31_run0_eq

def box12268_1_gram31 : Tree 12 := .close 19 0x53626352321065b853b863b72197b38797b687b672b697a67296b986928682b5b2a591a4a194
private theorem box12268_1_gram31_checked : box12268_1_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram31_run (by decide +kernel)

def box12268_1_gram29 : Tree 12 := .split 21 0xb6a7a9b6a7b6a5b6b6a765a7a7b697a6b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b665b8a9b7b6a7a7b6 6 8 (-85872992000668) box12268_1_gram30 box12268_1_gram31
private theorem box12268_1_gram29_checked : box12268_1_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram29_run box12268_1_gram29_left_eq box12268_1_gram29_right_eq box12268_1_gram30_checked box12268_1_gram31_checked

def box12268_1_gram17 : Tree 12 := .split 0 0x0 6 11 (-62142239410325) box12268_1_gram18 box12268_1_gram29
private theorem box12268_1_gram17_checked : box12268_1_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram17_run box12268_1_gram17_left_eq box12268_1_gram17_right_eq box12268_1_gram18_checked box12268_1_gram29_checked

private theorem box12268_1_gram32_run : box12268_1_gram16_right.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram16_right :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram16_right

private def box12268_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram16_right 0 0 6 11 (-62142239410325) false).map Grid.toRows)
private def box12268_1_gram32_left : Option (Grid 12) := box12268_1_gram32_leftRows.map Grid.ofRows
private theorem box12268_1_gram32_left_eq : splitChild? row12268Orientation.signs box12268_1_gram16_right 0 0 6 11 (-62142239410325) false = box12268_1_gram32_left := by decide +kernel

private def box12268_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram16_right 0 0 6 11 (-62142239410325) true).map Grid.toRows)
private def box12268_1_gram32_right : Option (Grid 12) := box12268_1_gram32_rightRows.map Grid.ofRows
private theorem box12268_1_gram32_right_eq : splitChild? row12268Orientation.signs box12268_1_gram16_right 0 0 6 11 (-62142239410325) true = box12268_1_gram32_right := by decide +kernel

private def box12268_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram32_left.bind (run row12268Orientation.signs 2 0x87a6a7b6))).map Grid.toRows)
private def box12268_1_gram33_run0 : Option (Grid 12) := box12268_1_gram33_run0Rows.map Grid.ofRows
private theorem box12268_1_gram33_run0_eq : (box12268_1_gram32_left.bind (run row12268Orientation.signs 2 0x87a6a7b6)) = box12268_1_gram33_run0 := by decide +kernel

private theorem box12268_1_gram33_run : box12268_1_gram32_left.bind (run row12268Orientation.signs 2 0x87a6a7b6) = box12268_1_gram33_run0 :=
  box12268_1_gram33_run0_eq

private def box12268_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram33_run0 0 0 6 8 (-38411486819983) false).map Grid.toRows)
private def box12268_1_gram33_left : Option (Grid 12) := box12268_1_gram33_leftRows.map Grid.ofRows
private theorem box12268_1_gram33_left_eq : splitChild? row12268Orientation.signs box12268_1_gram33_run0 0 0 6 8 (-38411486819983) false = box12268_1_gram33_left := by decide +kernel

private def box12268_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram33_run0 0 0 6 8 (-38411486819983) true).map Grid.toRows)
private def box12268_1_gram33_right : Option (Grid 12) := box12268_1_gram33_rightRows.map Grid.ofRows
private theorem box12268_1_gram33_right_eq : splitChild? row12268Orientation.signs box12268_1_gram33_run0 0 0 6 8 (-38411486819983) true = box12268_1_gram33_right := by decide +kernel

private theorem box12268_1_gram34_run : box12268_1_gram33_left.bind (run row12268Orientation.signs 0 0x0) = box12268_1_gram33_left :=
  run_from_zero row12268Orientation.signs 0 box12268_1_gram33_left

private def box12268_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram33_left 0 0 6 11 (-85872992000668) false).map Grid.toRows)
private def box12268_1_gram34_left : Option (Grid 12) := box12268_1_gram34_leftRows.map Grid.ofRows
private theorem box12268_1_gram34_left_eq : splitChild? row12268Orientation.signs box12268_1_gram33_left 0 0 6 11 (-85872992000668) false = box12268_1_gram34_left := by decide +kernel

private def box12268_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram33_left 0 0 6 11 (-85872992000668) true).map Grid.toRows)
private def box12268_1_gram34_right : Option (Grid 12) := box12268_1_gram34_rightRows.map Grid.ofRows
private theorem box12268_1_gram34_right_eq : splitChild? row12268Orientation.signs box12268_1_gram33_left 0 0 6 11 (-85872992000668) true = box12268_1_gram34_right := by decide +kernel

private def box12268_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram34_left.bind (run row12268Orientation.signs 6 0xa9b6a9b763b7a8b6a7b6b386))).map Grid.toRows)
private def box12268_1_gram35_run0 : Option (Grid 12) := box12268_1_gram35_run0Rows.map Grid.ofRows
private theorem box12268_1_gram35_run0_eq : (box12268_1_gram34_left.bind (run row12268Orientation.signs 6 0xa9b6a9b763b7a8b6a7b6b386)) = box12268_1_gram35_run0 := by decide +kernel

private theorem box12268_1_gram35_run : box12268_1_gram34_left.bind (run row12268Orientation.signs 6 0xa9b6a9b763b7a8b6a7b6b386) = box12268_1_gram35_run0 :=
  box12268_1_gram35_run0_eq

private def box12268_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram35_run0 0 0 6 8 (-50276863115154) false).map Grid.toRows)
private def box12268_1_gram35_left : Option (Grid 12) := box12268_1_gram35_leftRows.map Grid.ofRows
private theorem box12268_1_gram35_left_eq : splitChild? row12268Orientation.signs box12268_1_gram35_run0 0 0 6 8 (-50276863115154) false = box12268_1_gram35_left := by decide +kernel

private def box12268_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram35_run0 0 0 6 8 (-50276863115154) true).map Grid.toRows)
private def box12268_1_gram35_right : Option (Grid 12) := box12268_1_gram35_rightRows.map Grid.ofRows
private theorem box12268_1_gram35_right_eq : splitChild? row12268Orientation.signs box12268_1_gram35_run0 0 0 6 8 (-50276863115154) true = box12268_1_gram35_right := by decide +kernel

private def box12268_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram35_left.bind (run row12268Orientation.signs 29 0x917491a27192a1329271a32121303210a3b7219774a67296a28692863286826591a4a19474b964b964a965b863b7a8b697a6b986a986b386a386))).map Grid.toRows)
private def box12268_1_gram36_run0 : Option (Grid 12) := box12268_1_gram36_run0Rows.map Grid.ofRows
private theorem box12268_1_gram36_run0_eq : (box12268_1_gram35_left.bind (run row12268Orientation.signs 29 0x917491a27192a1329271a32121303210a3b7219774a67296a28692863286826591a4a19474b964b964a965b863b7a8b697a6b986a986b386a386)) = box12268_1_gram36_run0 := by decide +kernel

private theorem box12268_1_gram36_run : box12268_1_gram35_left.bind (run row12268Orientation.signs 29 0x917491a27192a1329271a32121303210a3b7219774a67296a28692863286826591a4a19474b964b964a965b863b7a8b697a6b986a986b386a386) = box12268_1_gram36_run0 :=
  box12268_1_gram36_run0_eq

def box12268_1_gram36 : Tree 12 := .close 29 0x917491a27192a1329271a32121303210a3b7219774a67296a28692863286826591a4a19474b964b964a965b863b7a8b697a6b986a986b386a386
private theorem box12268_1_gram36_checked : box12268_1_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram36_run (by decide +kernel)

private def box12268_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram35_right.bind (run row12268Orientation.signs 15 0xa19491a2a1322130a28692863286826591a4a19465b8a3b7a986b386a386))).map Grid.toRows)
private def box12268_1_gram37_run0 : Option (Grid 12) := box12268_1_gram37_run0Rows.map Grid.ofRows
private theorem box12268_1_gram37_run0_eq : (box12268_1_gram35_right.bind (run row12268Orientation.signs 15 0xa19491a2a1322130a28692863286826591a4a19465b8a3b7a986b386a386)) = box12268_1_gram37_run0 := by decide +kernel

private theorem box12268_1_gram37_run : box12268_1_gram35_right.bind (run row12268Orientation.signs 15 0xa19491a2a1322130a28692863286826591a4a19465b8a3b7a986b386a386) = box12268_1_gram37_run0 :=
  box12268_1_gram37_run0_eq

def box12268_1_gram37 : Tree 12 := .close 15 0xa19491a2a1322130a28692863286826591a4a19465b8a3b7a986b386a386
private theorem box12268_1_gram37_checked : box12268_1_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram37_run (by decide +kernel)

def box12268_1_gram35 : Tree 12 := .split 6 0xa9b6a9b763b7a8b6a7b6b386 6 8 (-50276863115154) box12268_1_gram36 box12268_1_gram37
private theorem box12268_1_gram35_checked : box12268_1_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram35_run box12268_1_gram35_left_eq box12268_1_gram35_right_eq box12268_1_gram36_checked box12268_1_gram37_checked

private def box12268_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram34_right.bind (run row12268Orientation.signs 9 0x213032a8a375a586826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_1_gram38_run0 : Option (Grid 12) := box12268_1_gram38_run0Rows.map Grid.ofRows
private theorem box12268_1_gram38_run0_eq : (box12268_1_gram34_right.bind (run row12268Orientation.signs 9 0x213032a8a375a586826565b8a9b7a3b7a7b6)) = box12268_1_gram38_run0 := by decide +kernel

private theorem box12268_1_gram38_run : box12268_1_gram34_right.bind (run row12268Orientation.signs 9 0x213032a8a375a586826565b8a9b7a3b7a7b6) = box12268_1_gram38_run0 :=
  box12268_1_gram38_run0_eq

private def box12268_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram38_run0 0 0 6 11 (-74007615705497) false).map Grid.toRows)
private def box12268_1_gram38_left : Option (Grid 12) := box12268_1_gram38_leftRows.map Grid.ofRows
private theorem box12268_1_gram38_left_eq : splitChild? row12268Orientation.signs box12268_1_gram38_run0 0 0 6 11 (-74007615705497) false = box12268_1_gram38_left := by decide +kernel

private def box12268_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram38_run0 0 0 6 11 (-74007615705497) true).map Grid.toRows)
private def box12268_1_gram38_right : Option (Grid 12) := box12268_1_gram38_rightRows.map Grid.ofRows
private theorem box12268_1_gram38_right_eq : splitChild? row12268Orientation.signs box12268_1_gram38_run0 0 0 6 11 (-74007615705497) true = box12268_1_gram38_right := by decide +kernel

private def box12268_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram38_left.bind (run row12268Orientation.signs 21 0x219797a672969286826591a4a194a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b3863210))).map Grid.toRows)
private def box12268_1_gram39_run0 : Option (Grid 12) := box12268_1_gram39_run0Rows.map Grid.ofRows
private theorem box12268_1_gram39_run0_eq : (box12268_1_gram38_left.bind (run row12268Orientation.signs 21 0x219797a672969286826591a4a194a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b3863210)) = box12268_1_gram39_run0 := by decide +kernel

private theorem box12268_1_gram39_run : box12268_1_gram38_left.bind (run row12268Orientation.signs 21 0x219797a672969286826591a4a194a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b3863210) = box12268_1_gram39_run0 :=
  box12268_1_gram39_run0_eq

def box12268_1_gram39 : Tree 12 := .close 21 0x219797a672969286826591a4a194a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b3863210
private theorem box12268_1_gram39_checked : box12268_1_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram39_run (by decide +kernel)

private def box12268_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram38_right.bind (run row12268Orientation.signs 17 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b63210))).map Grid.toRows)
private def box12268_1_gram40_run0 : Option (Grid 12) := box12268_1_gram40_run0Rows.map Grid.ofRows
private theorem box12268_1_gram40_run0_eq : (box12268_1_gram38_right.bind (run row12268Orientation.signs 17 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b63210)) = box12268_1_gram40_run0 := by decide +kernel

private theorem box12268_1_gram40_run : box12268_1_gram38_right.bind (run row12268Orientation.signs 17 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b63210) = box12268_1_gram40_run0 :=
  box12268_1_gram40_run0_eq

def box12268_1_gram40 : Tree 12 := .close 17 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b63210
private theorem box12268_1_gram40_checked : box12268_1_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram40_run (by decide +kernel)

def box12268_1_gram38 : Tree 12 := .split 9 0x213032a8a375a586826565b8a9b7a3b7a7b6 6 11 (-74007615705497) box12268_1_gram39 box12268_1_gram40
private theorem box12268_1_gram38_checked : box12268_1_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram38_run box12268_1_gram38_left_eq box12268_1_gram38_right_eq box12268_1_gram39_checked box12268_1_gram40_checked

def box12268_1_gram34 : Tree 12 := .split 0 0x0 6 11 (-85872992000668) box12268_1_gram35 box12268_1_gram38
private theorem box12268_1_gram34_checked : box12268_1_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram34_run box12268_1_gram34_left_eq box12268_1_gram34_right_eq box12268_1_gram35_checked box12268_1_gram38_checked

private def box12268_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram33_right.bind (run row12268Orientation.signs 1 0xa986))).map Grid.toRows)
private def box12268_1_gram41_run0 : Option (Grid 12) := box12268_1_gram41_run0Rows.map Grid.ofRows
private theorem box12268_1_gram41_run0_eq : (box12268_1_gram33_right.bind (run row12268Orientation.signs 1 0xa986)) = box12268_1_gram41_run0 := by decide +kernel

private theorem box12268_1_gram41_run : box12268_1_gram33_right.bind (run row12268Orientation.signs 1 0xa986) = box12268_1_gram41_run0 :=
  box12268_1_gram41_run0_eq

private def box12268_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram41_run0 0 0 6 11 (-85872992000668) false).map Grid.toRows)
private def box12268_1_gram41_left : Option (Grid 12) := box12268_1_gram41_leftRows.map Grid.ofRows
private theorem box12268_1_gram41_left_eq : splitChild? row12268Orientation.signs box12268_1_gram41_run0 0 0 6 11 (-85872992000668) false = box12268_1_gram41_left := by decide +kernel

private def box12268_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_1_gram41_run0 0 0 6 11 (-85872992000668) true).map Grid.toRows)
private def box12268_1_gram41_right : Option (Grid 12) := box12268_1_gram41_rightRows.map Grid.ofRows
private theorem box12268_1_gram41_right_eq : splitChild? row12268Orientation.signs box12268_1_gram41_run0 0 0 6 11 (-85872992000668) true = box12268_1_gram41_right := by decide +kernel

private def box12268_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram41_left.bind (run row12268Orientation.signs 30 0x861061ba81b9b197a19691a4619460526130a1975086b1a491a46052a12097a6a0865086a076a19460826052a9b65086826565b8a9b763b7a8b6a7b6))).map Grid.toRows)
private def box12268_1_gram42_run0 : Option (Grid 12) := box12268_1_gram42_run0Rows.map Grid.ofRows
private theorem box12268_1_gram42_run0_eq : (box12268_1_gram41_left.bind (run row12268Orientation.signs 30 0x861061ba81b9b197a19691a4619460526130a1975086b1a491a46052a12097a6a0865086a076a19460826052a9b65086826565b8a9b763b7a8b6a7b6)) = box12268_1_gram42_run0 := by decide +kernel

private theorem box12268_1_gram42_run : box12268_1_gram41_left.bind (run row12268Orientation.signs 30 0x861061ba81b9b197a19691a4619460526130a1975086b1a491a46052a12097a6a0865086a076a19460826052a9b65086826565b8a9b763b7a8b6a7b6) = box12268_1_gram42_run0 :=
  box12268_1_gram42_run0_eq

def box12268_1_gram42 : Tree 12 := .close 30 0x861061ba81b9b197a19691a4619460526130a1975086b1a491a46052a12097a6a0865086a076a19460826052a9b65086826565b8a9b763b7a8b6a7b6
private theorem box12268_1_gram42_checked : box12268_1_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_1_gram42_run (by decide +kernel)

private def box12268_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram41_right.bind (run row12268Orientation.signs 32 0x219792b672b6b286928682b5b28591a482a3a3212130a120321032a897a6a086a076a375a1946082213032a8a9b6a586b286a286a375826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_1_gram43_run0 : Option (Grid 12) := box12268_1_gram43_run0Rows.map Grid.ofRows
private theorem box12268_1_gram43_run0_eq : (box12268_1_gram41_right.bind (run row12268Orientation.signs 32 0x219792b672b6b286928682b5b28591a482a3a3212130a120321032a897a6a086a076a375a1946082213032a8a9b6a586b286a286a375826565b8a9b7a3b7a7b6)) = box12268_1_gram43_run0 := by decide +kernel

private theorem box12268_1_gram43_run : box12268_1_gram41_right.bind (run row12268Orientation.signs 32 0x219792b672b6b286928682b5b28591a482a3a3212130a120321032a897a6a086a076a375a1946082213032a8a9b6a586b286a286a375826565b8a9b7a3b7a7b6) = box12268_1_gram43_run0 :=
  box12268_1_gram43_run0_eq

def box12268_1_gram43 : Tree 12 := .close 32 0x219792b672b6b286928682b5b28591a482a3a3212130a120321032a897a6a086a076a375a1946082213032a8a9b6a586b286a286a375826565b8a9b7a3b7a7b6
private theorem box12268_1_gram43_checked : box12268_1_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram43_run (by decide +kernel)

def box12268_1_gram41 : Tree 12 := .split 1 0xa986 6 11 (-85872992000668) box12268_1_gram42 box12268_1_gram43
private theorem box12268_1_gram41_checked : box12268_1_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram41_run box12268_1_gram41_left_eq box12268_1_gram41_right_eq box12268_1_gram42_checked box12268_1_gram43_checked

def box12268_1_gram33 : Tree 12 := .split 2 0x87a6a7b6 6 8 (-38411486819983) box12268_1_gram34 box12268_1_gram41
private theorem box12268_1_gram33_checked : box12268_1_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_1_gram33_run box12268_1_gram33_left_eq box12268_1_gram33_right_eq box12268_1_gram34_checked box12268_1_gram41_checked

private def box12268_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram32_right.bind (run row12268Orientation.signs 32 0x2176619491727291927121306120321064a932a8a9b672b697a6b296a296a375826591a4a13292712130321065b832a8b6a7a9b6a7b6a5b672b6a375826591a4a194213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_1_gram44_run0 : Option (Grid 12) := box12268_1_gram44_run0Rows.map Grid.ofRows
private theorem box12268_1_gram44_run0_eq : (box12268_1_gram32_right.bind (run row12268Orientation.signs 32 0x2176619491727291927121306120321064a932a8a9b672b697a6b296a296a375826591a4a13292712130321065b832a8b6a7a9b6a7b6a5b672b6a375826591a4a194213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6)) = box12268_1_gram44_run0 := by decide +kernel

private def box12268_1_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_1_gram44_run0.bind (run row12268Orientation.signs 14 0x2176619491727291927121306120321064a932a8a9b672b697a6b296))).map Grid.toRows)
private def box12268_1_gram44_run32 : Option (Grid 12) := box12268_1_gram44_run32Rows.map Grid.ofRows
private theorem box12268_1_gram44_run32_eq : (box12268_1_gram44_run0.bind (run row12268Orientation.signs 14 0x2176619491727291927121306120321064a932a8a9b672b697a6b296)) = box12268_1_gram44_run32 := by decide +kernel

private theorem box12268_1_gram44_run : box12268_1_gram32_right.bind (run row12268Orientation.signs 46 0x2176619491727291927121306120321064a932a8a9b672b697a6b296a296a375826591a4a13292712130321065b832a8b6a7a9b6a7b6a5b672b6a375826591a4a194213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6) = box12268_1_gram44_run32 :=
  run_from_eq row12268Orientation.signs 32 14 0x2176619491727291927121306120321064a932a8a9b672b697a6b296a296a375826591a4a13292712130321065b832a8b6a7a9b6a7b6a5b672b6a375826591a4a194213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6 box12268_1_gram44_run0_eq (box12268_1_gram44_run32_eq)

def box12268_1_gram44 : Tree 12 := .close 46 0x2176619491727291927121306120321064a932a8a9b672b697a6b296a296a375826591a4a13292712130321065b832a8b6a7a9b6a7b6a5b672b6a375826591a4a194213065b832a8a3b7b6a7a9b6a7b6a5b6826565b8a9b7b6a7a7b6
private theorem box12268_1_gram44_checked : box12268_1_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box12268_1_gram44_run (by decide +kernel)

def box12268_1_gram32 : Tree 12 := .split 0 0x0 6 11 (-62142239410325) box12268_1_gram33 box12268_1_gram44
private theorem box12268_1_gram32_checked : box12268_1_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram32_run box12268_1_gram32_left_eq box12268_1_gram32_right_eq box12268_1_gram33_checked box12268_1_gram44_checked

def box12268_1_gram16 : Tree 12 := .split 0 0x0 6 8 (-62142239410325) box12268_1_gram17 box12268_1_gram32
private theorem box12268_1_gram16_checked : box12268_1_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram16_run box12268_1_gram16_left_eq box12268_1_gram16_right_eq box12268_1_gram17_checked box12268_1_gram32_checked

def box12268_1_gram4 : Tree 12 := .split 0 0x0 6 11 (-109603744591010) box12268_1_gram5 box12268_1_gram16
theorem box12268_1_gram4_checked : box12268_1_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_1_gram4_run box12268_1_gram4_left_eq box12268_1_gram4_right_eq box12268_1_gram5_checked box12268_1_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

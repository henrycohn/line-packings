module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

/-! # Gram checks for row 12268 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram2_left.bind (run row12268Orientation.signs 16 0x82b5b28586b2a5b282b5b28582b5b285706364ba64b963b782b6b386b68565b2))).map Grid.toRows)
private def box12268_15_gram3_run0 : Option (Grid 12) := box12268_15_gram3_run0Rows.map Grid.ofRows
private theorem box12268_15_gram3_run0_eq : (box12268_15_gram2_left.bind (run row12268Orientation.signs 16 0x82b5b28586b2a5b282b5b28582b5b285706364ba64b963b782b6b386b68565b2)) = box12268_15_gram3_run0 := by decide +kernel

private theorem box12268_15_gram3_run : box12268_15_gram2_left.bind (run row12268Orientation.signs 16 0x82b5b28586b2a5b282b5b28582b5b285706364ba64b963b782b6b386b68565b2) = box12268_15_gram3_run0 :=
  box12268_15_gram3_run0_eq

private def box12268_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram3_run0 0 0 6 11 (-144503457778862) false).map Grid.toRows)
private def box12268_15_gram3_left : Option (Grid 12) := box12268_15_gram3_leftRows.map Grid.ofRows
private theorem box12268_15_gram3_left_eq : splitChild? row12268Orientation.signs box12268_15_gram3_run0 0 0 6 11 (-144503457778862) false = box12268_15_gram3_left := by decide +kernel

private def box12268_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram3_run0 0 0 6 11 (-144503457778862) true).map Grid.toRows)
private def box12268_15_gram3_right : Option (Grid 12) := box12268_15_gram3_rightRows.map Grid.ofRows
private theorem box12268_15_gram3_right_eq : splitChild? row12268Orientation.signs box12268_15_gram3_run0 0 0 6 11 (-144503457778862) true = box12268_15_gram3_right := by decide +kernel

private def box12268_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram3_left.bind (run row12268Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box12268_15_gram4_run0 : Option (Grid 12) := box12268_15_gram4_run0Rows.map Grid.ofRows
private theorem box12268_15_gram4_run0_eq : (box12268_15_gram3_left.bind (run row12268Orientation.signs 1 0x82b6)) = box12268_15_gram4_run0 := by decide +kernel

private theorem box12268_15_gram4_run : box12268_15_gram3_left.bind (run row12268Orientation.signs 1 0x82b6) = box12268_15_gram4_run0 :=
  box12268_15_gram4_run0_eq

def box12268_15_gram4 : Tree 12 := .close 1 0x82b6
private theorem box12268_15_gram4_checked : box12268_15_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram4_run (by decide +kernel)

private def box12268_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram3_right.bind (run row12268Orientation.signs 6 0x74a6a375a3b7a7b692b6b4a6))).map Grid.toRows)
private def box12268_15_gram5_run0 : Option (Grid 12) := box12268_15_gram5_run0Rows.map Grid.ofRows
private theorem box12268_15_gram5_run0_eq : (box12268_15_gram3_right.bind (run row12268Orientation.signs 6 0x74a6a375a3b7a7b692b6b4a6)) = box12268_15_gram5_run0 := by decide +kernel

private theorem box12268_15_gram5_run : box12268_15_gram3_right.bind (run row12268Orientation.signs 6 0x74a6a375a3b7a7b692b6b4a6) = box12268_15_gram5_run0 :=
  box12268_15_gram5_run0_eq

private def box12268_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram5_run0 0 0 6 8 (-57871400737724) false).map Grid.toRows)
private def box12268_15_gram5_left : Option (Grid 12) := box12268_15_gram5_leftRows.map Grid.ofRows
private theorem box12268_15_gram5_left_eq : splitChild? row12268Orientation.signs box12268_15_gram5_run0 0 0 6 8 (-57871400737724) false = box12268_15_gram5_left := by decide +kernel

private def box12268_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram5_run0 0 0 6 8 (-57871400737724) true).map Grid.toRows)
private def box12268_15_gram5_right : Option (Grid 12) := box12268_15_gram5_rightRows.map Grid.ofRows
private theorem box12268_15_gram5_right_eq : splitChild? row12268Orientation.signs box12268_15_gram5_run0 0 0 6 8 (-57871400737724) true = box12268_15_gram5_right := by decide +kernel

private def box12268_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b962b142b132a132213032b882b6b2964296b386a3869286))).map Grid.toRows)
private def box12268_15_gram6_run0 : Option (Grid 12) := box12268_15_gram6_run0Rows.map Grid.ofRows
private theorem box12268_15_gram6_run0_eq : (box12268_15_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b962b142b132a132213032b882b6b2964296b386a3869286)) = box12268_15_gram6_run0 := by decide +kernel

private theorem box12268_15_gram6_run : box12268_15_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b962b142b132a132213032b882b6b2964296b386a3869286) = box12268_15_gram6_run0 :=
  box12268_15_gram6_run0_eq

def box12268_15_gram6 : Tree 12 := .close 17 0x91a49174a9b291b2b1a2b962b142b132a132213032b882b6b2964296b386a3869286
private theorem box12268_15_gram6_checked : box12268_15_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram6_run (by decide +kernel)

private def box12268_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram5_right.bind (run row12268Orientation.signs 1 0xa386))).map Grid.toRows)
private def box12268_15_gram7_run0 : Option (Grid 12) := box12268_15_gram7_run0Rows.map Grid.ofRows
private theorem box12268_15_gram7_run0_eq : (box12268_15_gram5_right.bind (run row12268Orientation.signs 1 0xa386)) = box12268_15_gram7_run0 := by decide +kernel

private theorem box12268_15_gram7_run : box12268_15_gram5_right.bind (run row12268Orientation.signs 1 0xa386) = box12268_15_gram7_run0 :=
  box12268_15_gram7_run0_eq

private def box12268_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram7_run0 0 0 6 11 (-129447251107010) false).map Grid.toRows)
private def box12268_15_gram7_left : Option (Grid 12) := box12268_15_gram7_leftRows.map Grid.ofRows
private theorem box12268_15_gram7_left_eq : splitChild? row12268Orientation.signs box12268_15_gram7_run0 0 0 6 11 (-129447251107010) false = box12268_15_gram7_left := by decide +kernel

private def box12268_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram7_run0 0 0 6 11 (-129447251107010) true).map Grid.toRows)
private def box12268_15_gram7_right : Option (Grid 12) := box12268_15_gram7_rightRows.map Grid.ofRows
private theorem box12268_15_gram7_right_eq : splitChild? row12268Orientation.signs box12268_15_gram7_run0 0 0 6 11 (-129447251107010) true = box12268_15_gram7_right := by decide +kernel

private def box12268_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram7_left.bind (run row12268Orientation.signs 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386))).map Grid.toRows)
private def box12268_15_gram8_run0 : Option (Grid 12) := box12268_15_gram8_run0Rows.map Grid.ofRows
private theorem box12268_15_gram8_run0_eq : (box12268_15_gram7_left.bind (run row12268Orientation.signs 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386)) = box12268_15_gram8_run0 := by decide +kernel

private theorem box12268_15_gram8_run : box12268_15_gram7_left.bind (run row12268Orientation.signs 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386) = box12268_15_gram8_run0 :=
  box12268_15_gram8_run0_eq

def box12268_15_gram8 : Tree 12 := .close 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386
private theorem box12268_15_gram8_checked : box12268_15_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram8_run (by decide +kernel)

private def box12268_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram7_right.bind (run row12268Orientation.signs 7 0x403174a643a64296a3b7a7b6b386))).map Grid.toRows)
private def box12268_15_gram9_run0 : Option (Grid 12) := box12268_15_gram9_run0Rows.map Grid.ofRows
private theorem box12268_15_gram9_run0_eq : (box12268_15_gram7_right.bind (run row12268Orientation.signs 7 0x403174a643a64296a3b7a7b6b386)) = box12268_15_gram9_run0 := by decide +kernel

private theorem box12268_15_gram9_run : box12268_15_gram7_right.bind (run row12268Orientation.signs 7 0x403174a643a64296a3b7a7b6b386) = box12268_15_gram9_run0 :=
  box12268_15_gram9_run0_eq

private def box12268_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram9_run0 0 0 6 8 (-43873886345663) false).map Grid.toRows)
private def box12268_15_gram9_left : Option (Grid 12) := box12268_15_gram9_leftRows.map Grid.ofRows
private theorem box12268_15_gram9_left_eq : splitChild? row12268Orientation.signs box12268_15_gram9_run0 0 0 6 8 (-43873886345663) false = box12268_15_gram9_left := by decide +kernel

private def box12268_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram9_run0 0 0 6 8 (-43873886345663) true).map Grid.toRows)
private def box12268_15_gram9_right : Option (Grid 12) := box12268_15_gram9_rightRows.map Grid.ofRows
private theorem box12268_15_gram9_right_eq : splitChild? row12268Orientation.signs box12268_15_gram9_run0 0 0 6 8 (-43873886345663) true = box12268_15_gram9_right := by decide +kernel

private def box12268_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram9_left.bind (run row12268Orientation.signs 32 0x4231432132a0213032b8a3b743a64296b386a28692863286a086a07682b5b2856082a04260324031431032b8a3b763b7a8b682b643a64296b386a386a286928640314310))).map Grid.toRows)
private def box12268_15_gram10_run0 : Option (Grid 12) := box12268_15_gram10_run0Rows.map Grid.ofRows
private theorem box12268_15_gram10_run0_eq : (box12268_15_gram9_left.bind (run row12268Orientation.signs 32 0x4231432132a0213032b8a3b743a64296b386a28692863286a086a07682b5b2856082a04260324031431032b8a3b763b7a8b682b643a64296b386a386a286928640314310)) = box12268_15_gram10_run0 := by decide +kernel

private def box12268_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram10_run0.bind (run row12268Orientation.signs 2 0x42314321))).map Grid.toRows)
private def box12268_15_gram10_run32 : Option (Grid 12) := box12268_15_gram10_run32Rows.map Grid.ofRows
private theorem box12268_15_gram10_run32_eq : (box12268_15_gram10_run0.bind (run row12268Orientation.signs 2 0x42314321)) = box12268_15_gram10_run32 := by decide +kernel

private theorem box12268_15_gram10_run : box12268_15_gram9_left.bind (run row12268Orientation.signs 34 0x4231432132a0213032b8a3b743a64296b386a28692863286a086a07682b5b2856082a04260324031431032b8a3b763b7a8b682b643a64296b386a386a286928640314310) = box12268_15_gram10_run32 :=
  run_from_eq row12268Orientation.signs 32 2 0x4231432132a0213032b8a3b743a64296b386a28692863286a086a07682b5b2856082a04260324031431032b8a3b763b7a8b682b643a64296b386a386a286928640314310 box12268_15_gram10_run0_eq (box12268_15_gram10_run32_eq)

def box12268_15_gram10 : Tree 12 := .close 34 0x4231432132a0213032b8a3b743a64296b386a28692863286a086a07682b5b2856082a04260324031431032b8a3b763b7a8b682b643a64296b386a386a286928640314310
private theorem box12268_15_gram10_checked : box12268_15_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram10_run (by decide +kernel)

private def box12268_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram9_right.bind (run row12268Orientation.signs 32 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031431060a854978173a0b2a042603240312130431054ba87a643a6a5869586a286b0734031431075b865b853b832a8a3b7a8b687b687a6b386a386328640314310))).map Grid.toRows)
private def box12268_15_gram11_run0 : Option (Grid 12) := box12268_15_gram11_run0Rows.map Grid.ofRows
private theorem box12268_15_gram11_run0_eq : (box12268_15_gram9_right.bind (run row12268Orientation.signs 32 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031431060a854978173a0b2a042603240312130431054ba87a643a6a5869586a286b0734031431075b865b853b832a8a3b7a8b687b687a6b386a386328640314310)) = box12268_15_gram11_run0 := by decide +kernel

private def box12268_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram11_run0.bind (run row12268Orientation.signs 32 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031))).map Grid.toRows)
private def box12268_15_gram11_run32 : Option (Grid 12) := box12268_15_gram11_run32Rows.map Grid.ofRows
private theorem box12268_15_gram11_run32_eq : (box12268_15_gram11_run0.bind (run row12268Orientation.signs 32 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031)) = box12268_15_gram11_run32 := by decide +kernel

private def box12268_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram11_run32.bind (run row12268Orientation.signs 4 0x9062604264326032))).map Grid.toRows)
private def box12268_15_gram11_run64 : Option (Grid 12) := box12268_15_gram11_run64Rows.map Grid.ofRows
private theorem box12268_15_gram11_run64_eq : (box12268_15_gram11_run32.bind (run row12268Orientation.signs 4 0x9062604264326032)) = box12268_15_gram11_run64 := by decide +kernel

private theorem box12268_15_gram11_run : box12268_15_gram9_right.bind (run row12268Orientation.signs 68 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031431060a854978173a0b2a042603240312130431054ba87a643a6a5869586a286b0734031431075b865b853b832a8a3b7a8b687b687a6b386a386328640314310) = box12268_15_gram11_run64 :=
  run_from_eq row12268Orientation.signs 32 36 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031431060a854978173a0b2a042603240312130431054ba87a643a6a5869586a286b0734031431075b865b853b832a8a3b7a8b687b687a6b386a386328640314310 box12268_15_gram11_run0_eq (run_from_eq row12268Orientation.signs 32 4 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031 box12268_15_gram11_run32_eq (box12268_15_gram11_run64_eq))

def box12268_15_gram11 : Tree 12 := .close 68 0x9062604264326032904142314031324021304310321042b921b960a843b7b18632a4b1946194917442a380737453b4a2a042403142a032a0431070a85497a087a0867453a0424031431060a854978173a0b2a042603240312130431054ba87a643a6a5869586a286b0734031431075b865b853b832a8a3b7a8b687b687a6b386a386328640314310
private theorem box12268_15_gram11_checked : box12268_15_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram11_run (by decide +kernel)

def box12268_15_gram9 : Tree 12 := .split 7 0x403174a643a64296a3b7a7b6b386 6 8 (-43873886345663) box12268_15_gram10 box12268_15_gram11
private theorem box12268_15_gram9_checked : box12268_15_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram9_run box12268_15_gram9_left_eq box12268_15_gram9_right_eq box12268_15_gram10_checked box12268_15_gram11_checked

def box12268_15_gram7 : Tree 12 := .split 1 0xa386 6 11 (-129447251107010) box12268_15_gram8 box12268_15_gram9
private theorem box12268_15_gram7_checked : box12268_15_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram7_run box12268_15_gram7_left_eq box12268_15_gram7_right_eq box12268_15_gram8_checked box12268_15_gram9_checked

def box12268_15_gram5 : Tree 12 := .split 6 0x74a6a375a3b7a7b692b6b4a6 6 8 (-57871400737724) box12268_15_gram6 box12268_15_gram7
private theorem box12268_15_gram5_checked : box12268_15_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram5_run box12268_15_gram5_left_eq box12268_15_gram5_right_eq box12268_15_gram6_checked box12268_15_gram7_checked

def box12268_15_gram3 : Tree 12 := .split 16 0x82b5b28586b2a5b282b5b28582b5b285706364ba64b963b782b6b386b68565b2 6 11 (-144503457778862) box12268_15_gram4 box12268_15_gram5
theorem box12268_15_gram3_checked : box12268_15_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram3_run box12268_15_gram3_left_eq box12268_15_gram3_right_eq box12268_15_gram4_checked box12268_15_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

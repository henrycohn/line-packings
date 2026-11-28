module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

/-! # Gram checks for row 12077 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram1_left.bind (run row12077Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box12077_11_gram2_run0 : Option (Grid 12) := box12077_11_gram2_run0Rows.map Grid.ofRows
private theorem box12077_11_gram2_run0_eq : (box12077_11_gram1_left.bind (run row12077Orientation.signs 1 0x84a5)) = box12077_11_gram2_run0 := by decide +kernel

private theorem box12077_11_gram2_run : box12077_11_gram1_left.bind (run row12077Orientation.signs 1 0x84a5) = box12077_11_gram2_run0 :=
  box12077_11_gram2_run0_eq

private def box12077_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram2_run0 0 0 10 11 (-162539828117555) false).map Grid.toRows)
private def box12077_11_gram2_left : Option (Grid 12) := box12077_11_gram2_leftRows.map Grid.ofRows
private theorem box12077_11_gram2_left_eq : splitChild? row12077Orientation.signs box12077_11_gram2_run0 0 0 10 11 (-162539828117555) false = box12077_11_gram2_left := by decide +kernel

private def box12077_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram2_run0 0 0 10 11 (-162539828117555) true).map Grid.toRows)
private def box12077_11_gram2_right : Option (Grid 12) := box12077_11_gram2_rightRows.map Grid.ofRows
private theorem box12077_11_gram2_right_eq : splitChild? row12077Orientation.signs box12077_11_gram2_run0 0 0 10 11 (-162539828117555) true = box12077_11_gram2_right := by decide +kernel

private def box12077_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram2_left.bind (run row12077Orientation.signs 3 0x84b9a3b8b4a8))).map Grid.toRows)
private def box12077_11_gram3_run0 : Option (Grid 12) := box12077_11_gram3_run0Rows.map Grid.ofRows
private theorem box12077_11_gram3_run0_eq : (box12077_11_gram2_left.bind (run row12077Orientation.signs 3 0x84b9a3b8b4a8)) = box12077_11_gram3_run0 := by decide +kernel

private theorem box12077_11_gram3_run : box12077_11_gram2_left.bind (run row12077Orientation.signs 3 0x84b9a3b8b4a8) = box12077_11_gram3_run0 :=
  box12077_11_gram3_run0_eq

private def box12077_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram3_run0 0 0 8 10 (-159830800097918) false).map Grid.toRows)
private def box12077_11_gram3_left : Option (Grid 12) := box12077_11_gram3_leftRows.map Grid.ofRows
private theorem box12077_11_gram3_left_eq : splitChild? row12077Orientation.signs box12077_11_gram3_run0 0 0 8 10 (-159830800097918) false = box12077_11_gram3_left := by decide +kernel

private def box12077_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram3_run0 0 0 8 10 (-159830800097918) true).map Grid.toRows)
private def box12077_11_gram3_right : Option (Grid 12) := box12077_11_gram3_rightRows.map Grid.ofRows
private theorem box12077_11_gram3_right_eq : splitChild? row12077Orientation.signs box12077_11_gram3_run0 0 0 8 10 (-159830800097918) true = box12077_11_gram3_right := by decide +kernel

private def box12077_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12077_11_gram4_run0 : Option (Grid 12) := box12077_11_gram4_run0Rows.map Grid.ofRows
private theorem box12077_11_gram4_run0_eq : (box12077_11_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8)) = box12077_11_gram4_run0 := by decide +kernel

private theorem box12077_11_gram4_run : box12077_11_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8) = box12077_11_gram4_run0 :=
  box12077_11_gram4_run0_eq

def box12077_11_gram4 : Tree 12 := .close 1 0xb4a8
private theorem box12077_11_gram4_checked : box12077_11_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram4_run (by decide +kernel)

private def box12077_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram3_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_11_gram5_run0 : Option (Grid 12) := box12077_11_gram5_run0Rows.map Grid.ofRows
private theorem box12077_11_gram5_run0_eq : (box12077_11_gram3_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_11_gram5_run0 := by decide +kernel

private theorem box12077_11_gram5_run : box12077_11_gram3_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_11_gram5_run0 :=
  box12077_11_gram5_run0_eq

private def box12077_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram5_run0 0 0 10 11 (-185380471069631) false).map Grid.toRows)
private def box12077_11_gram5_left : Option (Grid 12) := box12077_11_gram5_leftRows.map Grid.ofRows
private theorem box12077_11_gram5_left_eq : splitChild? row12077Orientation.signs box12077_11_gram5_run0 0 0 10 11 (-185380471069631) false = box12077_11_gram5_left := by decide +kernel

private def box12077_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram5_run0 0 0 10 11 (-185380471069631) true).map Grid.toRows)
private def box12077_11_gram5_right : Option (Grid 12) := box12077_11_gram5_rightRows.map Grid.ofRows
private theorem box12077_11_gram5_right_eq : splitChild? row12077Orientation.signs box12077_11_gram5_run0 0 0 10 11 (-185380471069631) true = box12077_11_gram5_right := by decide +kernel

private def box12077_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram5_left.bind (run row12077Orientation.signs 32 0xa641a6212130321061b921a991b8a1b7b1a7b1a4a1648164618361306398a9b7a1b7b194608497b38193b1739173403193b843b8b3a793b6a3b7b3a7a68484b9a9b8a6b8a3b8b4a8a3b7b3a7))).map Grid.toRows)
private def box12077_11_gram6_run0 : Option (Grid 12) := box12077_11_gram6_run0Rows.map Grid.ofRows
private theorem box12077_11_gram6_run0_eq : (box12077_11_gram5_left.bind (run row12077Orientation.signs 32 0xa641a6212130321061b921a991b8a1b7b1a7b1a4a1648164618361306398a9b7a1b7b194608497b38193b1739173403193b843b8b3a793b6a3b7b3a7a68484b9a9b8a6b8a3b8b4a8a3b7b3a7)) = box12077_11_gram6_run0 := by decide +kernel

private def box12077_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram6_run0.bind (run row12077Orientation.signs 6 0xa641a6212130321061b921a9))).map Grid.toRows)
private def box12077_11_gram6_run32 : Option (Grid 12) := box12077_11_gram6_run32Rows.map Grid.ofRows
private theorem box12077_11_gram6_run32_eq : (box12077_11_gram6_run0.bind (run row12077Orientation.signs 6 0xa641a6212130321061b921a9)) = box12077_11_gram6_run32 := by decide +kernel

private theorem box12077_11_gram6_run : box12077_11_gram5_left.bind (run row12077Orientation.signs 38 0xa641a6212130321061b921a991b8a1b7b1a7b1a4a1648164618361306398a9b7a1b7b194608497b38193b1739173403193b843b8b3a793b6a3b7b3a7a68484b9a9b8a6b8a3b8b4a8a3b7b3a7) = box12077_11_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xa641a6212130321061b921a991b8a1b7b1a7b1a4a1648164618361306398a9b7a1b7b194608497b38193b1739173403193b843b8b3a793b6a3b7b3a7a68484b9a9b8a6b8a3b8b4a8a3b7b3a7 box12077_11_gram6_run0_eq (box12077_11_gram6_run32_eq)

def box12077_11_gram6 : Tree 12 := .close 38 0xa641a6212130321061b921a991b8a1b7b1a7b1a4a1648164618361306398a9b7a1b7b194608497b38193b1739173403193b843b8b3a793b6a3b7b3a7a68484b9a9b8a6b8a3b8b4a8a3b7b3a7
private theorem box12077_11_gram6_checked : box12077_11_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram6_run (by decide +kernel)

private def box12077_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram5_right.bind (run row12077Orientation.signs 5 0x93b663b8b3a7a3b7b3a7))).map Grid.toRows)
private def box12077_11_gram7_run0 : Option (Grid 12) := box12077_11_gram7_run0Rows.map Grid.ofRows
private theorem box12077_11_gram7_run0_eq : (box12077_11_gram5_right.bind (run row12077Orientation.signs 5 0x93b663b8b3a7a3b7b3a7)) = box12077_11_gram7_run0 := by decide +kernel

private theorem box12077_11_gram7_run : box12077_11_gram5_right.bind (run row12077Orientation.signs 5 0x93b663b8b3a7a3b7b3a7) = box12077_11_gram7_run0 :=
  box12077_11_gram7_run0_eq

private def box12077_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram7_run0 0 0 8 10 (-137441661815782) false).map Grid.toRows)
private def box12077_11_gram7_left : Option (Grid 12) := box12077_11_gram7_leftRows.map Grid.ofRows
private theorem box12077_11_gram7_left_eq : splitChild? row12077Orientation.signs box12077_11_gram7_run0 0 0 8 10 (-137441661815782) false = box12077_11_gram7_left := by decide +kernel

private def box12077_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram7_run0 0 0 8 10 (-137441661815782) true).map Grid.toRows)
private def box12077_11_gram7_right : Option (Grid 12) := box12077_11_gram7_rightRows.map Grid.ofRows
private theorem box12077_11_gram7_right_eq : splitChild? row12077Orientation.signs box12077_11_gram7_run0 0 0 8 10 (-137441661815782) true = box12077_11_gram7_right := by decide +kernel

private def box12077_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram7_left.bind (run row12077Orientation.signs 32 0x4063603243613241403161302130432042b943b863986198b3a732a64286a685a6846084819365839173b26381634031613084b964b9a3b893b863b843b8b4a853a8a3b7b3a7a385a285))).map Grid.toRows)
private def box12077_11_gram8_run0 : Option (Grid 12) := box12077_11_gram8_run0Rows.map Grid.ofRows
private theorem box12077_11_gram8_run0_eq : (box12077_11_gram7_left.bind (run row12077Orientation.signs 32 0x4063603243613241403161302130432042b943b863986198b3a732a64286a685a6846084819365839173b26381634031613084b964b9a3b893b863b843b8b4a853a8a3b7b3a7a385a285)) = box12077_11_gram8_run0 := by decide +kernel

private def box12077_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram8_run0.bind (run row12077Orientation.signs 5 0x40636032436132414031))).map Grid.toRows)
private def box12077_11_gram8_run32 : Option (Grid 12) := box12077_11_gram8_run32Rows.map Grid.ofRows
private theorem box12077_11_gram8_run32_eq : (box12077_11_gram8_run0.bind (run row12077Orientation.signs 5 0x40636032436132414031)) = box12077_11_gram8_run32 := by decide +kernel

private theorem box12077_11_gram8_run : box12077_11_gram7_left.bind (run row12077Orientation.signs 37 0x4063603243613241403161302130432042b943b863986198b3a732a64286a685a6846084819365839173b26381634031613084b964b9a3b893b863b843b8b4a853a8a3b7b3a7a385a285) = box12077_11_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x4063603243613241403161302130432042b943b863986198b3a732a64286a685a6846084819365839173b26381634031613084b964b9a3b893b863b843b8b4a853a8a3b7b3a7a385a285 box12077_11_gram8_run0_eq (box12077_11_gram8_run32_eq)

def box12077_11_gram8 : Tree 12 := .close 37 0x4063603243613241403161302130432042b943b863986198b3a732a64286a685a6846084819365839173b26381634031613084b964b9a3b893b863b843b8b4a853a8a3b7b3a7a385a285
private theorem box12077_11_gram8_checked : box12077_11_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram8_run (by decide +kernel)

private def box12077_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram7_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_11_gram9_run0 : Option (Grid 12) := box12077_11_gram9_run0Rows.map Grid.ofRows
private theorem box12077_11_gram9_run0_eq : (box12077_11_gram7_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_11_gram9_run0 := by decide +kernel

private theorem box12077_11_gram9_run : box12077_11_gram7_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_11_gram9_run0 :=
  box12077_11_gram9_run0_eq

private def box12077_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram9_run0 0 0 10 11 (-173960149593593) false).map Grid.toRows)
private def box12077_11_gram9_left : Option (Grid 12) := box12077_11_gram9_leftRows.map Grid.ofRows
private theorem box12077_11_gram9_left_eq : splitChild? row12077Orientation.signs box12077_11_gram9_run0 0 0 10 11 (-173960149593593) false = box12077_11_gram9_left := by decide +kernel

private def box12077_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram9_run0 0 0 10 11 (-173960149593593) true).map Grid.toRows)
private def box12077_11_gram9_right : Option (Grid 12) := box12077_11_gram9_rightRows.map Grid.ofRows
private theorem box12077_11_gram9_right_eq : splitChild? row12077Orientation.signs box12077_11_gram9_run0 0 0 10 11 (-173960149593593) true = box12077_11_gram9_right := by decide +kernel

private def box12077_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram9_left.bind (run row12077Orientation.signs 32 0x321021a93298a1b792b6b28682a5b1a4b263a2632130321021a9a3b7a1b7b1a7a295b194a16491836183b17381636130639860848193a163403193b863b8b3a793a643a6b4a9a9b8a6b8a3b8a3b7))).map Grid.toRows)
private def box12077_11_gram10_run0 : Option (Grid 12) := box12077_11_gram10_run0Rows.map Grid.ofRows
private theorem box12077_11_gram10_run0_eq : (box12077_11_gram9_left.bind (run row12077Orientation.signs 32 0x321021a93298a1b792b6b28682a5b1a4b263a2632130321021a9a3b7a1b7b1a7a295b194a16491836183b17381636130639860848193a163403193b863b8b3a793a643a6b4a9a9b8a6b8a3b8a3b7)) = box12077_11_gram10_run0 := by decide +kernel

private def box12077_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram10_run0.bind (run row12077Orientation.signs 7 0x321021a93298a1b792b6b28682a5))).map Grid.toRows)
private def box12077_11_gram10_run32 : Option (Grid 12) := box12077_11_gram10_run32Rows.map Grid.ofRows
private theorem box12077_11_gram10_run32_eq : (box12077_11_gram10_run0.bind (run row12077Orientation.signs 7 0x321021a93298a1b792b6b28682a5)) = box12077_11_gram10_run32 := by decide +kernel

private theorem box12077_11_gram10_run : box12077_11_gram9_left.bind (run row12077Orientation.signs 39 0x321021a93298a1b792b6b28682a5b1a4b263a2632130321021a9a3b7a1b7b1a7a295b194a16491836183b17381636130639860848193a163403193b863b8b3a793a643a6b4a9a9b8a6b8a3b8a3b7) = box12077_11_gram10_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x321021a93298a1b792b6b28682a5b1a4b263a2632130321021a9a3b7a1b7b1a7a295b194a16491836183b17381636130639860848193a163403193b863b8b3a793a643a6b4a9a9b8a6b8a3b8a3b7 box12077_11_gram10_run0_eq (box12077_11_gram10_run32_eq)

def box12077_11_gram10 : Tree 12 := .close 39 0x321021a93298a1b792b6b28682a5b1a4b263a2632130321021a9a3b7a1b7b1a7a295b194a16491836183b17381636130639860848193a163403193b863b8b3a793a643a6b4a9a9b8a6b8a3b8a3b7
private theorem box12077_11_gram10_checked : box12077_11_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram10_run (by decide +kernel)

private def box12077_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram9_right.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a792b682b6b295a385a285b194a1945362b132913221303210219792b6b28693b5b2958295729591a22130321072a995b865b863b853b8b5a8b3a7219792b6b586b28672a965a882a6a295a68565a3b173a16397bab4a9a9b8a6b853a8))).map Grid.toRows)
private def box12077_11_gram11_run0 : Option (Grid 12) := box12077_11_gram11_run0Rows.map Grid.ofRows
private theorem box12077_11_gram11_run0_eq : (box12077_11_gram9_right.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a792b682b6b295a385a285b194a1945362b132913221303210219792b6b28693b5b2958295729591a22130321072a995b865b863b853b8b5a8b3a7219792b6b586b28672a965a882a6a295a68565a3b173a16397bab4a9a9b8a6b853a8)) = box12077_11_gram11_run0 := by decide +kernel

private def box12077_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram11_run0.bind (run row12077Orientation.signs 20 0x312021a932b8a1b7b3a7b1a792b682b6b295a385a285b194a1945362b132913221303210219792b6))).map Grid.toRows)
private def box12077_11_gram11_run32 : Option (Grid 12) := box12077_11_gram11_run32Rows.map Grid.ofRows
private theorem box12077_11_gram11_run32_eq : (box12077_11_gram11_run0.bind (run row12077Orientation.signs 20 0x312021a932b8a1b7b3a7b1a792b682b6b295a385a285b194a1945362b132913221303210219792b6)) = box12077_11_gram11_run32 := by decide +kernel

private theorem box12077_11_gram11_run : box12077_11_gram9_right.bind (run row12077Orientation.signs 52 0x312021a932b8a1b7b3a7b1a792b682b6b295a385a285b194a1945362b132913221303210219792b6b28693b5b2958295729591a22130321072a995b865b863b853b8b5a8b3a7219792b6b586b28672a965a882a6a295a68565a3b173a16397bab4a9a9b8a6b853a8) = box12077_11_gram11_run32 :=
  run_from_eq row12077Orientation.signs 32 20 0x312021a932b8a1b7b3a7b1a792b682b6b295a385a285b194a1945362b132913221303210219792b6b28693b5b2958295729591a22130321072a995b865b863b853b8b5a8b3a7219792b6b586b28672a965a882a6a295a68565a3b173a16397bab4a9a9b8a6b853a8 box12077_11_gram11_run0_eq (box12077_11_gram11_run32_eq)

def box12077_11_gram11 : Tree 12 := .close 52 0x312021a932b8a1b7b3a7b1a792b682b6b295a385a285b194a1945362b132913221303210219792b6b28693b5b2958295729591a22130321072a995b865b863b853b8b5a8b3a7219792b6b586b28672a965a882a6a295a68565a3b173a16397bab4a9a9b8a6b853a8
private theorem box12077_11_gram11_checked : box12077_11_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram11_run (by decide +kernel)

def box12077_11_gram9 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-173960149593593) box12077_11_gram10 box12077_11_gram11
private theorem box12077_11_gram9_checked : box12077_11_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram9_run box12077_11_gram9_left_eq box12077_11_gram9_right_eq box12077_11_gram10_checked box12077_11_gram11_checked

def box12077_11_gram7 : Tree 12 := .split 5 0x93b663b8b3a7a3b7b3a7 8 10 (-137441661815782) box12077_11_gram8 box12077_11_gram9
private theorem box12077_11_gram7_checked : box12077_11_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram7_run box12077_11_gram7_left_eq box12077_11_gram7_right_eq box12077_11_gram8_checked box12077_11_gram9_checked

def box12077_11_gram5 : Tree 12 := .split 1 0xa285 10 11 (-185380471069631) box12077_11_gram6 box12077_11_gram7
private theorem box12077_11_gram5_checked : box12077_11_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram5_run box12077_11_gram5_left_eq box12077_11_gram5_right_eq box12077_11_gram6_checked box12077_11_gram7_checked

def box12077_11_gram3 : Tree 12 := .split 3 0x84b9a3b8b4a8 8 10 (-159830800097918) box12077_11_gram4 box12077_11_gram5
private theorem box12077_11_gram3_checked : box12077_11_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram3_run box12077_11_gram3_left_eq box12077_11_gram3_right_eq box12077_11_gram4_checked box12077_11_gram5_checked

private theorem box12077_11_gram12_run : box12077_11_gram2_right.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram2_right :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram2_right

private def box12077_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram2_right 0 0 8 10 (-159830800097918) false).map Grid.toRows)
private def box12077_11_gram12_left : Option (Grid 12) := box12077_11_gram12_leftRows.map Grid.ofRows
private theorem box12077_11_gram12_left_eq : splitChild? row12077Orientation.signs box12077_11_gram2_right 0 0 8 10 (-159830800097918) false = box12077_11_gram12_left := by decide +kernel

private def box12077_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram2_right 0 0 8 10 (-159830800097918) true).map Grid.toRows)
private def box12077_11_gram12_right : Option (Grid 12) := box12077_11_gram12_rightRows.map Grid.ofRows
private theorem box12077_11_gram12_right_eq : splitChild? row12077Orientation.signs box12077_11_gram2_right 0 0 8 10 (-159830800097918) true = box12077_11_gram12_right := by decide +kernel

private def box12077_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram12_left.bind (run row12077Orientation.signs 32 0x329882a5a285a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a385a285a6849184a16381636130a6b984b964b9a9b863b8b4a853a8b3a782a5a385a285))).map Grid.toRows)
private def box12077_11_gram13_run0 : Option (Grid 12) := box12077_11_gram13_run0Rows.map Grid.ofRows
private theorem box12077_11_gram13_run0_eq : (box12077_11_gram12_left.bind (run row12077Orientation.signs 32 0x329882a5a285a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a385a285a6849184a16381636130a6b984b964b9a9b863b8b4a853a8b3a782a5a385a285)) = box12077_11_gram13_run0 := by decide +kernel

private def box12077_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram13_run0.bind (run row12077Orientation.signs 7 0x329882a5a285a28482b3b2634263))).map Grid.toRows)
private def box12077_11_gram13_run32 : Option (Grid 12) := box12077_11_gram13_run32Rows.map Grid.ofRows
private theorem box12077_11_gram13_run32_eq : (box12077_11_gram13_run0.bind (run row12077Orientation.signs 7 0x329882a5a285a28482b3b2634263)) = box12077_11_gram13_run32 := by decide +kernel

private theorem box12077_11_gram13_run : box12077_11_gram12_left.bind (run row12077Orientation.signs 39 0x329882a5a285a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a385a285a6849184a16381636130a6b984b964b9a9b863b8b4a853a8b3a782a5a385a285) = box12077_11_gram13_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x329882a5a285a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a385a285a6849184a16381636130a6b984b964b9a9b863b8b4a853a8b3a782a5a385a285 box12077_11_gram13_run0_eq (box12077_11_gram13_run32_eq)

def box12077_11_gram13 : Tree 12 := .close 39 0x329882a5a285a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a385a285a6849184a16381636130a6b984b964b9a9b863b8b4a853a8b3a782a5a385a285
private theorem box12077_11_gram13_checked : box12077_11_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram13_run (by decide +kernel)

private def box12077_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram12_right.bind (run row12077Orientation.signs 3 0xa685a385a285))).map Grid.toRows)
private def box12077_11_gram14_run0 : Option (Grid 12) := box12077_11_gram14_run0Rows.map Grid.ofRows
private theorem box12077_11_gram14_run0_eq : (box12077_11_gram12_right.bind (run row12077Orientation.signs 3 0xa685a385a285)) = box12077_11_gram14_run0 := by decide +kernel

private theorem box12077_11_gram14_run : box12077_11_gram12_right.bind (run row12077Orientation.signs 3 0xa685a385a285) = box12077_11_gram14_run0 :=
  box12077_11_gram14_run0_eq

private def box12077_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram14_run0 0 0 10 11 (-139699185165479) false).map Grid.toRows)
private def box12077_11_gram14_left : Option (Grid 12) := box12077_11_gram14_leftRows.map Grid.ofRows
private theorem box12077_11_gram14_left_eq : splitChild? row12077Orientation.signs box12077_11_gram14_run0 0 0 10 11 (-139699185165479) false = box12077_11_gram14_left := by decide +kernel

private def box12077_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram14_run0 0 0 10 11 (-139699185165479) true).map Grid.toRows)
private def box12077_11_gram14_right : Option (Grid 12) := box12077_11_gram14_rightRows.map Grid.ofRows
private theorem box12077_11_gram14_right_eq : splitChild? row12077Orientation.signs box12077_11_gram14_run0 0 0 10 11 (-139699185165479) true = box12077_11_gram14_right := by decide +kernel

private def box12077_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7))).map Grid.toRows)
private def box12077_11_gram15_run0 : Option (Grid 12) := box12077_11_gram15_run0Rows.map Grid.ofRows
private theorem box12077_11_gram15_run0_eq : (box12077_11_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7)) = box12077_11_gram15_run0 := by decide +kernel

private theorem box12077_11_gram15_run : box12077_11_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7) = box12077_11_gram15_run0 :=
  box12077_11_gram15_run0_eq

private def box12077_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram15_run0 0 0 8 10 (-137441661815782) false).map Grid.toRows)
private def box12077_11_gram15_left : Option (Grid 12) := box12077_11_gram15_leftRows.map Grid.ofRows
private theorem box12077_11_gram15_left_eq : splitChild? row12077Orientation.signs box12077_11_gram15_run0 0 0 8 10 (-137441661815782) false = box12077_11_gram15_left := by decide +kernel

private def box12077_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram15_run0 0 0 8 10 (-137441661815782) true).map Grid.toRows)
private def box12077_11_gram15_right : Option (Grid 12) := box12077_11_gram15_rightRows.map Grid.ofRows
private theorem box12077_11_gram15_right_eq : splitChild? row12077Orientation.signs box12077_11_gram15_run0 0 0 8 10 (-137441661815782) true = box12077_11_gram15_right := by decide +kernel

private def box12077_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram15_left.bind (run row12077Orientation.signs 24 0x31203298219792b682b6b286b2958295729572a995b893b8b5a89385b5a3b58397baa9b8a3b853a8b3a782a5a385a285))).map Grid.toRows)
private def box12077_11_gram16_run0 : Option (Grid 12) := box12077_11_gram16_run0Rows.map Grid.ofRows
private theorem box12077_11_gram16_run0_eq : (box12077_11_gram15_left.bind (run row12077Orientation.signs 24 0x31203298219792b682b6b286b2958295729572a995b893b8b5a89385b5a3b58397baa9b8a3b853a8b3a782a5a385a285)) = box12077_11_gram16_run0 := by decide +kernel

private theorem box12077_11_gram16_run : box12077_11_gram15_left.bind (run row12077Orientation.signs 24 0x31203298219792b682b6b286b2958295729572a995b893b8b5a89385b5a3b58397baa9b8a3b853a8b3a782a5a385a285) = box12077_11_gram16_run0 :=
  box12077_11_gram16_run0_eq

def box12077_11_gram16 : Tree 12 := .close 24 0x31203298219792b682b6b286b2958295729572a995b893b8b5a89385b5a3b58397baa9b8a3b853a8b3a782a5a385a285
private theorem box12077_11_gram16_checked : box12077_11_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram16_run (by decide +kernel)

private def box12077_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram15_right.bind (run row12077Orientation.signs 31 0x312032a8a3b7219792b682b6b286a8b597b5b295a29582957295ba8575a972a995b8b5a892b6b586b286658275a882a6a68565a397ba87baa9b8a6b853a8))).map Grid.toRows)
private def box12077_11_gram17_run0 : Option (Grid 12) := box12077_11_gram17_run0Rows.map Grid.ofRows
private theorem box12077_11_gram17_run0_eq : (box12077_11_gram15_right.bind (run row12077Orientation.signs 31 0x312032a8a3b7219792b682b6b286a8b597b5b295a29582957295ba8575a972a995b8b5a892b6b586b286658275a882a6a68565a397ba87baa9b8a6b853a8)) = box12077_11_gram17_run0 := by decide +kernel

private theorem box12077_11_gram17_run : box12077_11_gram15_right.bind (run row12077Orientation.signs 31 0x312032a8a3b7219792b682b6b286a8b597b5b295a29582957295ba8575a972a995b8b5a892b6b586b286658275a882a6a68565a397ba87baa9b8a6b853a8) = box12077_11_gram17_run0 :=
  box12077_11_gram17_run0_eq

def box12077_11_gram17 : Tree 12 := .close 31 0x312032a8a3b7219792b682b6b286a8b597b5b295a29582957295ba8575a972a995b8b5a892b6b586b286658275a882a6a68565a397ba87baa9b8a6b853a8
private theorem box12077_11_gram17_checked : box12077_11_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram17_run (by decide +kernel)

def box12077_11_gram15 : Tree 12 := .split 3 0xa6b9a9b8a3b7 8 10 (-137441661815782) box12077_11_gram16 box12077_11_gram17
private theorem box12077_11_gram15_checked : box12077_11_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram15_run box12077_11_gram15_left_eq box12077_11_gram15_right_eq box12077_11_gram16_checked box12077_11_gram17_checked

private def box12077_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_11_gram18_run0 : Option (Grid 12) := box12077_11_gram18_run0Rows.map Grid.ofRows
private theorem box12077_11_gram18_run0_eq : (box12077_11_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8)) = box12077_11_gram18_run0 := by decide +kernel

private theorem box12077_11_gram18_run : box12077_11_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8) = box12077_11_gram18_run0 :=
  box12077_11_gram18_run0_eq

def box12077_11_gram18 : Tree 12 := .close 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8
private theorem box12077_11_gram18_checked : box12077_11_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram18_run (by decide +kernel)

def box12077_11_gram14 : Tree 12 := .split 3 0xa685a385a285 10 11 (-139699185165479) box12077_11_gram15 box12077_11_gram18
private theorem box12077_11_gram14_checked : box12077_11_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram14_run box12077_11_gram14_left_eq box12077_11_gram14_right_eq box12077_11_gram15_checked box12077_11_gram18_checked

def box12077_11_gram12 : Tree 12 := .split 0 0x0 8 10 (-159830800097918) box12077_11_gram13 box12077_11_gram14
private theorem box12077_11_gram12_checked : box12077_11_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram12_run box12077_11_gram12_left_eq box12077_11_gram12_right_eq box12077_11_gram13_checked box12077_11_gram14_checked

def box12077_11_gram2 : Tree 12 := .split 1 0x84a5 10 11 (-162539828117555) box12077_11_gram3 box12077_11_gram12
theorem box12077_11_gram2_checked : box12077_11_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram2_run box12077_11_gram2_left_eq box12077_11_gram2_right_eq box12077_11_gram3_checked box12077_11_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

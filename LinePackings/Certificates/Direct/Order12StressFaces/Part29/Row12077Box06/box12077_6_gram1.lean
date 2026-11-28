module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.Bounds

/-! # Gram checks for row 12077 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_6_gram1_run0 : Option (Grid 12) := box12077_6_gram1_run0Rows.map Grid.ofRows
private theorem box12077_6_gram1_run0_eq : (box12077_6_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_6_gram1_run0 := by decide +kernel

private theorem box12077_6_gram1_run : box12077_6_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_6_gram1_run0 :=
  box12077_6_gram1_run0_eq

private def box12077_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram1_run0 0 0 10 11 (-113219021286511) false).map Grid.toRows)
private def box12077_6_gram1_left : Option (Grid 12) := box12077_6_gram1_leftRows.map Grid.ofRows
private theorem box12077_6_gram1_left_eq : splitChild? row12077Orientation.signs box12077_6_gram1_run0 0 0 10 11 (-113219021286511) false = box12077_6_gram1_left := by decide +kernel

private def box12077_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram1_run0 0 0 10 11 (-113219021286511) true).map Grid.toRows)
private def box12077_6_gram1_right : Option (Grid 12) := box12077_6_gram1_rightRows.map Grid.ofRows
private theorem box12077_6_gram1_right_eq : splitChild? row12077Orientation.signs box12077_6_gram1_run0 0 0 10 11 (-113219021286511) true = box12077_6_gram1_right := by decide +kernel

private def box12077_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_6_gram2_run0 : Option (Grid 12) := box12077_6_gram2_run0Rows.map Grid.ofRows
private theorem box12077_6_gram2_run0_eq : (box12077_6_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_6_gram2_run0 := by decide +kernel

private theorem box12077_6_gram2_run : box12077_6_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_6_gram2_run0 :=
  box12077_6_gram2_run0_eq

private def box12077_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram2_run0 0 0 8 10 (-159796477886777) false).map Grid.toRows)
private def box12077_6_gram2_left : Option (Grid 12) := box12077_6_gram2_leftRows.map Grid.ofRows
private theorem box12077_6_gram2_left_eq : splitChild? row12077Orientation.signs box12077_6_gram2_run0 0 0 8 10 (-159796477886777) false = box12077_6_gram2_left := by decide +kernel

private def box12077_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram2_run0 0 0 8 10 (-159796477886777) true).map Grid.toRows)
private def box12077_6_gram2_right : Option (Grid 12) := box12077_6_gram2_rightRows.map Grid.ofRows
private theorem box12077_6_gram2_right_eq : splitChild? row12077Orientation.signs box12077_6_gram2_run0 0 0 8 10 (-159796477886777) true = box12077_6_gram2_right := by decide +kernel

private def box12077_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram2_left.bind (run row12077Orientation.signs 32 0xa9212130321021a992b632a6a285b263a16391a2a36261302130321021a96398b3a7ba9797b3a16391a260323260613093b86398b3a793b6b28682a5a385a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a7a295a985a385a684))).map Grid.toRows)
private def box12077_6_gram3_run0 : Option (Grid 12) := box12077_6_gram3_run0Rows.map Grid.ofRows
private theorem box12077_6_gram3_run0_eq : (box12077_6_gram2_left.bind (run row12077Orientation.signs 32 0xa9212130321021a992b632a6a285b263a16391a2a36261302130321021a96398b3a7ba9797b3a16391a260323260613093b86398b3a793b6b28682a5a385a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a7a295a985a385a684)) = box12077_6_gram3_run0 := by decide +kernel

private def box12077_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram3_run0.bind (run row12077Orientation.signs 16 0xa9212130321021a992b632a6a285b263a16391a2a36261302130321021a96398))).map Grid.toRows)
private def box12077_6_gram3_run32 : Option (Grid 12) := box12077_6_gram3_run32Rows.map Grid.ofRows
private theorem box12077_6_gram3_run32_eq : (box12077_6_gram3_run0.bind (run row12077Orientation.signs 16 0xa9212130321021a992b632a6a285b263a16391a2a36261302130321021a96398)) = box12077_6_gram3_run32 := by decide +kernel

private theorem box12077_6_gram3_run : box12077_6_gram2_left.bind (run row12077Orientation.signs 48 0xa9212130321021a992b632a6a285b263a16391a2a36261302130321021a96398b3a7ba9797b3a16391a260323260613093b86398b3a793b6b28682a5a385a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a7a295a985a385a684) = box12077_6_gram3_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0xa9212130321021a992b632a6a285b263a16391a2a36261302130321021a96398b3a7ba9797b3a16391a260323260613093b86398b3a793b6b28682a5a385a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a7a295a985a385a684 box12077_6_gram3_run0_eq (box12077_6_gram3_run32_eq)

def box12077_6_gram3 : Tree 12 := .close 48 0xa9212130321021a992b632a6a285b263a16391a2a36261302130321021a96398b3a7ba9797b3a16391a260323260613093b86398b3a793b6b28682a5a385a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a7a295a985a385a684
private theorem box12077_6_gram3_checked : box12077_6_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram3_run (by decide +kernel)

private def box12077_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram2_right.bind (run row12077Orientation.signs 3 0x84a6a685a385))).map Grid.toRows)
private def box12077_6_gram4_run0 : Option (Grid 12) := box12077_6_gram4_run0Rows.map Grid.ofRows
private theorem box12077_6_gram4_run0_eq : (box12077_6_gram2_right.bind (run row12077Orientation.signs 3 0x84a6a685a385)) = box12077_6_gram4_run0 := by decide +kernel

private theorem box12077_6_gram4_run : box12077_6_gram2_right.bind (run row12077Orientation.signs 3 0x84a6a685a385) = box12077_6_gram4_run0 :=
  box12077_6_gram4_run0_eq

private def box12077_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram4_run0 0 0 10 11 (-159796477886777) false).map Grid.toRows)
private def box12077_6_gram4_left : Option (Grid 12) := box12077_6_gram4_leftRows.map Grid.ofRows
private theorem box12077_6_gram4_left_eq : splitChild? row12077Orientation.signs box12077_6_gram4_run0 0 0 10 11 (-159796477886777) false = box12077_6_gram4_left := by decide +kernel

private def box12077_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram4_run0 0 0 10 11 (-159796477886777) true).map Grid.toRows)
private def box12077_6_gram4_right : Option (Grid 12) := box12077_6_gram4_rightRows.map Grid.ofRows
private theorem box12077_6_gram4_right_eq : splitChild? row12077Orientation.signs box12077_6_gram4_run0 0 0 10 11 (-159796477886777) true = box12077_6_gram4_right := by decide +kernel

private def box12077_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7))).map Grid.toRows)
private def box12077_6_gram5_run0 : Option (Grid 12) := box12077_6_gram5_run0Rows.map Grid.ofRows
private theorem box12077_6_gram5_run0_eq : (box12077_6_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7)) = box12077_6_gram5_run0 := by decide +kernel

private theorem box12077_6_gram5_run : box12077_6_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7) = box12077_6_gram5_run0 :=
  box12077_6_gram5_run0_eq

private def box12077_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram5_run0 0 0 8 10 (-136507749586644) false).map Grid.toRows)
private def box12077_6_gram5_left : Option (Grid 12) := box12077_6_gram5_leftRows.map Grid.ofRows
private theorem box12077_6_gram5_left_eq : splitChild? row12077Orientation.signs box12077_6_gram5_run0 0 0 8 10 (-136507749586644) false = box12077_6_gram5_left := by decide +kernel

private def box12077_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram5_run0 0 0 8 10 (-136507749586644) true).map Grid.toRows)
private def box12077_6_gram5_right : Option (Grid 12) := box12077_6_gram5_rightRows.map Grid.ofRows
private theorem box12077_6_gram5_right_eq : splitChild? row12077Orientation.signs box12077_6_gram5_run0 0 0 8 10 (-136507749586644) true = box12077_6_gram5_right := by decide +kernel

private def box12077_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285))).map Grid.toRows)
private def box12077_6_gram6_run0 : Option (Grid 12) := box12077_6_gram6_run0Rows.map Grid.ofRows
private theorem box12077_6_gram6_run0_eq : (box12077_6_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285)) = box12077_6_gram6_run0 := by decide +kernel

private theorem box12077_6_gram6_run : box12077_6_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285) = box12077_6_gram6_run0 :=
  box12077_6_gram6_run0_eq

def box12077_6_gram6 : Tree 12 := .close 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285
private theorem box12077_6_gram6_checked : box12077_6_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram6_run (by decide +kernel)

private theorem box12077_6_gram7_run : box12077_6_gram5_right.bind (run row12077Orientation.signs 0 0x0) = box12077_6_gram5_right :=
  run_from_zero row12077Orientation.signs 0 box12077_6_gram5_right

private def box12077_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram5_right 0 0 10 11 (-183085206186910) false).map Grid.toRows)
private def box12077_6_gram7_left : Option (Grid 12) := box12077_6_gram7_leftRows.map Grid.ofRows
private theorem box12077_6_gram7_left_eq : splitChild? row12077Orientation.signs box12077_6_gram5_right 0 0 10 11 (-183085206186910) false = box12077_6_gram7_left := by decide +kernel

private def box12077_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram5_right 0 0 10 11 (-183085206186910) true).map Grid.toRows)
private def box12077_6_gram7_right : Option (Grid 12) := box12077_6_gram7_rightRows.map Grid.ofRows
private theorem box12077_6_gram7_right_eq : splitChild? row12077Orientation.signs box12077_6_gram5_right 0 0 10 11 (-183085206186910) true = box12077_6_gram7_right := by decide +kernel

private def box12077_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram7_left.bind (run row12077Orientation.signs 32 0xa64161b96198a1b7b1a7b1946174a16476b391836183b173816361306398a194608481939173403193b8a9b7b3a793b6a3b7b3a7a68497ba74ba84b9a9b8a6b8a3b8b4a8))).map Grid.toRows)
private def box12077_6_gram8_run0 : Option (Grid 12) := box12077_6_gram8_run0Rows.map Grid.ofRows
private theorem box12077_6_gram8_run0_eq : (box12077_6_gram7_left.bind (run row12077Orientation.signs 32 0xa64161b96198a1b7b1a7b1946174a16476b391836183b173816361306398a194608481939173403193b8a9b7b3a793b6a3b7b3a7a68497ba74ba84b9a9b8a6b8a3b8b4a8)) = box12077_6_gram8_run0 := by decide +kernel

private def box12077_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram8_run0.bind (run row12077Orientation.signs 2 0xa64161b9))).map Grid.toRows)
private def box12077_6_gram8_run32 : Option (Grid 12) := box12077_6_gram8_run32Rows.map Grid.ofRows
private theorem box12077_6_gram8_run32_eq : (box12077_6_gram8_run0.bind (run row12077Orientation.signs 2 0xa64161b9)) = box12077_6_gram8_run32 := by decide +kernel

private theorem box12077_6_gram8_run : box12077_6_gram7_left.bind (run row12077Orientation.signs 34 0xa64161b96198a1b7b1a7b1946174a16476b391836183b173816361306398a194608481939173403193b8a9b7b3a793b6a3b7b3a7a68497ba74ba84b9a9b8a6b8a3b8b4a8) = box12077_6_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 2 0xa64161b96198a1b7b1a7b1946174a16476b391836183b173816361306398a194608481939173403193b8a9b7b3a793b6a3b7b3a7a68497ba74ba84b9a9b8a6b8a3b8b4a8 box12077_6_gram8_run0_eq (box12077_6_gram8_run32_eq)

def box12077_6_gram8 : Tree 12 := .close 34 0xa64161b96198a1b7b1a7b1946174a16476b391836183b173816361306398a194608481939173403193b8a9b7b3a793b6a3b7b3a7a68497ba74ba84b9a9b8a6b8a3b8b4a8
private theorem box12077_6_gram8_checked : box12077_6_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram8_run (by decide +kernel)

private def box12077_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram7_right.bind (run row12077Orientation.signs 32 0x321021a932b8a9b7a1b7b3a7a385b194a1945362b132913297212130321032a8a3b7219792b682b693b5b2957295a285b17391a22130321072a9b3a7219792b6b286b29582957295a285826595b865b8b5a8b58665a865a372a9a6b875a897ba87baa6b9b4a9a9b853a8))).map Grid.toRows)
private def box12077_6_gram9_run0 : Option (Grid 12) := box12077_6_gram9_run0Rows.map Grid.ofRows
private theorem box12077_6_gram9_run0_eq : (box12077_6_gram7_right.bind (run row12077Orientation.signs 32 0x321021a932b8a9b7a1b7b3a7a385b194a1945362b132913297212130321032a8a3b7219792b682b693b5b2957295a285b17391a22130321072a9b3a7219792b6b286b29582957295a285826595b865b8b5a8b58665a865a372a9a6b875a897ba87baa6b9b4a9a9b853a8)) = box12077_6_gram9_run0 := by decide +kernel

private def box12077_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram9_run0.bind (run row12077Orientation.signs 21 0x321021a932b8a9b7a1b7b3a7a385b194a1945362b132913297212130321032a8a3b7219792b682b693b5))).map Grid.toRows)
private def box12077_6_gram9_run32 : Option (Grid 12) := box12077_6_gram9_run32Rows.map Grid.ofRows
private theorem box12077_6_gram9_run32_eq : (box12077_6_gram9_run0.bind (run row12077Orientation.signs 21 0x321021a932b8a9b7a1b7b3a7a385b194a1945362b132913297212130321032a8a3b7219792b682b693b5)) = box12077_6_gram9_run32 := by decide +kernel

private theorem box12077_6_gram9_run : box12077_6_gram7_right.bind (run row12077Orientation.signs 53 0x321021a932b8a9b7a1b7b3a7a385b194a1945362b132913297212130321032a8a3b7219792b682b693b5b2957295a285b17391a22130321072a9b3a7219792b6b286b29582957295a285826595b865b8b5a8b58665a865a372a9a6b875a897ba87baa6b9b4a9a9b853a8) = box12077_6_gram9_run32 :=
  run_from_eq row12077Orientation.signs 32 21 0x321021a932b8a9b7a1b7b3a7a385b194a1945362b132913297212130321032a8a3b7219792b682b693b5b2957295a285b17391a22130321072a9b3a7219792b6b286b29582957295a285826595b865b8b5a8b58665a865a372a9a6b875a897ba87baa6b9b4a9a9b853a8 box12077_6_gram9_run0_eq (box12077_6_gram9_run32_eq)

def box12077_6_gram9 : Tree 12 := .close 53 0x321021a932b8a9b7a1b7b3a7a385b194a1945362b132913297212130321032a8a3b7219792b682b693b5b2957295a285b17391a22130321072a9b3a7219792b6b286b29582957295a285826595b865b8b5a8b58665a865a372a9a6b875a897ba87baa6b9b4a9a9b853a8
private theorem box12077_6_gram9_checked : box12077_6_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram9_run (by decide +kernel)

def box12077_6_gram7 : Tree 12 := .split 0 0x0 10 11 (-183085206186910) box12077_6_gram8 box12077_6_gram9
private theorem box12077_6_gram7_checked : box12077_6_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram7_run box12077_6_gram7_left_eq box12077_6_gram7_right_eq box12077_6_gram8_checked box12077_6_gram9_checked

def box12077_6_gram5 : Tree 12 := .split 2 0xa3b7b3a7 8 10 (-136507749586644) box12077_6_gram6 box12077_6_gram7
private theorem box12077_6_gram5_checked : box12077_6_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram5_run box12077_6_gram5_left_eq box12077_6_gram5_right_eq box12077_6_gram6_checked box12077_6_gram7_checked

private def box12077_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram10_run0 : Option (Grid 12) := box12077_6_gram10_run0Rows.map Grid.ofRows
private theorem box12077_6_gram10_run0_eq : (box12077_6_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_6_gram10_run0 := by decide +kernel

private theorem box12077_6_gram10_run : box12077_6_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_6_gram10_run0 :=
  box12077_6_gram10_run0_eq

private def box12077_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram10_run0 0 0 8 10 (-136507749586644) false).map Grid.toRows)
private def box12077_6_gram10_left : Option (Grid 12) := box12077_6_gram10_leftRows.map Grid.ofRows
private theorem box12077_6_gram10_left_eq : splitChild? row12077Orientation.signs box12077_6_gram10_run0 0 0 8 10 (-136507749586644) false = box12077_6_gram10_left := by decide +kernel

private def box12077_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram10_run0 0 0 8 10 (-136507749586644) true).map Grid.toRows)
private def box12077_6_gram10_right : Option (Grid 12) := box12077_6_gram10_rightRows.map Grid.ofRows
private theorem box12077_6_gram10_right_eq : splitChild? row12077Orientation.signs box12077_6_gram10_run0 0 0 8 10 (-136507749586644) true = box12077_6_gram10_right := by decide +kernel

private def box12077_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram10_left.bind (run row12077Orientation.signs 16 0x816361306398b28693b875a893b682b687b3a6b9b2a9a9b8b3a782a5a385a285))).map Grid.toRows)
private def box12077_6_gram11_run0 : Option (Grid 12) := box12077_6_gram11_run0Rows.map Grid.ofRows
private theorem box12077_6_gram11_run0_eq : (box12077_6_gram10_left.bind (run row12077Orientation.signs 16 0x816361306398b28693b875a893b682b687b3a6b9b2a9a9b8b3a782a5a385a285)) = box12077_6_gram11_run0 := by decide +kernel

private theorem box12077_6_gram11_run : box12077_6_gram10_left.bind (run row12077Orientation.signs 16 0x816361306398b28693b875a893b682b687b3a6b9b2a9a9b8b3a782a5a385a285) = box12077_6_gram11_run0 :=
  box12077_6_gram11_run0_eq

private def box12077_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram11_run0 0 0 10 11 (-136507749586644) false).map Grid.toRows)
private def box12077_6_gram11_left : Option (Grid 12) := box12077_6_gram11_leftRows.map Grid.ofRows
private theorem box12077_6_gram11_left_eq : splitChild? row12077Orientation.signs box12077_6_gram11_run0 0 0 10 11 (-136507749586644) false = box12077_6_gram11_left := by decide +kernel

private def box12077_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram11_run0 0 0 10 11 (-136507749586644) true).map Grid.toRows)
private def box12077_6_gram11_right : Option (Grid 12) := box12077_6_gram11_rightRows.map Grid.ofRows
private theorem box12077_6_gram11_right_eq : splitChild? row12077Orientation.signs box12077_6_gram11_run0 0 0 10 11 (-136507749586644) true = box12077_6_gram11_right := by decide +kernel

private def box12077_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram11_left.bind (run row12077Orientation.signs 17 0x321021b882a632a6a685b194819365839183b173b4a9a6b8a3b893b853a8a3b7b3a7))).map Grid.toRows)
private def box12077_6_gram12_run0 : Option (Grid 12) := box12077_6_gram12_run0Rows.map Grid.ofRows
private theorem box12077_6_gram12_run0_eq : (box12077_6_gram11_left.bind (run row12077Orientation.signs 17 0x321021b882a632a6a685b194819365839183b173b4a9a6b8a3b893b853a8a3b7b3a7)) = box12077_6_gram12_run0 := by decide +kernel

private theorem box12077_6_gram12_run : box12077_6_gram11_left.bind (run row12077Orientation.signs 17 0x321021b882a632a6a685b194819365839183b173b4a9a6b8a3b893b853a8a3b7b3a7) = box12077_6_gram12_run0 :=
  box12077_6_gram12_run0_eq

def box12077_6_gram12 : Tree 12 := .close 17 0x321021b882a632a6a685b194819365839183b173b4a9a6b8a3b893b853a8a3b7b3a7
private theorem box12077_6_gram12_checked : box12077_6_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram12_run (by decide +kernel)

private def box12077_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram11_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7))).map Grid.toRows)
private def box12077_6_gram13_run0 : Option (Grid 12) := box12077_6_gram13_run0Rows.map Grid.ofRows
private theorem box12077_6_gram13_run0_eq : (box12077_6_gram11_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7)) = box12077_6_gram13_run0 := by decide +kernel

private theorem box12077_6_gram13_run : box12077_6_gram11_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7) = box12077_6_gram13_run0 :=
  box12077_6_gram13_run0_eq

def box12077_6_gram13 : Tree 12 := .close 3 0xa5b8b5a8b5a7
private theorem box12077_6_gram13_checked : box12077_6_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram13_run (by decide +kernel)

def box12077_6_gram11 : Tree 12 := .split 16 0x816361306398b28693b875a893b682b687b3a6b9b2a9a9b8b3a782a5a385a285 10 11 (-136507749586644) box12077_6_gram12 box12077_6_gram13
private theorem box12077_6_gram11_checked : box12077_6_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram11_run box12077_6_gram11_left_eq box12077_6_gram11_right_eq box12077_6_gram12_checked box12077_6_gram13_checked

private def box12077_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram10_right.bind (run row12077Orientation.signs 6 0xa8b6ba86a685658282a6a6b8))).map Grid.toRows)
private def box12077_6_gram14_run0 : Option (Grid 12) := box12077_6_gram14_run0Rows.map Grid.ofRows
private theorem box12077_6_gram14_run0_eq : (box12077_6_gram10_right.bind (run row12077Orientation.signs 6 0xa8b6ba86a685658282a6a6b8)) = box12077_6_gram14_run0 := by decide +kernel

private theorem box12077_6_gram14_run : box12077_6_gram10_right.bind (run row12077Orientation.signs 6 0xa8b6ba86a685658282a6a6b8) = box12077_6_gram14_run0 :=
  box12077_6_gram14_run0_eq

def box12077_6_gram14 : Tree 12 := .close 6 0xa8b6ba86a685658282a6a6b8
private theorem box12077_6_gram14_checked : box12077_6_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram14_run (by decide +kernel)

def box12077_6_gram10 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-136507749586644) box12077_6_gram11 box12077_6_gram14
private theorem box12077_6_gram10_checked : box12077_6_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram10_run box12077_6_gram10_left_eq box12077_6_gram10_right_eq box12077_6_gram11_checked box12077_6_gram14_checked

def box12077_6_gram4 : Tree 12 := .split 3 0x84a6a685a385 10 11 (-159796477886777) box12077_6_gram5 box12077_6_gram10
private theorem box12077_6_gram4_checked : box12077_6_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram4_run box12077_6_gram4_left_eq box12077_6_gram4_right_eq box12077_6_gram5_checked box12077_6_gram10_checked

def box12077_6_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-159796477886777) box12077_6_gram3 box12077_6_gram4
private theorem box12077_6_gram2_checked : box12077_6_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram2_run box12077_6_gram2_left_eq box12077_6_gram2_right_eq box12077_6_gram3_checked box12077_6_gram4_checked

private def box12077_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram1_right.bind (run row12077Orientation.signs 32 0xa68565a26582a652a8b9a6b9a2b9a9b8a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a992b682b6b286a295b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_6_gram15_run0 : Option (Grid 12) := box12077_6_gram15_run0Rows.map Grid.ofRows
private theorem box12077_6_gram15_run0_eq : (box12077_6_gram1_right.bind (run row12077Orientation.signs 32 0xa68565a26582a652a8b9a6b9a2b9a9b8a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a992b682b6b286a295b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8)) = box12077_6_gram15_run0 := by decide +kernel

private theorem box12077_6_gram15_run : box12077_6_gram1_right.bind (run row12077Orientation.signs 32 0xa68565a26582a652a8b9a6b9a2b9a9b8a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a992b682b6b286a295b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8) = box12077_6_gram15_run0 :=
  box12077_6_gram15_run0_eq

def box12077_6_gram15 : Tree 12 := .close 32 0xa68565a26582a652a8b9a6b9a2b9a9b8a9b682b6a8b5ba85a685b5926582a8b9a6b9b2a992b682b6b286a295b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8
private theorem box12077_6_gram15_checked : box12077_6_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram15_run (by decide +kernel)

def box12077_6_gram1 : Tree 12 := .split 1 0xa285 10 11 (-113219021286511) box12077_6_gram2 box12077_6_gram15
theorem box12077_6_gram1_checked : box12077_6_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram1_run box12077_6_gram1_left_eq box12077_6_gram1_right_eq box12077_6_gram2_checked box12077_6_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

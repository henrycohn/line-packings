module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box07.Bounds

/-! # Gram checks for row 12077 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_7_gram1_run0 : Option (Grid 12) := box12077_7_gram1_run0Rows.map Grid.ofRows
private theorem box12077_7_gram1_run0_eq : (box12077_7_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_7_gram1_run0 := by decide +kernel

private theorem box12077_7_gram1_run : box12077_7_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_7_gram1_run0 :=
  box12077_7_gram1_run0_eq

private def box12077_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram1_run0 0 0 10 11 (-113944985933378) false).map Grid.toRows)
private def box12077_7_gram1_left : Option (Grid 12) := box12077_7_gram1_leftRows.map Grid.ofRows
private theorem box12077_7_gram1_left_eq : splitChild? row12077Orientation.signs box12077_7_gram1_run0 0 0 10 11 (-113944985933378) false = box12077_7_gram1_left := by decide +kernel

private def box12077_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram1_run0 0 0 10 11 (-113944985933378) true).map Grid.toRows)
private def box12077_7_gram1_right : Option (Grid 12) := box12077_7_gram1_rightRows.map Grid.ofRows
private theorem box12077_7_gram1_right_eq : splitChild? row12077Orientation.signs box12077_7_gram1_run0 0 0 10 11 (-113944985933378) true = box12077_7_gram1_right := by decide +kernel

private def box12077_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_7_gram2_run0 : Option (Grid 12) := box12077_7_gram2_run0Rows.map Grid.ofRows
private theorem box12077_7_gram2_run0_eq : (box12077_7_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_7_gram2_run0 := by decide +kernel

private theorem box12077_7_gram2_run : box12077_7_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_7_gram2_run0 :=
  box12077_7_gram2_run0_eq

private def box12077_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram2_run0 0 0 8 10 (-160344178163677) false).map Grid.toRows)
private def box12077_7_gram2_left : Option (Grid 12) := box12077_7_gram2_leftRows.map Grid.ofRows
private theorem box12077_7_gram2_left_eq : splitChild? row12077Orientation.signs box12077_7_gram2_run0 0 0 8 10 (-160344178163677) false = box12077_7_gram2_left := by decide +kernel

private def box12077_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram2_run0 0 0 8 10 (-160344178163677) true).map Grid.toRows)
private def box12077_7_gram2_right : Option (Grid 12) := box12077_7_gram2_rightRows.map Grid.ofRows
private theorem box12077_7_gram2_right_eq : splitChild? row12077Orientation.signs box12077_7_gram2_run0 0 0 8 10 (-160344178163677) true = box12077_7_gram2_right := by decide +kernel

private def box12077_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram2_left.bind (run row12077Orientation.signs 32 0x312021a992b632a6b263a16391a2a36261302130321021a96398a16391a260323260613093b86398b3a793b6b286a385a285a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a782a5a295a985a385a684))).map Grid.toRows)
private def box12077_7_gram3_run0 : Option (Grid 12) := box12077_7_gram3_run0Rows.map Grid.ofRows
private theorem box12077_7_gram3_run0_eq : (box12077_7_gram2_left.bind (run row12077Orientation.signs 32 0x312021a992b632a6b263a16391a2a36261302130321021a96398a16391a260323260613093b86398b3a793b6b286a385a285a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a782a5a295a985a385a684)) = box12077_7_gram3_run0 := by decide +kernel

private def box12077_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram3_run0.bind (run row12077Orientation.signs 11 0x312021a992b632a6b263a16391a2a362613021303210))).map Grid.toRows)
private def box12077_7_gram3_run32 : Option (Grid 12) := box12077_7_gram3_run32Rows.map Grid.ofRows
private theorem box12077_7_gram3_run32_eq : (box12077_7_gram3_run0.bind (run row12077Orientation.signs 11 0x312021a992b632a6b263a16391a2a362613021303210)) = box12077_7_gram3_run32 := by decide +kernel

private theorem box12077_7_gram3_run : box12077_7_gram2_left.bind (run row12077Orientation.signs 43 0x312021a992b632a6b263a16391a2a36261302130321021a96398a16391a260323260613093b86398b3a793b6b286a385a285a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a782a5a295a985a385a684) = box12077_7_gram3_run32 :=
  run_from_eq row12077Orientation.signs 32 11 0x312021a992b632a6b263a16391a2a36261302130321021a96398a16391a260323260613093b86398b3a793b6b286a385a285a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a782a5a295a985a385a684 box12077_7_gram3_run0_eq (box12077_7_gram3_run32_eq)

def box12077_7_gram3 : Tree 12 := .close 43 0x312021a992b632a6b263a16391a2a36261302130321021a96398a16391a260323260613093b86398b3a793b6b286a385a285a6846084a16340316130a6b984b984a943a963b8b4a853a8b3a782a5a295a985a385a684
private theorem box12077_7_gram3_checked : box12077_7_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram3_run (by decide +kernel)

private def box12077_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285))).map Grid.toRows)
private def box12077_7_gram4_run0 : Option (Grid 12) := box12077_7_gram4_run0Rows.map Grid.ofRows
private theorem box12077_7_gram4_run0_eq : (box12077_7_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285)) = box12077_7_gram4_run0 := by decide +kernel

private theorem box12077_7_gram4_run : box12077_7_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285) = box12077_7_gram4_run0 :=
  box12077_7_gram4_run0_eq

private def box12077_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram4_run0 0 0 10 11 (-160344178163677) false).map Grid.toRows)
private def box12077_7_gram4_left : Option (Grid 12) := box12077_7_gram4_leftRows.map Grid.ofRows
private theorem box12077_7_gram4_left_eq : splitChild? row12077Orientation.signs box12077_7_gram4_run0 0 0 10 11 (-160344178163677) false = box12077_7_gram4_left := by decide +kernel

private def box12077_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram4_run0 0 0 10 11 (-160344178163677) true).map Grid.toRows)
private def box12077_7_gram4_right : Option (Grid 12) := box12077_7_gram4_rightRows.map Grid.ofRows
private theorem box12077_7_gram4_right_eq : splitChild? row12077Orientation.signs box12077_7_gram4_run0 0 0 10 11 (-160344178163677) true = box12077_7_gram4_right := by decide +kernel

private def box12077_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7))).map Grid.toRows)
private def box12077_7_gram5_run0 : Option (Grid 12) := box12077_7_gram5_run0Rows.map Grid.ofRows
private theorem box12077_7_gram5_run0_eq : (box12077_7_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7)) = box12077_7_gram5_run0 := by decide +kernel

private theorem box12077_7_gram5_run : box12077_7_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7) = box12077_7_gram5_run0 :=
  box12077_7_gram5_run0_eq

private def box12077_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram5_run0 0 0 8 10 (-137144582048528) false).map Grid.toRows)
private def box12077_7_gram5_left : Option (Grid 12) := box12077_7_gram5_leftRows.map Grid.ofRows
private theorem box12077_7_gram5_left_eq : splitChild? row12077Orientation.signs box12077_7_gram5_run0 0 0 8 10 (-137144582048528) false = box12077_7_gram5_left := by decide +kernel

private def box12077_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram5_run0 0 0 8 10 (-137144582048528) true).map Grid.toRows)
private def box12077_7_gram5_right : Option (Grid 12) := box12077_7_gram5_rightRows.map Grid.ofRows
private theorem box12077_7_gram5_right_eq : splitChild? row12077Orientation.signs box12077_7_gram5_run0 0 0 8 10 (-137144582048528) true = box12077_7_gram5_right := by decide +kernel

private def box12077_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b964b963b8b4a853a8a3b7b3a782a5a385a285))).map Grid.toRows)
private def box12077_7_gram6_run0 : Option (Grid 12) := box12077_7_gram6_run0Rows.map Grid.ofRows
private theorem box12077_7_gram6_run0_eq : (box12077_7_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b964b963b8b4a853a8a3b7b3a782a5a385a285)) = box12077_7_gram6_run0 := by decide +kernel

private def box12077_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram6_run0.bind (run row12077Orientation.signs 1 0xa064))).map Grid.toRows)
private def box12077_7_gram6_run32 : Option (Grid 12) := box12077_7_gram6_run32Rows.map Grid.ofRows
private theorem box12077_7_gram6_run32_eq : (box12077_7_gram6_run0.bind (run row12077Orientation.signs 1 0xa064)) = box12077_7_gram6_run32 := by decide +kernel

private theorem box12077_7_gram6_run : box12077_7_gram5_left.bind (run row12077Orientation.signs 33 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b964b963b8b4a853a8a3b7b3a782a5a385a285) = box12077_7_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b964b963b8b4a853a8a3b7b3a782a5a385a285 box12077_7_gram6_run0_eq (box12077_7_gram6_run32_eq)

def box12077_7_gram6 : Tree 12 := .close 33 0xa064a063a653a3625362a062a6326532603232414031213043b865a8639893b643a642a632a64286a685a684658384b964b963b8b4a853a8a3b7b3a782a5a385a285
private theorem box12077_7_gram6_checked : box12077_7_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram6_run (by decide +kernel)

private theorem box12077_7_gram7_run : box12077_7_gram5_right.bind (run row12077Orientation.signs 0 0x0) = box12077_7_gram5_right :=
  run_from_zero row12077Orientation.signs 0 box12077_7_gram5_right

private def box12077_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram5_right 0 0 10 11 (-183543774278827) false).map Grid.toRows)
private def box12077_7_gram7_left : Option (Grid 12) := box12077_7_gram7_leftRows.map Grid.ofRows
private theorem box12077_7_gram7_left_eq : splitChild? row12077Orientation.signs box12077_7_gram5_right 0 0 10 11 (-183543774278827) false = box12077_7_gram7_left := by decide +kernel

private def box12077_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram5_right 0 0 10 11 (-183543774278827) true).map Grid.toRows)
private def box12077_7_gram7_right : Option (Grid 12) := box12077_7_gram7_rightRows.map Grid.ofRows
private theorem box12077_7_gram7_right_eq : splitChild? row12077Orientation.signs box12077_7_gram5_right 0 0 10 11 (-183543774278827) true = box12077_7_gram7_right := by decide +kernel

private def box12077_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram7_left.bind (run row12077Orientation.signs 32 0x63212130321061b921a991b86398a9b7a1b7b1a7b194a1649183618381636130213097ba93b86398a9b7a1b7b3a7b194a19460848193b1739173975360324031326093b8a9b7a3b7b3a793b643a66084403163b853a8a3b7b3a743a6a68484b9a9b8a6b8a3b8b4a8a3b7b3a7))).map Grid.toRows)
private def box12077_7_gram8_run0 : Option (Grid 12) := box12077_7_gram8_run0Rows.map Grid.ofRows
private theorem box12077_7_gram8_run0_eq : (box12077_7_gram7_left.bind (run row12077Orientation.signs 32 0x63212130321061b921a991b86398a9b7a1b7b1a7b194a1649183618381636130213097ba93b86398a9b7a1b7b3a7b194a19460848193b1739173975360324031326093b8a9b7a3b7b3a793b643a66084403163b853a8a3b7b3a743a6a68484b9a9b8a6b8a3b8b4a8a3b7b3a7)) = box12077_7_gram8_run0 := by decide +kernel

private def box12077_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram8_run0.bind (run row12077Orientation.signs 22 0x63212130321061b921a991b86398a9b7a1b7b1a7b194a1649183618381636130213097ba93b86398a9b7a1b7))).map Grid.toRows)
private def box12077_7_gram8_run32 : Option (Grid 12) := box12077_7_gram8_run32Rows.map Grid.ofRows
private theorem box12077_7_gram8_run32_eq : (box12077_7_gram8_run0.bind (run row12077Orientation.signs 22 0x63212130321061b921a991b86398a9b7a1b7b1a7b194a1649183618381636130213097ba93b86398a9b7a1b7)) = box12077_7_gram8_run32 := by decide +kernel

private theorem box12077_7_gram8_run : box12077_7_gram7_left.bind (run row12077Orientation.signs 54 0x63212130321061b921a991b86398a9b7a1b7b1a7b194a1649183618381636130213097ba93b86398a9b7a1b7b3a7b194a19460848193b1739173975360324031326093b8a9b7a3b7b3a793b643a66084403163b853a8a3b7b3a743a6a68484b9a9b8a6b8a3b8b4a8a3b7b3a7) = box12077_7_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 22 0x63212130321061b921a991b86398a9b7a1b7b1a7b194a1649183618381636130213097ba93b86398a9b7a1b7b3a7b194a19460848193b1739173975360324031326093b8a9b7a3b7b3a793b643a66084403163b853a8a3b7b3a743a6a68484b9a9b8a6b8a3b8b4a8a3b7b3a7 box12077_7_gram8_run0_eq (box12077_7_gram8_run32_eq)

def box12077_7_gram8 : Tree 12 := .close 54 0x63212130321061b921a991b86398a9b7a1b7b1a7b194a1649183618381636130213097ba93b86398a9b7a1b7b3a7b194a19460848193b1739173975360324031326093b8a9b7a3b7b3a793b643a66084403163b853a8a3b7b3a743a6a68484b9a9b8a6b8a3b8b4a8a3b7b3a7
private theorem box12077_7_gram8_checked : box12077_7_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram8_run (by decide +kernel)

private def box12077_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram7_right.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a7219792b6b2957295a28572a992b682b6b286b2958295213095b865b8b5a882a6b586326065a8a3b7b3a7608465a34031a6b875a897ba87baa6b984b9b4a9a9b853a8))).map Grid.toRows)
private def box12077_7_gram9_run0 : Option (Grid 12) := box12077_7_gram9_run0Rows.map Grid.ofRows
private theorem box12077_7_gram9_run0_eq : (box12077_7_gram7_right.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a7219792b6b2957295a28572a992b682b6b286b2958295213095b865b8b5a882a6b586326065a8a3b7b3a7608465a34031a6b875a897ba87baa6b984b9b4a9a9b853a8)) = box12077_7_gram9_run0 := by decide +kernel

private def box12077_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram9_run0.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a72197))).map Grid.toRows)
private def box12077_7_gram9_run32 : Option (Grid 12) := box12077_7_gram9_run32Rows.map Grid.ofRows
private theorem box12077_7_gram9_run32_eq : (box12077_7_gram9_run0.bind (run row12077Orientation.signs 32 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a72197)) = box12077_7_gram9_run32 := by decide +kernel

private def box12077_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram9_run32.bind (run row12077Orientation.signs 5 0x312021a932b8a1b7b3a7))).map Grid.toRows)
private def box12077_7_gram9_run64 : Option (Grid 12) := box12077_7_gram9_run64Rows.map Grid.ofRows
private theorem box12077_7_gram9_run64_eq : (box12077_7_gram9_run32.bind (run row12077Orientation.signs 5 0x312021a932b8a1b7b3a7)) = box12077_7_gram9_run64 := by decide +kernel

private theorem box12077_7_gram9_run : box12077_7_gram7_right.bind (run row12077Orientation.signs 69 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a7219792b6b2957295a28572a992b682b6b286b2958295213095b865b8b5a882a6b586326065a8a3b7b3a7608465a34031a6b875a897ba87baa6b984b9b4a9a9b853a8) = box12077_7_gram9_run64 :=
  run_from_eq row12077Orientation.signs 32 37 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a7219792b6b2957295a28572a992b682b6b286b2958295213095b865b8b5a882a6b586326065a8a3b7b3a7608465a34031a6b875a897ba87baa6b984b9b4a9a9b853a8 box12077_7_gram9_run0_eq (run_from_eq row12077Orientation.signs 32 5 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a72197 box12077_7_gram9_run32_eq (box12077_7_gram9_run64_eq))

def box12077_7_gram9 : Tree 12 := .close 69 0x312021a932b8a1b7b3a7b1a782b6a385b194a19491a25362b1322130321021a9a1b7b194a19491a2a194b17391a221303210219792b6b2957295a19491a275922130321072a9b3a7219792b6b2957295a28572a992b682b6b286b2958295213095b865b8b5a882a6b586326065a8a3b7b3a7608465a34031a6b875a897ba87baa6b984b9b4a9a9b853a8
private theorem box12077_7_gram9_checked : box12077_7_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram9_run (by decide +kernel)

def box12077_7_gram7 : Tree 12 := .split 0 0x0 10 11 (-183543774278827) box12077_7_gram8 box12077_7_gram9
private theorem box12077_7_gram7_checked : box12077_7_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram7_run box12077_7_gram7_left_eq box12077_7_gram7_right_eq box12077_7_gram8_checked box12077_7_gram9_checked

def box12077_7_gram5 : Tree 12 := .split 2 0xa3b7b3a7 8 10 (-137144582048528) box12077_7_gram6 box12077_7_gram7
private theorem box12077_7_gram5_checked : box12077_7_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram5_run box12077_7_gram5_left_eq box12077_7_gram5_right_eq box12077_7_gram6_checked box12077_7_gram7_checked

private def box12077_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_7_gram10_run0 : Option (Grid 12) := box12077_7_gram10_run0Rows.map Grid.ofRows
private theorem box12077_7_gram10_run0_eq : (box12077_7_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_7_gram10_run0 := by decide +kernel

private theorem box12077_7_gram10_run : box12077_7_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_7_gram10_run0 :=
  box12077_7_gram10_run0_eq

private def box12077_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram10_run0 0 0 8 10 (-137144582048528) false).map Grid.toRows)
private def box12077_7_gram10_left : Option (Grid 12) := box12077_7_gram10_leftRows.map Grid.ofRows
private theorem box12077_7_gram10_left_eq : splitChild? row12077Orientation.signs box12077_7_gram10_run0 0 0 8 10 (-137144582048528) false = box12077_7_gram10_left := by decide +kernel

private def box12077_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram10_run0 0 0 8 10 (-137144582048528) true).map Grid.toRows)
private def box12077_7_gram10_right : Option (Grid 12) := box12077_7_gram10_rightRows.map Grid.ofRows
private theorem box12077_7_gram10_right_eq : splitChild? row12077Orientation.signs box12077_7_gram10_run0 0 0 8 10 (-137144582048528) true = box12077_7_gram10_right := by decide +kernel

private def box12077_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram10_left.bind (run row12077Orientation.signs 26 0x816361302130603232606398b2866084403193b875a893b682b643a687b3a6b984b9b4a9b2a9a9b863b8b3a782a5a685a385a285))).map Grid.toRows)
private def box12077_7_gram11_run0 : Option (Grid 12) := box12077_7_gram11_run0Rows.map Grid.ofRows
private theorem box12077_7_gram11_run0_eq : (box12077_7_gram10_left.bind (run row12077Orientation.signs 26 0x816361302130603232606398b2866084403193b875a893b682b643a687b3a6b984b9b4a9b2a9a9b863b8b3a782a5a685a385a285)) = box12077_7_gram11_run0 := by decide +kernel

private theorem box12077_7_gram11_run : box12077_7_gram10_left.bind (run row12077Orientation.signs 26 0x816361302130603232606398b2866084403193b875a893b682b643a687b3a6b984b9b4a9b2a9a9b863b8b3a782a5a685a385a285) = box12077_7_gram11_run0 :=
  box12077_7_gram11_run0_eq

private def box12077_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram11_run0 0 0 10 11 (-137144582048528) false).map Grid.toRows)
private def box12077_7_gram11_left : Option (Grid 12) := box12077_7_gram11_leftRows.map Grid.ofRows
private theorem box12077_7_gram11_left_eq : splitChild? row12077Orientation.signs box12077_7_gram11_run0 0 0 10 11 (-137144582048528) false = box12077_7_gram11_left := by decide +kernel

private def box12077_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram11_run0 0 0 10 11 (-137144582048528) true).map Grid.toRows)
private def box12077_7_gram11_right : Option (Grid 12) := box12077_7_gram11_rightRows.map Grid.ofRows
private theorem box12077_7_gram11_right_eq : splitChild? row12077Orientation.signs box12077_7_gram11_run0 0 0 10 11 (-137144582048528) true = box12077_7_gram11_right := by decide +kernel

private def box12077_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram11_left.bind (run row12077Orientation.signs 18 0x321021b8b29882a632a6a685b19465a381939183b173b4a9a9b8a6b8a3b893b853a8b3a7))).map Grid.toRows)
private def box12077_7_gram12_run0 : Option (Grid 12) := box12077_7_gram12_run0Rows.map Grid.ofRows
private theorem box12077_7_gram12_run0_eq : (box12077_7_gram11_left.bind (run row12077Orientation.signs 18 0x321021b8b29882a632a6a685b19465a381939183b173b4a9a9b8a6b8a3b893b853a8b3a7)) = box12077_7_gram12_run0 := by decide +kernel

private theorem box12077_7_gram12_run : box12077_7_gram11_left.bind (run row12077Orientation.signs 18 0x321021b8b29882a632a6a685b19465a381939183b173b4a9a9b8a6b8a3b893b853a8b3a7) = box12077_7_gram12_run0 :=
  box12077_7_gram12_run0_eq

def box12077_7_gram12 : Tree 12 := .close 18 0x321021b8b29882a632a6a685b19465a381939183b173b4a9a9b8a6b8a3b893b853a8b3a7
private theorem box12077_7_gram12_checked : box12077_7_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram12_run (by decide +kernel)

private def box12077_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram11_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7))).map Grid.toRows)
private def box12077_7_gram13_run0 : Option (Grid 12) := box12077_7_gram13_run0Rows.map Grid.ofRows
private theorem box12077_7_gram13_run0_eq : (box12077_7_gram11_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7)) = box12077_7_gram13_run0 := by decide +kernel

private theorem box12077_7_gram13_run : box12077_7_gram11_right.bind (run row12077Orientation.signs 3 0xa5b8b5a8b5a7) = box12077_7_gram13_run0 :=
  box12077_7_gram13_run0_eq

def box12077_7_gram13 : Tree 12 := .close 3 0xa5b8b5a8b5a7
private theorem box12077_7_gram13_checked : box12077_7_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram13_run (by decide +kernel)

def box12077_7_gram11 : Tree 12 := .split 26 0x816361302130603232606398b2866084403193b875a893b682b643a687b3a6b984b9b4a9b2a9a9b863b8b3a782a5a685a385a285 10 11 (-137144582048528) box12077_7_gram12 box12077_7_gram13
private theorem box12077_7_gram11_checked : box12077_7_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram11_run box12077_7_gram11_left_eq box12077_7_gram11_right_eq box12077_7_gram12_checked box12077_7_gram13_checked

private def box12077_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram10_right.bind (run row12077Orientation.signs 8 0xb5a8a8b6ba86b586a685658282a6a6b8))).map Grid.toRows)
private def box12077_7_gram14_run0 : Option (Grid 12) := box12077_7_gram14_run0Rows.map Grid.ofRows
private theorem box12077_7_gram14_run0_eq : (box12077_7_gram10_right.bind (run row12077Orientation.signs 8 0xb5a8a8b6ba86b586a685658282a6a6b8)) = box12077_7_gram14_run0 := by decide +kernel

private theorem box12077_7_gram14_run : box12077_7_gram10_right.bind (run row12077Orientation.signs 8 0xb5a8a8b6ba86b586a685658282a6a6b8) = box12077_7_gram14_run0 :=
  box12077_7_gram14_run0_eq

def box12077_7_gram14 : Tree 12 := .close 8 0xb5a8a8b6ba86b586a685658282a6a6b8
private theorem box12077_7_gram14_checked : box12077_7_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram14_run (by decide +kernel)

def box12077_7_gram10 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-137144582048528) box12077_7_gram11 box12077_7_gram14
private theorem box12077_7_gram10_checked : box12077_7_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram10_run box12077_7_gram10_left_eq box12077_7_gram10_right_eq box12077_7_gram11_checked box12077_7_gram14_checked

def box12077_7_gram4 : Tree 12 := .split 4 0x84a6a685a385a285 10 11 (-160344178163677) box12077_7_gram5 box12077_7_gram10
private theorem box12077_7_gram4_checked : box12077_7_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram4_run box12077_7_gram4_left_eq box12077_7_gram4_right_eq box12077_7_gram5_checked box12077_7_gram10_checked

def box12077_7_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-160344178163677) box12077_7_gram3 box12077_7_gram4
private theorem box12077_7_gram2_checked : box12077_7_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram2_run box12077_7_gram2_left_eq box12077_7_gram2_right_eq box12077_7_gram3_checked box12077_7_gram4_checked

private def box12077_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram1_right.bind (run row12077Orientation.signs 32 0xa9b5ba85b592a8b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582a8b9b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_7_gram15_run0 : Option (Grid 12) := box12077_7_gram15_run0Rows.map Grid.ofRows
private theorem box12077_7_gram15_run0_eq : (box12077_7_gram1_right.bind (run row12077Orientation.signs 32 0xa9b5ba85b592a8b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582a8b9b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8)) = box12077_7_gram15_run0 := by decide +kernel

private def box12077_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram15_run0.bind (run row12077Orientation.signs 5 0xa9b5ba85b592a8b9b2a9))).map Grid.toRows)
private def box12077_7_gram15_run32 : Option (Grid 12) := box12077_7_gram15_run32Rows.map Grid.ofRows
private theorem box12077_7_gram15_run32_eq : (box12077_7_gram15_run0.bind (run row12077Orientation.signs 5 0xa9b5ba85b592a8b9b2a9)) = box12077_7_gram15_run32 := by decide +kernel

private theorem box12077_7_gram15_run : box12077_7_gram1_right.bind (run row12077Orientation.signs 37 0xa9b5ba85b592a8b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582a8b9b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8) = box12077_7_gram15_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0xa9b5ba85b592a8b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582a8b9b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8 box12077_7_gram15_run0_eq (box12077_7_gram15_run32_eq)

def box12077_7_gram15 : Tree 12 := .close 37 0xa9b5ba85b592a8b9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a9a9b892b682b6b586b286a295ba85b5926582a8b9b2a9a9b882b6ba85a285b592a8b982b9b2a9a9b8
private theorem box12077_7_gram15_checked : box12077_7_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram15_run (by decide +kernel)

def box12077_7_gram1 : Tree 12 := .split 1 0xa285 10 11 (-113944985933378) box12077_7_gram2 box12077_7_gram15
theorem box12077_7_gram1_checked : box12077_7_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram1_run box12077_7_gram1_left_eq box12077_7_gram1_right_eq box12077_7_gram2_checked box12077_7_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

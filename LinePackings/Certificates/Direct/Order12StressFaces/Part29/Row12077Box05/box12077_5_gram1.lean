module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box05.Bounds

/-! # Gram checks for row 12077 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram0_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_5_gram1_run0 : Option (Grid 12) := box12077_5_gram1_run0Rows.map Grid.ofRows
private theorem box12077_5_gram1_run0_eq : (box12077_5_gram0_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_5_gram1_run0 := by decide +kernel

private theorem box12077_5_gram1_run : box12077_5_gram0_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_5_gram1_run0 :=
  box12077_5_gram1_run0_eq

private def box12077_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram1_run0 0 0 10 11 (-112494026408898) false).map Grid.toRows)
private def box12077_5_gram1_left : Option (Grid 12) := box12077_5_gram1_leftRows.map Grid.ofRows
private theorem box12077_5_gram1_left_eq : splitChild? row12077Orientation.signs box12077_5_gram1_run0 0 0 10 11 (-112494026408898) false = box12077_5_gram1_left := by decide +kernel

private def box12077_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram1_run0 0 0 10 11 (-112494026408898) true).map Grid.toRows)
private def box12077_5_gram1_right : Option (Grid 12) := box12077_5_gram1_rightRows.map Grid.ofRows
private theorem box12077_5_gram1_right_eq : splitChild? row12077Orientation.signs box12077_5_gram1_run0 0 0 10 11 (-112494026408898) true = box12077_5_gram1_right := by decide +kernel

private def box12077_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_5_gram2_run0 : Option (Grid 12) := box12077_5_gram2_run0Rows.map Grid.ofRows
private theorem box12077_5_gram2_run0_eq : (box12077_5_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_5_gram2_run0 := by decide +kernel

private theorem box12077_5_gram2_run : box12077_5_gram1_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_5_gram2_run0 :=
  box12077_5_gram2_run0_eq

private def box12077_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram2_run0 0 0 8 10 (-159249262494504) false).map Grid.toRows)
private def box12077_5_gram2_left : Option (Grid 12) := box12077_5_gram2_leftRows.map Grid.ofRows
private theorem box12077_5_gram2_left_eq : splitChild? row12077Orientation.signs box12077_5_gram2_run0 0 0 8 10 (-159249262494504) false = box12077_5_gram2_left := by decide +kernel

private def box12077_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram2_run0 0 0 8 10 (-159249262494504) true).map Grid.toRows)
private def box12077_5_gram2_right : Option (Grid 12) := box12077_5_gram2_rightRows.map Grid.ofRows
private theorem box12077_5_gram2_right_eq : splitChild? row12077Orientation.signs box12077_5_gram2_run0 0 0 8 10 (-159249262494504) true = box12077_5_gram2_right := by decide +kernel

private def box12077_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram2_left.bind (run row12077Orientation.signs 32 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173a163816391a2603240313260613043a993b843b86398b3a793b6a685a385a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684))).map Grid.toRows)
private def box12077_5_gram3_run0 : Option (Grid 12) := box12077_5_gram3_run0Rows.map Grid.ofRows
private theorem box12077_5_gram3_run0_eq : (box12077_5_gram2_left.bind (run row12077Orientation.signs 32 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173a163816391a2603240313260613043a993b843b86398b3a793b6a685a385a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684)) = box12077_5_gram3_run0 := by decide +kernel

private def box12077_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram3_run0.bind (run row12077Orientation.signs 32 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173))).map Grid.toRows)
private def box12077_5_gram3_run32 : Option (Grid 12) := box12077_5_gram3_run32Rows.map Grid.ofRows
private theorem box12077_5_gram3_run32_eq : (box12077_5_gram3_run0.bind (run row12077Orientation.signs 32 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173)) = box12077_5_gram3_run32 := by decide +kernel

private def box12077_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram3_run32.bind (run row12077Orientation.signs 8 0xa6323261324161302130321042a921a9))).map Grid.toRows)
private def box12077_5_gram3_run64 : Option (Grid 12) := box12077_5_gram3_run64Rows.map Grid.ofRows
private theorem box12077_5_gram3_run64_eq : (box12077_5_gram3_run32.bind (run row12077Orientation.signs 8 0xa6323261324161302130321042a921a9)) = box12077_5_gram3_run64 := by decide +kernel

private theorem box12077_5_gram3_run : box12077_5_gram2_left.bind (run row12077Orientation.signs 72 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173a163816391a2603240313260613043a993b843b86398b3a793b6a685a385a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684) = box12077_5_gram3_run64 :=
  run_from_eq row12077Orientation.signs 32 40 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173a163816391a2603240313260613043a993b843b86398b3a793b6a685a385a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684 box12077_5_gram3_run0_eq (run_from_eq row12077Orientation.signs 32 8 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173 box12077_5_gram3_run32_eq (box12077_5_gram3_run64_eq))

def box12077_5_gram3 : Tree 12 := .close 72 0xa6323261324161302130321042a921a943b861b86198b3a732a6a285b1946084816481b36183b4634263a1638163a362b132913260324081436161302130321021a963986198b286b19460848193b173a163816391a2603240313260613043a993b843b86398b3a793b6a685a385a6846084a16365826130a6b984b984a963b8b4a853a8b3a782a5a295a985a385a684
private theorem box12077_5_gram3_checked : box12077_5_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram3_run (by decide +kernel)

private def box12077_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285))).map Grid.toRows)
private def box12077_5_gram4_run0 : Option (Grid 12) := box12077_5_gram4_run0Rows.map Grid.ofRows
private theorem box12077_5_gram4_run0_eq : (box12077_5_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285)) = box12077_5_gram4_run0 := by decide +kernel

private theorem box12077_5_gram4_run : box12077_5_gram2_right.bind (run row12077Orientation.signs 4 0x84a6a685a385a285) = box12077_5_gram4_run0 :=
  box12077_5_gram4_run0_eq

private def box12077_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram4_run0 0 0 10 11 (-159249262494504) false).map Grid.toRows)
private def box12077_5_gram4_left : Option (Grid 12) := box12077_5_gram4_leftRows.map Grid.ofRows
private theorem box12077_5_gram4_left_eq : splitChild? row12077Orientation.signs box12077_5_gram4_run0 0 0 10 11 (-159249262494504) false = box12077_5_gram4_left := by decide +kernel

private def box12077_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram4_run0 0 0 10 11 (-159249262494504) true).map Grid.toRows)
private def box12077_5_gram4_right : Option (Grid 12) := box12077_5_gram4_rightRows.map Grid.ofRows
private theorem box12077_5_gram4_right_eq : splitChild? row12077Orientation.signs box12077_5_gram4_run0 0 0 10 11 (-159249262494504) true = box12077_5_gram4_right := by decide +kernel

private def box12077_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7))).map Grid.toRows)
private def box12077_5_gram5_run0 : Option (Grid 12) := box12077_5_gram5_run0Rows.map Grid.ofRows
private theorem box12077_5_gram5_run0_eq : (box12077_5_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7)) = box12077_5_gram5_run0 := by decide +kernel

private theorem box12077_5_gram5_run : box12077_5_gram4_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7) = box12077_5_gram5_run0 :=
  box12077_5_gram5_run0_eq

private def box12077_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram5_run0 0 0 8 10 (-135871644451701) false).map Grid.toRows)
private def box12077_5_gram5_left : Option (Grid 12) := box12077_5_gram5_leftRows.map Grid.ofRows
private theorem box12077_5_gram5_left_eq : splitChild? row12077Orientation.signs box12077_5_gram5_run0 0 0 8 10 (-135871644451701) false = box12077_5_gram5_left := by decide +kernel

private def box12077_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram5_run0 0 0 8 10 (-135871644451701) true).map Grid.toRows)
private def box12077_5_gram5_right : Option (Grid 12) := box12077_5_gram5_rightRows.map Grid.ofRows
private theorem box12077_5_gram5_right_eq : splitChild? row12077Orientation.signs box12077_5_gram5_run0 0 0 8 10 (-135871644451701) true = box12077_5_gram5_right := by decide +kernel

private def box12077_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a86398b3a793b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285))).map Grid.toRows)
private def box12077_5_gram6_run0 : Option (Grid 12) := box12077_5_gram6_run0Rows.map Grid.ofRows
private theorem box12077_5_gram6_run0_eq : (box12077_5_gram5_left.bind (run row12077Orientation.signs 32 0xa064a063a653a3625362a062a6326532603232414031213043b865a86398b3a793b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285)) = box12077_5_gram6_run0 := by decide +kernel

private def box12077_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram6_run0.bind (run row12077Orientation.signs 1 0xa064))).map Grid.toRows)
private def box12077_5_gram6_run32 : Option (Grid 12) := box12077_5_gram6_run32Rows.map Grid.ofRows
private theorem box12077_5_gram6_run32_eq : (box12077_5_gram6_run0.bind (run row12077Orientation.signs 1 0xa064)) = box12077_5_gram6_run32 := by decide +kernel

private theorem box12077_5_gram6_run : box12077_5_gram5_left.bind (run row12077Orientation.signs 33 0xa064a063a653a3625362a062a6326532603232414031213043b865a86398b3a793b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285) = box12077_5_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0xa064a063a653a3625362a062a6326532603232414031213043b865a86398b3a793b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285 box12077_5_gram6_run0_eq (box12077_5_gram6_run32_eq)

def box12077_5_gram6 : Tree 12 := .close 33 0xa064a063a653a3625362a062a6326532603232414031213043b865a86398b3a793b643a642a632a64286a685a684658384b963b8b4a853a8a3b7b3a782a5a385a285
private theorem box12077_5_gram6_checked : box12077_5_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram6_run (by decide +kernel)

private theorem box12077_5_gram7_run : box12077_5_gram5_right.bind (run row12077Orientation.signs 0 0x0) = box12077_5_gram5_right :=
  run_from_zero row12077Orientation.signs 0 box12077_5_gram5_right

private def box12077_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram5_right 0 0 10 11 (-182626880537307) false).map Grid.toRows)
private def box12077_5_gram7_left : Option (Grid 12) := box12077_5_gram7_leftRows.map Grid.ofRows
private theorem box12077_5_gram7_left_eq : splitChild? row12077Orientation.signs box12077_5_gram5_right 0 0 10 11 (-182626880537307) false = box12077_5_gram7_left := by decide +kernel

private def box12077_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram5_right 0 0 10 11 (-182626880537307) true).map Grid.toRows)
private def box12077_5_gram7_right : Option (Grid 12) := box12077_5_gram7_rightRows.map Grid.ofRows
private theorem box12077_5_gram7_right_eq : splitChild? row12077Orientation.signs box12077_5_gram5_right 0 0 10 11 (-182626880537307) true = box12077_5_gram7_right := by decide +kernel

private def box12077_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram7_left.bind (run row12077Orientation.signs 32 0xb18681a5b1a461a451a4a164816454638163a6326532b132613243612130321021a96198a9b7a1b7b286b194a16491836183b173b26381636130213097ba53a86398a19460848193917360324031326093b8a9b7a3b7b3a793b697baa9b7a3b7b3a743a6a684608497ba84b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_5_gram8_run0 : Option (Grid 12) := box12077_5_gram8_run0Rows.map Grid.ofRows
private theorem box12077_5_gram8_run0_eq : (box12077_5_gram7_left.bind (run row12077Orientation.signs 32 0xb18681a5b1a461a451a4a164816454638163a6326532b132613243612130321021a96198a9b7a1b7b286b194a16491836183b173b26381636130213097ba53a86398a19460848193917360324031326093b8a9b7a3b7b3a793b697baa9b7a3b7b3a743a6a684608497ba84b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7)) = box12077_5_gram8_run0 := by decide +kernel

private def box12077_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram8_run0.bind (run row12077Orientation.signs 29 0xb18681a5b1a461a451a4a164816454638163a6326532b132613243612130321021a96198a9b7a1b7b286b194a16491836183b173b26381636130))).map Grid.toRows)
private def box12077_5_gram8_run32 : Option (Grid 12) := box12077_5_gram8_run32Rows.map Grid.ofRows
private theorem box12077_5_gram8_run32_eq : (box12077_5_gram8_run0.bind (run row12077Orientation.signs 29 0xb18681a5b1a461a451a4a164816454638163a6326532b132613243612130321021a96198a9b7a1b7b286b194a16491836183b173b26381636130)) = box12077_5_gram8_run32 := by decide +kernel

private theorem box12077_5_gram8_run : box12077_5_gram7_left.bind (run row12077Orientation.signs 61 0xb18681a5b1a461a451a4a164816454638163a6326532b132613243612130321021a96198a9b7a1b7b286b194a16491836183b173b26381636130213097ba53a86398a19460848193917360324031326093b8a9b7a3b7b3a793b697baa9b7a3b7b3a743a6a684608497ba84b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7) = box12077_5_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 29 0xb18681a5b1a461a451a4a164816454638163a6326532b132613243612130321021a96198a9b7a1b7b286b194a16491836183b173b26381636130213097ba53a86398a19460848193917360324031326093b8a9b7a3b7b3a793b697baa9b7a3b7b3a743a6a684608497ba84b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7 box12077_5_gram8_run0_eq (box12077_5_gram8_run32_eq)

def box12077_5_gram8 : Tree 12 := .close 61 0xb18681a5b1a461a451a4a164816454638163a6326532b132613243612130321021a96198a9b7a1b7b286b194a16491836183b173b26381636130213097ba53a86398a19460848193917360324031326093b8a9b7a3b7b3a793b697baa9b7a3b7b3a743a6a684608497ba84b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7
private theorem box12077_5_gram8_checked : box12077_5_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram8_run (by decide +kernel)

private def box12077_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram7_right.bind (run row12077Orientation.signs 32 0x6532324121304320321053a832a8219792b682b642a6b2864286b29582957295a385a285826540312130321095b865b853b8b5a884a643a632a6b586a68565a8a3b7b3a7219765a372a9a6b875a897ba87baa6b9a9b853a8))).map Grid.toRows)
private def box12077_5_gram9_run0 : Option (Grid 12) := box12077_5_gram9_run0Rows.map Grid.ofRows
private theorem box12077_5_gram9_run0_eq : (box12077_5_gram7_right.bind (run row12077Orientation.signs 32 0x6532324121304320321053a832a8219792b682b642a6b2864286b29582957295a385a285826540312130321095b865b853b8b5a884a643a632a6b586a68565a8a3b7b3a7219765a372a9a6b875a897ba87baa6b9a9b853a8)) = box12077_5_gram9_run0 := by decide +kernel

private def box12077_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram9_run0.bind (run row12077Orientation.signs 12 0x6532324121304320321053a832a8219792b682b642a6b286))).map Grid.toRows)
private def box12077_5_gram9_run32 : Option (Grid 12) := box12077_5_gram9_run32Rows.map Grid.ofRows
private theorem box12077_5_gram9_run32_eq : (box12077_5_gram9_run0.bind (run row12077Orientation.signs 12 0x6532324121304320321053a832a8219792b682b642a6b286)) = box12077_5_gram9_run32 := by decide +kernel

private theorem box12077_5_gram9_run : box12077_5_gram7_right.bind (run row12077Orientation.signs 44 0x6532324121304320321053a832a8219792b682b642a6b2864286b29582957295a385a285826540312130321095b865b853b8b5a884a643a632a6b586a68565a8a3b7b3a7219765a372a9a6b875a897ba87baa6b9a9b853a8) = box12077_5_gram9_run32 :=
  run_from_eq row12077Orientation.signs 32 12 0x6532324121304320321053a832a8219792b682b642a6b2864286b29582957295a385a285826540312130321095b865b853b8b5a884a643a632a6b586a68565a8a3b7b3a7219765a372a9a6b875a897ba87baa6b9a9b853a8 box12077_5_gram9_run0_eq (box12077_5_gram9_run32_eq)

def box12077_5_gram9 : Tree 12 := .close 44 0x6532324121304320321053a832a8219792b682b642a6b2864286b29582957295a385a285826540312130321095b865b853b8b5a884a643a632a6b586a68565a8a3b7b3a7219765a372a9a6b875a897ba87baa6b9a9b853a8
private theorem box12077_5_gram9_checked : box12077_5_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram9_run (by decide +kernel)

def box12077_5_gram7 : Tree 12 := .split 0 0x0 10 11 (-182626880537307) box12077_5_gram8 box12077_5_gram9
private theorem box12077_5_gram7_checked : box12077_5_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram7_run box12077_5_gram7_left_eq box12077_5_gram7_right_eq box12077_5_gram8_checked box12077_5_gram9_checked

def box12077_5_gram5 : Tree 12 := .split 2 0xa3b7b3a7 8 10 (-135871644451701) box12077_5_gram6 box12077_5_gram7
private theorem box12077_5_gram5_checked : box12077_5_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram5_run box12077_5_gram5_left_eq box12077_5_gram5_right_eq box12077_5_gram6_checked box12077_5_gram7_checked

private def box12077_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_5_gram10_run0 : Option (Grid 12) := box12077_5_gram10_run0Rows.map Grid.ofRows
private theorem box12077_5_gram10_run0_eq : (box12077_5_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_5_gram10_run0 := by decide +kernel

private theorem box12077_5_gram10_run : box12077_5_gram4_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_5_gram10_run0 :=
  box12077_5_gram10_run0_eq

private def box12077_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram10_run0 0 0 8 10 (-135871644451701) false).map Grid.toRows)
private def box12077_5_gram10_left : Option (Grid 12) := box12077_5_gram10_leftRows.map Grid.ofRows
private theorem box12077_5_gram10_left_eq : splitChild? row12077Orientation.signs box12077_5_gram10_run0 0 0 8 10 (-135871644451701) false = box12077_5_gram10_left := by decide +kernel

private def box12077_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram10_run0 0 0 8 10 (-135871644451701) true).map Grid.toRows)
private def box12077_5_gram10_right : Option (Grid 12) := box12077_5_gram10_rightRows.map Grid.ofRows
private theorem box12077_5_gram10_right_eq : splitChild? row12077Orientation.signs box12077_5_gram10_run0 0 0 8 10 (-135871644451701) true = box12077_5_gram10_right := by decide +kernel

private def box12077_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram10_left.bind (run row12077Orientation.signs 13 0xb2a86398b28693b893b682b6a6b9b2a9a9b8b3a782a5a385a285))).map Grid.toRows)
private def box12077_5_gram11_run0 : Option (Grid 12) := box12077_5_gram11_run0Rows.map Grid.ofRows
private theorem box12077_5_gram11_run0_eq : (box12077_5_gram10_left.bind (run row12077Orientation.signs 13 0xb2a86398b28693b893b682b6a6b9b2a9a9b8b3a782a5a385a285)) = box12077_5_gram11_run0 := by decide +kernel

private theorem box12077_5_gram11_run : box12077_5_gram10_left.bind (run row12077Orientation.signs 13 0xb2a86398b28693b893b682b6a6b9b2a9a9b8b3a782a5a385a285) = box12077_5_gram11_run0 :=
  box12077_5_gram11_run0_eq

private def box12077_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram11_run0 0 0 10 11 (-135871644451701) false).map Grid.toRows)
private def box12077_5_gram11_left : Option (Grid 12) := box12077_5_gram11_leftRows.map Grid.ofRows
private theorem box12077_5_gram11_left_eq : splitChild? row12077Orientation.signs box12077_5_gram11_run0 0 0 10 11 (-135871644451701) false = box12077_5_gram11_left := by decide +kernel

private def box12077_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram11_run0 0 0 10 11 (-135871644451701) true).map Grid.toRows)
private def box12077_5_gram11_right : Option (Grid 12) := box12077_5_gram11_rightRows.map Grid.ofRows
private theorem box12077_5_gram11_right_eq : splitChild? row12077Orientation.signs box12077_5_gram11_run0 0 0 10 11 (-135871644451701) true = box12077_5_gram11_right := by decide +kernel

private def box12077_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram11_left.bind (run row12077Orientation.signs 17 0x321021b882a632a6a685b19481939183b17381636130b4a9a9b8a6b8a3b893b8b3a7))).map Grid.toRows)
private def box12077_5_gram12_run0 : Option (Grid 12) := box12077_5_gram12_run0Rows.map Grid.ofRows
private theorem box12077_5_gram12_run0_eq : (box12077_5_gram11_left.bind (run row12077Orientation.signs 17 0x321021b882a632a6a685b19481939183b17381636130b4a9a9b8a6b8a3b893b8b3a7)) = box12077_5_gram12_run0 := by decide +kernel

private theorem box12077_5_gram12_run : box12077_5_gram11_left.bind (run row12077Orientation.signs 17 0x321021b882a632a6a685b19481939183b17381636130b4a9a9b8a6b8a3b893b8b3a7) = box12077_5_gram12_run0 :=
  box12077_5_gram12_run0_eq

def box12077_5_gram12 : Tree 12 := .close 17 0x321021b882a632a6a685b19481939183b17381636130b4a9a9b8a6b8a3b893b8b3a7
private theorem box12077_5_gram12_checked : box12077_5_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram12_run (by decide +kernel)

private def box12077_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram11_right.bind (run row12077Orientation.signs 4 0x52b8b5a8b2a882b6))).map Grid.toRows)
private def box12077_5_gram13_run0 : Option (Grid 12) := box12077_5_gram13_run0Rows.map Grid.ofRows
private theorem box12077_5_gram13_run0_eq : (box12077_5_gram11_right.bind (run row12077Orientation.signs 4 0x52b8b5a8b2a882b6)) = box12077_5_gram13_run0 := by decide +kernel

private theorem box12077_5_gram13_run : box12077_5_gram11_right.bind (run row12077Orientation.signs 4 0x52b8b5a8b2a882b6) = box12077_5_gram13_run0 :=
  box12077_5_gram13_run0_eq

def box12077_5_gram13 : Tree 12 := .close 4 0x52b8b5a8b2a882b6
private theorem box12077_5_gram13_checked : box12077_5_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram13_run (by decide +kernel)

def box12077_5_gram11 : Tree 12 := .split 13 0xb2a86398b28693b893b682b6a6b9b2a9a9b8b3a782a5a385a285 10 11 (-135871644451701) box12077_5_gram12 box12077_5_gram13
private theorem box12077_5_gram11_checked : box12077_5_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram11_run box12077_5_gram11_left_eq box12077_5_gram11_right_eq box12077_5_gram12_checked box12077_5_gram13_checked

private def box12077_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram10_right.bind (run row12077Orientation.signs 6 0xb9a6a986a685658282a6a6b8))).map Grid.toRows)
private def box12077_5_gram14_run0 : Option (Grid 12) := box12077_5_gram14_run0Rows.map Grid.ofRows
private theorem box12077_5_gram14_run0_eq : (box12077_5_gram10_right.bind (run row12077Orientation.signs 6 0xb9a6a986a685658282a6a6b8)) = box12077_5_gram14_run0 := by decide +kernel

private theorem box12077_5_gram14_run : box12077_5_gram10_right.bind (run row12077Orientation.signs 6 0xb9a6a986a685658282a6a6b8) = box12077_5_gram14_run0 :=
  box12077_5_gram14_run0_eq

def box12077_5_gram14 : Tree 12 := .close 6 0xb9a6a986a685658282a6a6b8
private theorem box12077_5_gram14_checked : box12077_5_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram14_run (by decide +kernel)

def box12077_5_gram10 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-135871644451701) box12077_5_gram11 box12077_5_gram14
private theorem box12077_5_gram10_checked : box12077_5_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram10_run box12077_5_gram10_left_eq box12077_5_gram10_right_eq box12077_5_gram11_checked box12077_5_gram14_checked

def box12077_5_gram4 : Tree 12 := .split 4 0x84a6a685a385a285 10 11 (-159249262494504) box12077_5_gram5 box12077_5_gram10
private theorem box12077_5_gram4_checked : box12077_5_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram4_run box12077_5_gram4_left_eq box12077_5_gram4_right_eq box12077_5_gram5_checked box12077_5_gram10_checked

def box12077_5_gram2 : Tree 12 := .split 1 0xa3b7 8 10 (-159249262494504) box12077_5_gram3 box12077_5_gram4
private theorem box12077_5_gram2_checked : box12077_5_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram2_run box12077_5_gram2_left_eq box12077_5_gram2_right_eq box12077_5_gram3_checked box12077_5_gram4_checked

private def box12077_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram1_right.bind (run row12077Orientation.signs 28 0x52b9b5a9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a992b682b6b286b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_5_gram15_run0 : Option (Grid 12) := box12077_5_gram15_run0Rows.map Grid.ofRows
private theorem box12077_5_gram15_run0_eq : (box12077_5_gram1_right.bind (run row12077Orientation.signs 28 0x52b9b5a9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a992b682b6b286b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8)) = box12077_5_gram15_run0 := by decide +kernel

private theorem box12077_5_gram15_run : box12077_5_gram1_right.bind (run row12077Orientation.signs 28 0x52b9b5a9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a992b682b6b286b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8) = box12077_5_gram15_run0 :=
  box12077_5_gram15_run0_eq

def box12077_5_gram15 : Tree 12 := .close 28 0x52b9b5a9b2a9a9b8a9b692b6a8b5a295ba85a685b5926582a8b9a6b9b2a992b682b6b286b2a9a9b882b6a295ba85b592a8b982b9b2a9a9b8
private theorem box12077_5_gram15_checked : box12077_5_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram15_run (by decide +kernel)

def box12077_5_gram1 : Tree 12 := .split 1 0xa285 10 11 (-112494026408898) box12077_5_gram2 box12077_5_gram15
theorem box12077_5_gram1_checked : box12077_5_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram1_run box12077_5_gram1_left_eq box12077_5_gram1_right_eq box12077_5_gram2_checked box12077_5_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

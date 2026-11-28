module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

/-! # Gram checks for row 12077 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram1_left.bind (run row12077Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box12077_13_gram2_run0 : Option (Grid 12) := box12077_13_gram2_run0Rows.map Grid.ofRows
private theorem box12077_13_gram2_run0_eq : (box12077_13_gram1_left.bind (run row12077Orientation.signs 1 0x84a5)) = box12077_13_gram2_run0 := by decide +kernel

private theorem box12077_13_gram2_run : box12077_13_gram1_left.bind (run row12077Orientation.signs 1 0x84a5) = box12077_13_gram2_run0 :=
  box12077_13_gram2_run0_eq

private def box12077_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram2_run0 0 0 10 11 (-163640562402262) false).map Grid.toRows)
private def box12077_13_gram2_left : Option (Grid 12) := box12077_13_gram2_leftRows.map Grid.ofRows
private theorem box12077_13_gram2_left_eq : splitChild? row12077Orientation.signs box12077_13_gram2_run0 0 0 10 11 (-163640562402262) false = box12077_13_gram2_left := by decide +kernel

private def box12077_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram2_run0 0 0 10 11 (-163640562402262) true).map Grid.toRows)
private def box12077_13_gram2_right : Option (Grid 12) := box12077_13_gram2_rightRows.map Grid.ofRows
private theorem box12077_13_gram2_right_eq : splitChild? row12077Orientation.signs box12077_13_gram2_run0 0 0 10 11 (-163640562402262) true = box12077_13_gram2_right := by decide +kernel

private def box12077_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram2_left.bind (run row12077Orientation.signs 4 0x84b9a3b8b4a8a3b7))).map Grid.toRows)
private def box12077_13_gram3_run0 : Option (Grid 12) := box12077_13_gram3_run0Rows.map Grid.ofRows
private theorem box12077_13_gram3_run0_eq : (box12077_13_gram2_left.bind (run row12077Orientation.signs 4 0x84b9a3b8b4a8a3b7)) = box12077_13_gram3_run0 := by decide +kernel

private theorem box12077_13_gram3_run : box12077_13_gram2_left.bind (run row12077Orientation.signs 4 0x84b9a3b8b4a8a3b7) = box12077_13_gram3_run0 :=
  box12077_13_gram3_run0_eq

private def box12077_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram3_run0 0 0 8 10 (-158974129434861) false).map Grid.toRows)
private def box12077_13_gram3_left : Option (Grid 12) := box12077_13_gram3_leftRows.map Grid.ofRows
private theorem box12077_13_gram3_left_eq : splitChild? row12077Orientation.signs box12077_13_gram3_run0 0 0 8 10 (-158974129434861) false = box12077_13_gram3_left := by decide +kernel

private def box12077_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram3_run0 0 0 8 10 (-158974129434861) true).map Grid.toRows)
private def box12077_13_gram3_right : Option (Grid 12) := box12077_13_gram3_rightRows.map Grid.ofRows
private theorem box12077_13_gram3_right_eq : splitChild? row12077Orientation.signs box12077_13_gram3_run0 0 0 8 10 (-158974129434861) true = box12077_13_gram3_right := by decide +kernel

private def box12077_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684))).map Grid.toRows)
private def box12077_13_gram4_run0 : Option (Grid 12) := box12077_13_gram4_run0Rows.map Grid.ofRows
private theorem box12077_13_gram4_run0_eq : (box12077_13_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684)) = box12077_13_gram4_run0 := by decide +kernel

private theorem box12077_13_gram4_run : box12077_13_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684) = box12077_13_gram4_run0 :=
  box12077_13_gram4_run0_eq

def box12077_13_gram4 : Tree 12 := .close 2 0xb0a6a684
private theorem box12077_13_gram4_checked : box12077_13_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram4_run (by decide +kernel)

private def box12077_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram3_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_13_gram5_run0 : Option (Grid 12) := box12077_13_gram5_run0Rows.map Grid.ofRows
private theorem box12077_13_gram5_run0_eq : (box12077_13_gram3_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_13_gram5_run0 := by decide +kernel

private theorem box12077_13_gram5_run : box12077_13_gram3_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_13_gram5_run0 :=
  box12077_13_gram5_run0_eq

private def box12077_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram5_run0 0 0 10 11 (-186300274118918) false).map Grid.toRows)
private def box12077_13_gram5_left : Option (Grid 12) := box12077_13_gram5_leftRows.map Grid.ofRows
private theorem box12077_13_gram5_left_eq : splitChild? row12077Orientation.signs box12077_13_gram5_run0 0 0 10 11 (-186300274118918) false = box12077_13_gram5_left := by decide +kernel

private def box12077_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram5_run0 0 0 10 11 (-186300274118918) true).map Grid.toRows)
private def box12077_13_gram5_right : Option (Grid 12) := box12077_13_gram5_rightRows.map Grid.ofRows
private theorem box12077_13_gram5_right_eq : splitChild? row12077Orientation.signs box12077_13_gram5_run0 0 0 10 11 (-186300274118918) true = box12077_13_gram5_right := by decide +kernel

private def box12077_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram5_left.bind (run row12077Orientation.signs 32 0xb1a4a164a6b36132ba71a361a6412130321021a991b8a9b7a1b7b1a76184a164816497b381b3618361306398a1b7b3a7b19460848193b173917360324031326093b843b8a3b7b3a793b643a6a6846084403184b964b9a9b8a6b8a3b863b843b8b4a8a3b7b3a7))).map Grid.toRows)
private def box12077_13_gram6_run0 : Option (Grid 12) := box12077_13_gram6_run0Rows.map Grid.ofRows
private theorem box12077_13_gram6_run0_eq : (box12077_13_gram5_left.bind (run row12077Orientation.signs 32 0xb1a4a164a6b36132ba71a361a6412130321021a991b8a9b7a1b7b1a76184a164816497b381b3618361306398a1b7b3a7b19460848193b173917360324031326093b843b8a3b7b3a793b643a6a6846084403184b964b9a9b8a6b8a3b863b843b8b4a8a3b7b3a7)) = box12077_13_gram6_run0 := by decide +kernel

private def box12077_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram6_run0.bind (run row12077Orientation.signs 19 0xb1a4a164a6b36132ba71a361a6412130321021a991b8a9b7a1b7b1a76184a164816497b381b3))).map Grid.toRows)
private def box12077_13_gram6_run32 : Option (Grid 12) := box12077_13_gram6_run32Rows.map Grid.ofRows
private theorem box12077_13_gram6_run32_eq : (box12077_13_gram6_run0.bind (run row12077Orientation.signs 19 0xb1a4a164a6b36132ba71a361a6412130321021a991b8a9b7a1b7b1a76184a164816497b381b3)) = box12077_13_gram6_run32 := by decide +kernel

private theorem box12077_13_gram6_run : box12077_13_gram5_left.bind (run row12077Orientation.signs 51 0xb1a4a164a6b36132ba71a361a6412130321021a991b8a9b7a1b7b1a76184a164816497b381b3618361306398a1b7b3a7b19460848193b173917360324031326093b843b8a3b7b3a793b643a6a6846084403184b964b9a9b8a6b8a3b863b843b8b4a8a3b7b3a7) = box12077_13_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 19 0xb1a4a164a6b36132ba71a361a6412130321021a991b8a9b7a1b7b1a76184a164816497b381b3618361306398a1b7b3a7b19460848193b173917360324031326093b843b8a3b7b3a793b643a6a6846084403184b964b9a9b8a6b8a3b863b843b8b4a8a3b7b3a7 box12077_13_gram6_run0_eq (box12077_13_gram6_run32_eq)

def box12077_13_gram6 : Tree 12 := .close 51 0xb1a4a164a6b36132ba71a361a6412130321021a991b8a9b7a1b7b1a76184a164816497b381b3618361306398a1b7b3a7b19460848193b173917360324031326093b843b8a3b7b3a793b643a6a6846084403184b964b9a9b8a6b8a3b863b843b8b4a8a3b7b3a7
private theorem box12077_13_gram6_checked : box12077_13_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram6_run (by decide +kernel)

private def box12077_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram5_right.bind (run row12077Orientation.signs 9 0x61836398819393b8b3a793b663b8a3b7b3a7))).map Grid.toRows)
private def box12077_13_gram7_run0 : Option (Grid 12) := box12077_13_gram7_run0Rows.map Grid.ofRows
private theorem box12077_13_gram7_run0_eq : (box12077_13_gram5_right.bind (run row12077Orientation.signs 9 0x61836398819393b8b3a793b663b8a3b7b3a7)) = box12077_13_gram7_run0 := by decide +kernel

private theorem box12077_13_gram7_run : box12077_13_gram5_right.bind (run row12077Orientation.signs 9 0x61836398819393b8b3a793b663b8a3b7b3a7) = box12077_13_gram7_run0 :=
  box12077_13_gram7_run0_eq

private def box12077_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram7_run0 0 0 8 10 (-137092156546106) false).map Grid.toRows)
private def box12077_13_gram7_left : Option (Grid 12) := box12077_13_gram7_leftRows.map Grid.ofRows
private theorem box12077_13_gram7_left_eq : splitChild? row12077Orientation.signs box12077_13_gram7_run0 0 0 8 10 (-137092156546106) false = box12077_13_gram7_left := by decide +kernel

private def box12077_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram7_run0 0 0 8 10 (-137092156546106) true).map Grid.toRows)
private def box12077_13_gram7_right : Option (Grid 12) := box12077_13_gram7_rightRows.map Grid.ofRows
private theorem box12077_13_gram7_right_eq : splitChild? row12077Orientation.signs box12077_13_gram7_run0 0 0 8 10 (-137092156546106) true = box12077_13_gram7_right := by decide +kernel

private def box12077_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram7_left.bind (run row12077Orientation.signs 32 0x61a461848163a653a362536265326132324161302130321021a943b865a863986198a1b7b3a732a64286a685b194a68481936583b17391738173a16387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a7a385a285a684))).map Grid.toRows)
private def box12077_13_gram8_run0 : Option (Grid 12) := box12077_13_gram8_run0Rows.map Grid.ofRows
private theorem box12077_13_gram8_run0_eq : (box12077_13_gram7_left.bind (run row12077Orientation.signs 32 0x61a461848163a653a362536265326132324161302130321021a943b865a863986198a1b7b3a732a64286a685b194a68481936583b17391738173a16387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a7a385a285a684)) = box12077_13_gram8_run0 := by decide +kernel

private def box12077_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram8_run0.bind (run row12077Orientation.signs 13 0x61a461848163a653a362536265326132324161302130321021a9))).map Grid.toRows)
private def box12077_13_gram8_run32 : Option (Grid 12) := box12077_13_gram8_run32Rows.map Grid.ofRows
private theorem box12077_13_gram8_run32_eq : (box12077_13_gram8_run0.bind (run row12077Orientation.signs 13 0x61a461848163a653a362536265326132324161302130321021a9)) = box12077_13_gram8_run32 := by decide +kernel

private theorem box12077_13_gram8_run : box12077_13_gram7_left.bind (run row12077Orientation.signs 45 0x61a461848163a653a362536265326132324161302130321021a943b865a863986198a1b7b3a732a64286a685b194a68481936583b17391738173a16387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a7a385a285a684) = box12077_13_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 13 0x61a461848163a653a362536265326132324161302130321021a943b865a863986198a1b7b3a732a64286a685b194a68481936583b17391738173a16387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a7a385a285a684 box12077_13_gram8_run0_eq (box12077_13_gram8_run32_eq)

def box12077_13_gram8 : Tree 12 := .close 45 0x61a461848163a653a362536265326132324161302130321021a943b865a863986198a1b7b3a732a64286a685b194a68481936583b17391738173a16387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a7a385a285a684
private theorem box12077_13_gram8_checked : box12077_13_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram8_run (by decide +kernel)

private def box12077_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram7_right.bind (run row12077Orientation.signs 4 0x403143a6a684a6b8))).map Grid.toRows)
private def box12077_13_gram9_run0 : Option (Grid 12) := box12077_13_gram9_run0Rows.map Grid.ofRows
private theorem box12077_13_gram9_run0_eq : (box12077_13_gram7_right.bind (run row12077Orientation.signs 4 0x403143a6a684a6b8)) = box12077_13_gram9_run0 := by decide +kernel

private theorem box12077_13_gram9_run : box12077_13_gram7_right.bind (run row12077Orientation.signs 4 0x403143a6a684a6b8) = box12077_13_gram9_run0 :=
  box12077_13_gram9_run0_eq

private def box12077_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram9_run0 0 0 10 11 (-174970418260590) false).map Grid.toRows)
private def box12077_13_gram9_left : Option (Grid 12) := box12077_13_gram9_leftRows.map Grid.ofRows
private theorem box12077_13_gram9_left_eq : splitChild? row12077Orientation.signs box12077_13_gram9_run0 0 0 10 11 (-174970418260590) false = box12077_13_gram9_left := by decide +kernel

private def box12077_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram9_run0 0 0 10 11 (-174970418260590) true).map Grid.toRows)
private def box12077_13_gram9_right : Option (Grid 12) := box12077_13_gram9_rightRows.map Grid.ofRows
private theorem box12077_13_gram9_right_eq : splitChild? row12077Orientation.signs box12077_13_gram9_run0 0 0 10 11 (-174970418260590) true = box12077_13_gram9_right := by decide +kernel

private def box12077_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram9_left.bind (run row12077Orientation.signs 32 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a164819391836183b17381636130213093b86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084a16397ba74baa6b984b964b9b4a9a9b8a6b8a3b8a3b7))).map Grid.toRows)
private def box12077_13_gram10_run0 : Option (Grid 12) := box12077_13_gram10_run0Rows.map Grid.ofRows
private theorem box12077_13_gram10_run0_eq : (box12077_13_gram9_left.bind (run row12077Orientation.signs 32 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a164819391836183b17381636130213093b86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084a16397ba74baa6b984b964b9b4a9a9b8a6b8a3b8a3b7)) = box12077_13_gram10_run0 := by decide +kernel

private def box12077_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram10_run0.bind (run row12077Orientation.signs 32 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a1648193))).map Grid.toRows)
private def box12077_13_gram10_run32 : Option (Grid 12) := box12077_13_gram10_run32Rows.map Grid.ofRows
private theorem box12077_13_gram10_run32_eq : (box12077_13_gram10_run0.bind (run row12077Orientation.signs 32 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a1648193)) = box12077_13_gram10_run32 := by decide +kernel

private def box12077_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram10_run32.bind (run row12077Orientation.signs 2 0x92319321))).map Grid.toRows)
private def box12077_13_gram10_run64 : Option (Grid 12) := box12077_13_gram10_run64Rows.map Grid.ofRows
private theorem box12077_13_gram10_run64_eq : (box12077_13_gram10_run32.bind (run row12077Orientation.signs 2 0x92319321)) = box12077_13_gram10_run64 := by decide +kernel

private theorem box12077_13_gram10_run : box12077_13_gram9_left.bind (run row12077Orientation.signs 66 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a164819391836183b17381636130213093b86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084a16397ba74baa6b984b964b9b4a9a9b8a6b8a3b8a3b7) = box12077_13_gram10_run64 :=
  run_from_eq row12077Orientation.signs 32 34 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a164819391836183b17381636130213093b86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084a16397ba74baa6b984b964b9b4a9a9b8a6b8a3b8a3b7 box12077_13_gram10_run0_eq (run_from_eq row12077Orientation.signs 32 2 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a1648193 box12077_13_gram10_run32_eq (box12077_13_gram10_run64_eq))

def box12077_13_gram10 : Tree 12 := .close 66 0x923193212130321021a993b891b8a1b7b3a7b1a792b6b28682a5b1a4a364a164b263a263816361a2436161302130321021a963986198a3b7a1b7b1a7b1947194a164819391836183b17381636130213093b86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084a16397ba74baa6b984b964b9b4a9a9b8a6b8a3b8a3b7
private theorem box12077_13_gram10_checked : box12077_13_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram10_run (by decide +kernel)

private def box12077_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram9_right.bind (run row12077Orientation.signs 32 0x923193212130321021a9329892b682b6b295a1949132213032103298219792b682b6b2957295a28591722130321072a9219792b6b286b295a2958295729575a995b893b8b5a8b3a782a6b58675a865a8a3b765a397ba87baa9b8a6b853a8))).map Grid.toRows)
private def box12077_13_gram11_run0 : Option (Grid 12) := box12077_13_gram11_run0Rows.map Grid.ofRows
private theorem box12077_13_gram11_run0_eq : (box12077_13_gram9_right.bind (run row12077Orientation.signs 32 0x923193212130321021a9329892b682b6b295a1949132213032103298219792b682b6b2957295a28591722130321072a9219792b6b286b295a2958295729575a995b893b8b5a8b3a782a6b58675a865a8a3b765a397ba87baa9b8a6b853a8)) = box12077_13_gram11_run0 := by decide +kernel

private def box12077_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram11_run0.bind (run row12077Orientation.signs 15 0x923193212130321021a9329892b682b6b295a19491322130321032982197))).map Grid.toRows)
private def box12077_13_gram11_run32 : Option (Grid 12) := box12077_13_gram11_run32Rows.map Grid.ofRows
private theorem box12077_13_gram11_run32_eq : (box12077_13_gram11_run0.bind (run row12077Orientation.signs 15 0x923193212130321021a9329892b682b6b295a19491322130321032982197)) = box12077_13_gram11_run32 := by decide +kernel

private theorem box12077_13_gram11_run : box12077_13_gram9_right.bind (run row12077Orientation.signs 47 0x923193212130321021a9329892b682b6b295a1949132213032103298219792b682b6b2957295a28591722130321072a9219792b6b286b295a2958295729575a995b893b8b5a8b3a782a6b58675a865a8a3b765a397ba87baa9b8a6b853a8) = box12077_13_gram11_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x923193212130321021a9329892b682b6b295a1949132213032103298219792b682b6b2957295a28591722130321072a9219792b6b286b295a2958295729575a995b893b8b5a8b3a782a6b58675a865a8a3b765a397ba87baa9b8a6b853a8 box12077_13_gram11_run0_eq (box12077_13_gram11_run32_eq)

def box12077_13_gram11 : Tree 12 := .close 47 0x923193212130321021a9329892b682b6b295a1949132213032103298219792b682b6b2957295a28591722130321072a9219792b6b286b295a2958295729575a995b893b8b5a8b3a782a6b58675a865a8a3b765a397ba87baa9b8a6b853a8
private theorem box12077_13_gram11_checked : box12077_13_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram11_run (by decide +kernel)

def box12077_13_gram9 : Tree 12 := .split 4 0x403143a6a684a6b8 10 11 (-174970418260590) box12077_13_gram10 box12077_13_gram11
private theorem box12077_13_gram9_checked : box12077_13_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram9_run box12077_13_gram9_left_eq box12077_13_gram9_right_eq box12077_13_gram10_checked box12077_13_gram11_checked

def box12077_13_gram7 : Tree 12 := .split 9 0x61836398819393b8b3a793b663b8a3b7b3a7 8 10 (-137092156546106) box12077_13_gram8 box12077_13_gram9
private theorem box12077_13_gram7_checked : box12077_13_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram7_run box12077_13_gram7_left_eq box12077_13_gram7_right_eq box12077_13_gram8_checked box12077_13_gram9_checked

def box12077_13_gram5 : Tree 12 := .split 1 0xa285 10 11 (-186300274118918) box12077_13_gram6 box12077_13_gram7
private theorem box12077_13_gram5_checked : box12077_13_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram5_run box12077_13_gram5_left_eq box12077_13_gram5_right_eq box12077_13_gram6_checked box12077_13_gram7_checked

def box12077_13_gram3 : Tree 12 := .split 4 0x84b9a3b8b4a8a3b7 8 10 (-158974129434861) box12077_13_gram4 box12077_13_gram5
private theorem box12077_13_gram3_checked : box12077_13_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram3_run box12077_13_gram3_left_eq box12077_13_gram3_right_eq box12077_13_gram4_checked box12077_13_gram5_checked

private theorem box12077_13_gram12_run : box12077_13_gram2_right.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram2_right :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram2_right

private def box12077_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram2_right 0 0 8 10 (-158974129434861) false).map Grid.toRows)
private def box12077_13_gram12_left : Option (Grid 12) := box12077_13_gram12_leftRows.map Grid.ofRows
private theorem box12077_13_gram12_left_eq : splitChild? row12077Orientation.signs box12077_13_gram2_right 0 0 8 10 (-158974129434861) false = box12077_13_gram12_left := by decide +kernel

private def box12077_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram2_right 0 0 8 10 (-158974129434861) true).map Grid.toRows)
private def box12077_13_gram12_right : Option (Grid 12) := box12077_13_gram12_rightRows.map Grid.ofRows
private theorem box12077_13_gram12_right_eq : splitChild? row12077Orientation.signs box12077_13_gram2_right 0 0 8 10 (-158974129434861) true = box12077_13_gram12_right := by decide +kernel

private def box12077_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram12_left.bind (run row12077Orientation.signs 24 0xa16361a2a192a362913221303210a6b921a993b632a6a295a984a6849184a1636130a6b984b9a9b863b8b4a8b3a7a385))).map Grid.toRows)
private def box12077_13_gram13_run0 : Option (Grid 12) := box12077_13_gram13_run0Rows.map Grid.ofRows
private theorem box12077_13_gram13_run0_eq : (box12077_13_gram12_left.bind (run row12077Orientation.signs 24 0xa16361a2a192a362913221303210a6b921a993b632a6a295a984a6849184a1636130a6b984b9a9b863b8b4a8b3a7a385)) = box12077_13_gram13_run0 := by decide +kernel

private theorem box12077_13_gram13_run : box12077_13_gram12_left.bind (run row12077Orientation.signs 24 0xa16361a2a192a362913221303210a6b921a993b632a6a295a984a6849184a1636130a6b984b9a9b863b8b4a8b3a7a385) = box12077_13_gram13_run0 :=
  box12077_13_gram13_run0_eq

def box12077_13_gram13 : Tree 12 := .close 24 0xa16361a2a192a362913221303210a6b921a993b632a6a295a984a6849184a1636130a6b984b9a9b863b8b4a8b3a7a385
private theorem box12077_13_gram13_checked : box12077_13_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram13_run (by decide +kernel)

private def box12077_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285))).map Grid.toRows)
private def box12077_13_gram14_run0 : Option (Grid 12) := box12077_13_gram14_run0Rows.map Grid.ofRows
private theorem box12077_13_gram14_run0_eq : (box12077_13_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285)) = box12077_13_gram14_run0 := by decide +kernel

private theorem box12077_13_gram14_run : box12077_13_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285) = box12077_13_gram14_run0 :=
  box12077_13_gram14_run0_eq

private def box12077_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram14_run0 0 0 10 11 (-140980850685607) false).map Grid.toRows)
private def box12077_13_gram14_left : Option (Grid 12) := box12077_13_gram14_leftRows.map Grid.ofRows
private theorem box12077_13_gram14_left_eq : splitChild? row12077Orientation.signs box12077_13_gram14_run0 0 0 10 11 (-140980850685607) false = box12077_13_gram14_left := by decide +kernel

private def box12077_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram14_run0 0 0 10 11 (-140980850685607) true).map Grid.toRows)
private def box12077_13_gram14_right : Option (Grid 12) := box12077_13_gram14_rightRows.map Grid.ofRows
private theorem box12077_13_gram14_right_eq : splitChild? row12077Orientation.signs box12077_13_gram14_run0 0 0 10 11 (-140980850685607) true = box12077_13_gram14_right := by decide +kernel

private def box12077_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7))).map Grid.toRows)
private def box12077_13_gram15_run0 : Option (Grid 12) := box12077_13_gram15_run0Rows.map Grid.ofRows
private theorem box12077_13_gram15_run0_eq : (box12077_13_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7)) = box12077_13_gram15_run0 := by decide +kernel

private theorem box12077_13_gram15_run : box12077_13_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7) = box12077_13_gram15_run0 :=
  box12077_13_gram15_run0_eq

private def box12077_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram15_run0 0 0 8 10 (-137092156546106) false).map Grid.toRows)
private def box12077_13_gram15_left : Option (Grid 12) := box12077_13_gram15_leftRows.map Grid.ofRows
private theorem box12077_13_gram15_left_eq : splitChild? row12077Orientation.signs box12077_13_gram15_run0 0 0 8 10 (-137092156546106) false = box12077_13_gram15_left := by decide +kernel

private def box12077_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram15_run0 0 0 8 10 (-137092156546106) true).map Grid.toRows)
private def box12077_13_gram15_right : Option (Grid 12) := box12077_13_gram15_rightRows.map Grid.ofRows
private theorem box12077_13_gram15_right_eq : splitChild? row12077Orientation.signs box12077_13_gram15_run0 0 0 8 10 (-137092156546106) true = box12077_13_gram15_right := by decide +kernel

private def box12077_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram15_left.bind (run row12077Orientation.signs 32 0x321021a992a632a6a685a16491836183816361a22130321021a965a8639832a6a68565a381939173a1636130a6b893b8639893b6a6856583a6b9a9b8a3b863b853a8b3a7a385a285))).map Grid.toRows)
private def box12077_13_gram16_run0 : Option (Grid 12) := box12077_13_gram16_run0Rows.map Grid.ofRows
private theorem box12077_13_gram16_run0_eq : (box12077_13_gram15_left.bind (run row12077Orientation.signs 32 0x321021a992a632a6a685a16491836183816361a22130321021a965a8639832a6a68565a381939173a1636130a6b893b8639893b6a6856583a6b9a9b8a3b863b853a8b3a7a385a285)) = box12077_13_gram16_run0 := by decide +kernel

private def box12077_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram16_run0.bind (run row12077Orientation.signs 4 0x321021a992a632a6))).map Grid.toRows)
private def box12077_13_gram16_run32 : Option (Grid 12) := box12077_13_gram16_run32Rows.map Grid.ofRows
private theorem box12077_13_gram16_run32_eq : (box12077_13_gram16_run0.bind (run row12077Orientation.signs 4 0x321021a992a632a6)) = box12077_13_gram16_run32 := by decide +kernel

private theorem box12077_13_gram16_run : box12077_13_gram15_left.bind (run row12077Orientation.signs 36 0x321021a992a632a6a685a16491836183816361a22130321021a965a8639832a6a68565a381939173a1636130a6b893b8639893b6a6856583a6b9a9b8a3b863b853a8b3a7a385a285) = box12077_13_gram16_run32 :=
  run_from_eq row12077Orientation.signs 32 4 0x321021a992a632a6a685a16491836183816361a22130321021a965a8639832a6a68565a381939173a1636130a6b893b8639893b6a6856583a6b9a9b8a3b863b853a8b3a7a385a285 box12077_13_gram16_run0_eq (box12077_13_gram16_run32_eq)

def box12077_13_gram16 : Tree 12 := .close 36 0x321021a992a632a6a685a16491836183816361a22130321021a965a8639832a6a68565a381939173a1636130a6b893b8639893b6a6856583a6b9a9b8a3b863b853a8b3a7a385a285
private theorem box12077_13_gram16_checked : box12077_13_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram16_run (by decide +kernel)

private def box12077_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram15_right.bind (run row12077Orientation.signs 32 0x312021a932b8b3a7a385a19491a25392213032102197a19491a22130321072a921977295a285a19491a297ba72a9a9b892b682b6b286b295a2958295ba85a28595b8b5a8a1b7b58665a8658282a697baa9b8a6b8))).map Grid.toRows)
private def box12077_13_gram17_run0 : Option (Grid 12) := box12077_13_gram17_run0Rows.map Grid.ofRows
private theorem box12077_13_gram17_run0_eq : (box12077_13_gram15_right.bind (run row12077Orientation.signs 32 0x312021a932b8b3a7a385a19491a25392213032102197a19491a22130321072a921977295a285a19491a297ba72a9a9b892b682b6b286b295a2958295ba85a28595b8b5a8a1b7b58665a8658282a697baa9b8a6b8)) = box12077_13_gram17_run0 := by decide +kernel

private def box12077_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram17_run0.bind (run row12077Orientation.signs 10 0x312021a932b8b3a7a385a19491a2539221303210))).map Grid.toRows)
private def box12077_13_gram17_run32 : Option (Grid 12) := box12077_13_gram17_run32Rows.map Grid.ofRows
private theorem box12077_13_gram17_run32_eq : (box12077_13_gram17_run0.bind (run row12077Orientation.signs 10 0x312021a932b8b3a7a385a19491a2539221303210)) = box12077_13_gram17_run32 := by decide +kernel

private theorem box12077_13_gram17_run : box12077_13_gram15_right.bind (run row12077Orientation.signs 42 0x312021a932b8b3a7a385a19491a25392213032102197a19491a22130321072a921977295a285a19491a297ba72a9a9b892b682b6b286b295a2958295ba85a28595b8b5a8a1b7b58665a8658282a697baa9b8a6b8) = box12077_13_gram17_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0x312021a932b8b3a7a385a19491a25392213032102197a19491a22130321072a921977295a285a19491a297ba72a9a9b892b682b6b286b295a2958295ba85a28595b8b5a8a1b7b58665a8658282a697baa9b8a6b8 box12077_13_gram17_run0_eq (box12077_13_gram17_run32_eq)

def box12077_13_gram17 : Tree 12 := .close 42 0x312021a932b8b3a7a385a19491a25392213032102197a19491a22130321072a921977295a285a19491a297ba72a9a9b892b682b6b286b295a2958295ba85a28595b8b5a8a1b7b58665a8658282a697baa9b8a6b8
private theorem box12077_13_gram17_checked : box12077_13_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram17_run (by decide +kernel)

def box12077_13_gram15 : Tree 12 := .split 3 0xa6b9a9b8a3b7 8 10 (-137092156546106) box12077_13_gram16 box12077_13_gram17
private theorem box12077_13_gram15_checked : box12077_13_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram15_run box12077_13_gram15_left_eq box12077_13_gram15_right_eq box12077_13_gram16_checked box12077_13_gram17_checked

private def box12077_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram14_right.bind (run row12077Orientation.signs 13 0xa098a9b6a8b6a68565a8a685658282a682b9b2a9a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_13_gram18_run0 : Option (Grid 12) := box12077_13_gram18_run0Rows.map Grid.ofRows
private theorem box12077_13_gram18_run0_eq : (box12077_13_gram14_right.bind (run row12077Orientation.signs 13 0xa098a9b6a8b6a68565a8a685658282a682b9b2a9a6b8a6b9a9b8)) = box12077_13_gram18_run0 := by decide +kernel

private theorem box12077_13_gram18_run : box12077_13_gram14_right.bind (run row12077Orientation.signs 13 0xa098a9b6a8b6a68565a8a685658282a682b9b2a9a6b8a6b9a9b8) = box12077_13_gram18_run0 :=
  box12077_13_gram18_run0_eq

def box12077_13_gram18 : Tree 12 := .close 13 0xa098a9b6a8b6a68565a8a685658282a682b9b2a9a6b8a6b9a9b8
private theorem box12077_13_gram18_checked : box12077_13_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram18_run (by decide +kernel)

def box12077_13_gram14 : Tree 12 := .split 2 0xa685a285 10 11 (-140980850685607) box12077_13_gram15 box12077_13_gram18
private theorem box12077_13_gram14_checked : box12077_13_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram14_run box12077_13_gram14_left_eq box12077_13_gram14_right_eq box12077_13_gram15_checked box12077_13_gram18_checked

def box12077_13_gram12 : Tree 12 := .split 0 0x0 8 10 (-158974129434861) box12077_13_gram13 box12077_13_gram14
private theorem box12077_13_gram12_checked : box12077_13_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram12_run box12077_13_gram12_left_eq box12077_13_gram12_right_eq box12077_13_gram13_checked box12077_13_gram14_checked

def box12077_13_gram2 : Tree 12 := .split 1 0x84a5 10 11 (-163640562402262) box12077_13_gram3 box12077_13_gram12
theorem box12077_13_gram2_checked : box12077_13_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram2_run box12077_13_gram2_left_eq box12077_13_gram2_right_eq box12077_13_gram3_checked box12077_13_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

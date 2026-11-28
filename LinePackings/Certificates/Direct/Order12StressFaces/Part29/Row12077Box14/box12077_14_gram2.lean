module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds

/-! # Gram checks for row 12077 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram1_left.bind (run row12077Orientation.signs 2 0x84a582a5))).map Grid.toRows)
private def box12077_14_gram2_run0 : Option (Grid 12) := box12077_14_gram2_run0Rows.map Grid.ofRows
private theorem box12077_14_gram2_run0_eq : (box12077_14_gram1_left.bind (run row12077Orientation.signs 2 0x84a582a5)) = box12077_14_gram2_run0 := by decide +kernel

private theorem box12077_14_gram2_run : box12077_14_gram1_left.bind (run row12077Orientation.signs 2 0x84a582a5) = box12077_14_gram2_run0 :=
  box12077_14_gram2_run0_eq

private def box12077_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram2_run0 0 0 10 11 (-164191656871557) false).map Grid.toRows)
private def box12077_14_gram2_left : Option (Grid 12) := box12077_14_gram2_leftRows.map Grid.ofRows
private theorem box12077_14_gram2_left_eq : splitChild? row12077Orientation.signs box12077_14_gram2_run0 0 0 10 11 (-164191656871557) false = box12077_14_gram2_left := by decide +kernel

private def box12077_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram2_run0 0 0 10 11 (-164191656871557) true).map Grid.toRows)
private def box12077_14_gram2_right : Option (Grid 12) := box12077_14_gram2_rightRows.map Grid.ofRows
private theorem box12077_14_gram2_right_eq : splitChild? row12077Orientation.signs box12077_14_gram2_run0 0 0 10 11 (-164191656871557) true = box12077_14_gram2_right := by decide +kernel

private def box12077_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram2_left.bind (run row12077Orientation.signs 7 0x93b663b8b3a784b9a3b8b4a8a3b7))).map Grid.toRows)
private def box12077_14_gram3_run0 : Option (Grid 12) := box12077_14_gram3_run0Rows.map Grid.ofRows
private theorem box12077_14_gram3_run0_eq : (box12077_14_gram2_left.bind (run row12077Orientation.signs 7 0x93b663b8b3a784b9a3b8b4a8a3b7)) = box12077_14_gram3_run0 := by decide +kernel

private theorem box12077_14_gram3_run : box12077_14_gram2_left.bind (run row12077Orientation.signs 7 0x93b663b8b3a784b9a3b8b4a8a3b7) = box12077_14_gram3_run0 :=
  box12077_14_gram3_run0_eq

private def box12077_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram3_run0 0 0 8 10 (-158531125408842) false).map Grid.toRows)
private def box12077_14_gram3_left : Option (Grid 12) := box12077_14_gram3_leftRows.map Grid.ofRows
private theorem box12077_14_gram3_left_eq : splitChild? row12077Orientation.signs box12077_14_gram3_run0 0 0 8 10 (-158531125408842) false = box12077_14_gram3_left := by decide +kernel

private def box12077_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram3_run0 0 0 8 10 (-158531125408842) true).map Grid.toRows)
private def box12077_14_gram3_right : Option (Grid 12) := box12077_14_gram3_rightRows.map Grid.ofRows
private theorem box12077_14_gram3_right_eq : splitChild? row12077Orientation.signs box12077_14_gram3_run0 0 0 8 10 (-158531125408842) true = box12077_14_gram3_right := by decide +kernel

private def box12077_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684))).map Grid.toRows)
private def box12077_14_gram4_run0 : Option (Grid 12) := box12077_14_gram4_run0Rows.map Grid.ofRows
private theorem box12077_14_gram4_run0_eq : (box12077_14_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684)) = box12077_14_gram4_run0 := by decide +kernel

private theorem box12077_14_gram4_run : box12077_14_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684) = box12077_14_gram4_run0 :=
  box12077_14_gram4_run0_eq

def box12077_14_gram4 : Tree 12 := .close 2 0xb0a6a684
private theorem box12077_14_gram4_checked : box12077_14_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram4_run (by decide +kernel)

private def box12077_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram3_right.bind (run row12077Orientation.signs 2 0xa6b8a285))).map Grid.toRows)
private def box12077_14_gram5_run0 : Option (Grid 12) := box12077_14_gram5_run0Rows.map Grid.ofRows
private theorem box12077_14_gram5_run0_eq : (box12077_14_gram3_right.bind (run row12077Orientation.signs 2 0xa6b8a285)) = box12077_14_gram5_run0 := by decide +kernel

private theorem box12077_14_gram5_run : box12077_14_gram3_right.bind (run row12077Orientation.signs 2 0xa6b8a285) = box12077_14_gram5_run0 :=
  box12077_14_gram5_run0_eq

private def box12077_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram5_run0 0 0 10 11 (-186760539307032) false).map Grid.toRows)
private def box12077_14_gram5_left : Option (Grid 12) := box12077_14_gram5_leftRows.map Grid.ofRows
private theorem box12077_14_gram5_left_eq : splitChild? row12077Orientation.signs box12077_14_gram5_run0 0 0 10 11 (-186760539307032) false = box12077_14_gram5_left := by decide +kernel

private def box12077_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram5_run0 0 0 10 11 (-186760539307032) true).map Grid.toRows)
private def box12077_14_gram5_right : Option (Grid 12) := box12077_14_gram5_rightRows.map Grid.ofRows
private theorem box12077_14_gram5_right_eq : splitChild? row12077Orientation.signs box12077_14_gram5_run0 0 0 10 11 (-186760539307032) true = box12077_14_gram5_right := by decide +kernel

private def box12077_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram5_left.bind (run row12077Orientation.signs 32 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b163604360324081436132606130213093b843b863986198a3b7a1b7b3a7b194608481b38193b173917360324031326093b843b8a3b7b3a743a6a6846084403184b964b9a9b8a6b8a3b843b8b4a8a3b7))).map Grid.toRows)
private def box12077_14_gram6_run0 : Option (Grid 12) := box12077_14_gram6_run0Rows.map Grid.ofRows
private theorem box12077_14_gram6_run0_eq : (box12077_14_gram5_left.bind (run row12077Orientation.signs 32 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b163604360324081436132606130213093b843b863986198a3b7a1b7b3a7b194608481b38193b173917360324031326093b843b8a3b7b3a743a6a6846084403184b964b9a9b8a6b8a3b843b8b4a8a3b7)) = box12077_14_gram6_run0 := by decide +kernel

private def box12077_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram6_run0.bind (run row12077Orientation.signs 32 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b1636043603240814361326061302130))).map Grid.toRows)
private def box12077_14_gram6_run32 : Option (Grid 12) := box12077_14_gram6_run32Rows.map Grid.ofRows
private theorem box12077_14_gram6_run32_eq : (box12077_14_gram6_run0.bind (run row12077Orientation.signs 32 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b1636043603240814361326061302130)) = box12077_14_gram6_run32 := by decide +kernel

private def box12077_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram6_run32.bind (run row12077Orientation.signs 5 0xb19691a461a4a6b3a163))).map Grid.toRows)
private def box12077_14_gram6_run64 : Option (Grid 12) := box12077_14_gram6_run64Rows.map Grid.ofRows
private theorem box12077_14_gram6_run64_eq : (box12077_14_gram6_run32.bind (run row12077Orientation.signs 5 0xb19691a461a4a6b3a163)) = box12077_14_gram6_run64 := by decide +kernel

private theorem box12077_14_gram6_run : box12077_14_gram5_left.bind (run row12077Orientation.signs 69 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b163604360324081436132606130213093b843b863986198a3b7a1b7b3a7b194608481b38193b173917360324031326093b843b8a3b7b3a743a6a6846084403184b964b9a9b8a6b8a3b843b8b4a8a3b7) = box12077_14_gram6_run64 :=
  run_from_eq row12077Orientation.signs 32 37 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b163604360324081436132606130213093b843b863986198a3b7a1b7b3a7b194608481b38193b173917360324031326093b843b8a3b7b3a743a6a6846084403184b964b9a9b8a6b8a3b843b8b4a8a3b7 box12077_14_gram6_run0_eq (run_from_eq row12077Orientation.signs 32 5 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b1636043603240814361326061302130 box12077_14_gram6_run32_eq (box12077_14_gram6_run64_eq))

def box12077_14_gram6 : Tree 12 := .close 69 0xb19691a461a4a6b3a163a6436132a6b1ba71a3614361a64161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b381b361b36183b163604360324081436132606130213093b843b863986198a3b7a1b7b3a7b194608481b38193b173917360324031326093b843b8a3b7b3a743a6a6846084403184b964b9a9b8a6b8a3b843b8b4a8a3b7
private theorem box12077_14_gram6_checked : box12077_14_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram6_run (by decide +kernel)

private def box12077_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram5_right.bind (run row12077Orientation.signs 8 0x6398613093b86398b3a793b8a3b7b3a7))).map Grid.toRows)
private def box12077_14_gram7_run0 : Option (Grid 12) := box12077_14_gram7_run0Rows.map Grid.ofRows
private theorem box12077_14_gram7_run0_eq : (box12077_14_gram5_right.bind (run row12077Orientation.signs 8 0x6398613093b86398b3a793b8a3b7b3a7)) = box12077_14_gram7_run0 := by decide +kernel

private theorem box12077_14_gram7_run : box12077_14_gram5_right.bind (run row12077Orientation.signs 8 0x6398613093b86398b3a793b8a3b7b3a7) = box12077_14_gram7_run0 :=
  box12077_14_gram7_run0_eq

private def box12077_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram7_run0 0 0 8 10 (-136905664883820) false).map Grid.toRows)
private def box12077_14_gram7_left : Option (Grid 12) := box12077_14_gram7_leftRows.map Grid.ofRows
private theorem box12077_14_gram7_left_eq : splitChild? row12077Orientation.signs box12077_14_gram7_run0 0 0 8 10 (-136905664883820) false = box12077_14_gram7_left := by decide +kernel

private def box12077_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram7_run0 0 0 8 10 (-136905664883820) true).map Grid.toRows)
private def box12077_14_gram7_right : Option (Grid 12) := box12077_14_gram7_rightRows.map Grid.ofRows
private theorem box12077_14_gram7_right_eq : splitChild? row12077Orientation.signs box12077_14_gram7_run0 0 0 8 10 (-136905664883820) true = box12077_14_gram7_right := by decide +kernel

private def box12077_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram7_left.bind (run row12077Orientation.signs 32 0x61a4a164a653a36253626532613232412130321021a943b865a863986198a9b7a1b7b3a732a64286a685b194a684a164819365836183b17391738173a1639753814387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a743a6a385a285a684))).map Grid.toRows)
private def box12077_14_gram8_run0 : Option (Grid 12) := box12077_14_gram8_run0Rows.map Grid.ofRows
private theorem box12077_14_gram8_run0_eq : (box12077_14_gram7_left.bind (run row12077Orientation.signs 32 0x61a4a164a653a36253626532613232412130321021a943b865a863986198a9b7a1b7b3a732a64286a685b194a684a164819365836183b17391738173a1639753814387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a743a6a385a285a684)) = box12077_14_gram8_run0 := by decide +kernel

private def box12077_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram8_run0.bind (run row12077Orientation.signs 17 0x61a4a164a653a36253626532613232412130321021a943b865a863986198a9b7a1b7))).map Grid.toRows)
private def box12077_14_gram8_run32 : Option (Grid 12) := box12077_14_gram8_run32Rows.map Grid.ofRows
private theorem box12077_14_gram8_run32_eq : (box12077_14_gram8_run0.bind (run row12077Orientation.signs 17 0x61a4a164a653a36253626532613232412130321021a943b865a863986198a9b7a1b7)) = box12077_14_gram8_run32 := by decide +kernel

private theorem box12077_14_gram8_run : box12077_14_gram7_left.bind (run row12077Orientation.signs 49 0x61a4a164a653a36253626532613232412130321021a943b865a863986198a9b7a1b7b3a732a64286a685b194a684a164819365836183b17391738173a1639753814387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a743a6a385a285a684) = box12077_14_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 17 0x61a4a164a653a36253626532613232412130321021a943b865a863986198a9b7a1b7b3a732a64286a685b194a684a164819365836183b17391738173a1639753814387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a743a6a385a285a684 box12077_14_gram8_run0_eq (box12077_14_gram8_run32_eq)

def box12077_14_gram8 : Tree 12 := .close 49 0x61a4a164a653a36253626532613232412130321021a943b865a863986198a9b7a1b7b3a732a64286a685b194a684a164819365836183b17391738173a1639753814387ba84b964b942b9a9b8a6b8a3b893b8b4a853a8a3b7b3a743a6a385a285a684
private theorem box12077_14_gram8_checked : box12077_14_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram8_run (by decide +kernel)

private def box12077_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram7_right.bind (run row12077Orientation.signs 4 0x403143a6a684a6b8))).map Grid.toRows)
private def box12077_14_gram9_run0 : Option (Grid 12) := box12077_14_gram9_run0Rows.map Grid.ofRows
private theorem box12077_14_gram9_run0_eq : (box12077_14_gram7_right.bind (run row12077Orientation.signs 4 0x403143a6a684a6b8)) = box12077_14_gram9_run0 := by decide +kernel

private theorem box12077_14_gram9_run : box12077_14_gram7_right.bind (run row12077Orientation.signs 4 0x403143a6a684a6b8) = box12077_14_gram9_run0 :=
  box12077_14_gram9_run0_eq

private def box12077_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram9_run0 0 0 10 11 (-175476098089295) false).map Grid.toRows)
private def box12077_14_gram9_left : Option (Grid 12) := box12077_14_gram9_leftRows.map Grid.ofRows
private theorem box12077_14_gram9_left_eq : splitChild? row12077Orientation.signs box12077_14_gram9_run0 0 0 10 11 (-175476098089295) false = box12077_14_gram9_left := by decide +kernel

private def box12077_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram9_run0 0 0 10 11 (-175476098089295) true).map Grid.toRows)
private def box12077_14_gram9_right : Option (Grid 12) := box12077_14_gram9_rightRows.map Grid.ofRows
private theorem box12077_14_gram9_right_eq : splitChild? row12077Orientation.signs box12077_14_gram9_run0 0 0 10 11 (-175476098089295) true = box12077_14_gram9_right := by decide +kernel

private def box12077_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram9_left.bind (run row12077Orientation.signs 32 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a1638163603232606130213093b865a86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084658397ba74baa6b984b964b9b4a9a9b8a6b8a3b853a8a3b7b3a7))).map Grid.toRows)
private def box12077_14_gram10_run0 : Option (Grid 12) := box12077_14_gram10_run0Rows.map Grid.ofRows
private theorem box12077_14_gram10_run0_eq : (box12077_14_gram9_left.bind (run row12077Orientation.signs 32 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a1638163603232606130213093b865a86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084658397ba74baa6b984b964b9b4a9a9b8a6b8a3b853a8a3b7b3a7)) = box12077_14_gram10_run0 := by decide +kernel

private def box12077_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram10_run0.bind (run row12077Orientation.signs 32 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a16381636032))).map Grid.toRows)
private def box12077_14_gram10_run32 : Option (Grid 12) := box12077_14_gram10_run32Rows.map Grid.ofRows
private theorem box12077_14_gram10_run32_eq : (box12077_14_gram10_run0.bind (run row12077Orientation.signs 32 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a16381636032)) = box12077_14_gram10_run32 := by decide +kernel

private def box12077_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram10_run32.bind (run row12077Orientation.signs 13 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295))).map Grid.toRows)
private def box12077_14_gram10_run64 : Option (Grid 12) := box12077_14_gram10_run64Rows.map Grid.ofRows
private theorem box12077_14_gram10_run64_eq : (box12077_14_gram10_run32.bind (run row12077Orientation.signs 13 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295)) = box12077_14_gram10_run64 := by decide +kernel

private theorem box12077_14_gram10_run : box12077_14_gram9_left.bind (run row12077Orientation.signs 77 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a1638163603232606130213093b865a86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084658397ba74baa6b984b964b9b4a9a9b8a6b8a3b853a8a3b7b3a7) = box12077_14_gram10_run64 :=
  run_from_eq row12077Orientation.signs 32 45 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a1638163603232606130213093b865a86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084658397ba74baa6b984b964b9b4a9a9b8a6b8a3b853a8a3b7b3a7 box12077_14_gram10_run0_eq (run_from_eq row12077Orientation.signs 32 13 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a16381636032 box12077_14_gram10_run32_eq (box12077_14_gram10_run64_eq))

def box12077_14_gram10 : Tree 12 := .close 77 0x9652653292312130321021a993b853b891b8a1b7b3a7b1a7a295b1a47194a364a1648164819361a291327461436161302130321061a921a995b865b8b5a86198a1b7b1a7b586b1947194a16476b391836183b173a1638163603232606130213093b865a86398b3a760848193603240313260a6b893b8a3b7b3a743a6a2956084658397ba74baa6b984b964b9b4a9a9b8a6b8a3b853a8a3b7b3a7
private theorem box12077_14_gram10_checked : box12077_14_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram10_run (by decide +kernel)

private def box12077_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram9_right.bind (run row12077Orientation.signs 32 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183a163213072a9639892b682b6b286b295a295829581936183326075a995b865b893b8b5a8b3a782a6b586a68575a865a88193658397ba87bab4a9a9b8a6b853a8))).map Grid.toRows)
private def box12077_14_gram11_run0 : Option (Grid 12) := box12077_14_gram11_run0Rows.map Grid.ofRows
private theorem box12077_14_gram11_run0_eq : (box12077_14_gram9_right.bind (run row12077Orientation.signs 32 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183a163213072a9639892b682b6b286b295a295829581936183326075a995b865b893b8b5a8b3a782a6b586a68575a865a88193658397ba87bab4a9a9b8a6b853a8)) = box12077_14_gram11_run0 := by decide +kernel

private def box12077_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram11_run0.bind (run row12077Orientation.signs 32 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183))).map Grid.toRows)
private def box12077_14_gram11_run32 : Option (Grid 12) := box12077_14_gram11_run32Rows.map Grid.ofRows
private theorem box12077_14_gram11_run32_eq : (box12077_14_gram11_run0.bind (run row12077Orientation.signs 32 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183)) = box12077_14_gram11_run32 := by decide +kernel

private def box12077_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram11_run32.bind (run row12077Orientation.signs 22 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a29132))).map Grid.toRows)
private def box12077_14_gram11_run64 : Option (Grid 12) := box12077_14_gram11_run64Rows.map Grid.ofRows
private theorem box12077_14_gram11_run64_eq : (box12077_14_gram11_run32.bind (run row12077Orientation.signs 22 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a29132)) = box12077_14_gram11_run64 := by decide +kernel

private theorem box12077_14_gram11_run : box12077_14_gram9_right.bind (run row12077Orientation.signs 86 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183a163213072a9639892b682b6b286b295a295829581936183326075a995b865b893b8b5a8b3a782a6b586a68575a865a88193658397ba87bab4a9a9b8a6b853a8) = box12077_14_gram11_run64 :=
  run_from_eq row12077Orientation.signs 32 54 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183a163213072a9639892b682b6b286b295a295829581936183326075a995b865b893b8b5a8b3a782a6b586a68575a865a88193658397ba87bab4a9a9b8a6b853a8 box12077_14_gram11_run0_eq (run_from_eq row12077Orientation.signs 32 22 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183 box12077_14_gram11_run32_eq (box12077_14_gram11_run64_eq))

def box12077_14_gram11 : Tree 12 := .close 86 0x53b8b3a7a3855362321021a9a1b7b1a792b6a164b26361a2b13291322130321021a96198a164816361a291322130321021a9a16461a2b194a1949132213032102197729591a221303210219792b6b2957295a285a19491a22130321072a9219792b682b6b2957295a2856183a163213072a9639892b682b6b286b295a295829581936183326075a995b865b893b8b5a8b3a782a6b586a68575a865a88193658397ba87bab4a9a9b8a6b853a8
private theorem box12077_14_gram11_checked : box12077_14_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram11_run (by decide +kernel)

def box12077_14_gram9 : Tree 12 := .split 4 0x403143a6a684a6b8 10 11 (-175476098089295) box12077_14_gram10 box12077_14_gram11
private theorem box12077_14_gram9_checked : box12077_14_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram9_run box12077_14_gram9_left_eq box12077_14_gram9_right_eq box12077_14_gram10_checked box12077_14_gram11_checked

def box12077_14_gram7 : Tree 12 := .split 8 0x6398613093b86398b3a793b8a3b7b3a7 8 10 (-136905664883820) box12077_14_gram8 box12077_14_gram9
private theorem box12077_14_gram7_checked : box12077_14_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram7_run box12077_14_gram7_left_eq box12077_14_gram7_right_eq box12077_14_gram8_checked box12077_14_gram9_checked

def box12077_14_gram5 : Tree 12 := .split 2 0xa6b8a285 10 11 (-186760539307032) box12077_14_gram6 box12077_14_gram7
private theorem box12077_14_gram5_checked : box12077_14_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram5_run box12077_14_gram5_left_eq box12077_14_gram5_right_eq box12077_14_gram6_checked box12077_14_gram7_checked

def box12077_14_gram3 : Tree 12 := .split 7 0x93b663b8b3a784b9a3b8b4a8a3b7 8 10 (-158531125408842) box12077_14_gram4 box12077_14_gram5
private theorem box12077_14_gram3_checked : box12077_14_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram3_run box12077_14_gram3_left_eq box12077_14_gram3_right_eq box12077_14_gram4_checked box12077_14_gram5_checked

private theorem box12077_14_gram12_run : box12077_14_gram2_right.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram2_right :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram2_right

private def box12077_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram2_right 0 0 8 10 (-158531125408842) false).map Grid.toRows)
private def box12077_14_gram12_left : Option (Grid 12) := box12077_14_gram12_leftRows.map Grid.ofRows
private theorem box12077_14_gram12_left_eq : splitChild? row12077Orientation.signs box12077_14_gram2_right 0 0 8 10 (-158531125408842) false = box12077_14_gram12_left := by decide +kernel

private def box12077_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram2_right 0 0 8 10 (-158531125408842) true).map Grid.toRows)
private def box12077_14_gram12_right : Option (Grid 12) := box12077_14_gram12_rightRows.map Grid.ofRows
private theorem box12077_14_gram12_right_eq : splitChild? row12077Orientation.signs box12077_14_gram2_right 0 0 8 10 (-158531125408842) true = box12077_14_gram12_right := by decide +kernel

private def box12077_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram12_left.bind (run row12077Orientation.signs 29 0xa192a142913292a1a291a9212130321042a921a932a64286a295a984a6849384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385a684))).map Grid.toRows)
private def box12077_14_gram13_run0 : Option (Grid 12) := box12077_14_gram13_run0Rows.map Grid.ofRows
private theorem box12077_14_gram13_run0_eq : (box12077_14_gram12_left.bind (run row12077Orientation.signs 29 0xa192a142913292a1a291a9212130321042a921a932a64286a295a984a6849384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385a684)) = box12077_14_gram13_run0 := by decide +kernel

private theorem box12077_14_gram13_run : box12077_14_gram12_left.bind (run row12077Orientation.signs 29 0xa192a142913292a1a291a9212130321042a921a932a64286a295a984a6849384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385a684) = box12077_14_gram13_run0 :=
  box12077_14_gram13_run0_eq

def box12077_14_gram13 : Tree 12 := .close 29 0xa192a142913292a1a291a9212130321042a921a932a64286a295a984a6849384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385a684
private theorem box12077_14_gram13_checked : box12077_14_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram13_run (by decide +kernel)

private def box12077_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285))).map Grid.toRows)
private def box12077_14_gram14_run0 : Option (Grid 12) := box12077_14_gram14_run0Rows.map Grid.ofRows
private theorem box12077_14_gram14_run0_eq : (box12077_14_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285)) = box12077_14_gram14_run0 := by decide +kernel

private theorem box12077_14_gram14_run : box12077_14_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285) = box12077_14_gram14_run0 :=
  box12077_14_gram14_run0_eq

private def box12077_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram14_run0 0 0 10 11 (-141622774436083) false).map Grid.toRows)
private def box12077_14_gram14_left : Option (Grid 12) := box12077_14_gram14_leftRows.map Grid.ofRows
private theorem box12077_14_gram14_left_eq : splitChild? row12077Orientation.signs box12077_14_gram14_run0 0 0 10 11 (-141622774436083) false = box12077_14_gram14_left := by decide +kernel

private def box12077_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram14_run0 0 0 10 11 (-141622774436083) true).map Grid.toRows)
private def box12077_14_gram14_right : Option (Grid 12) := box12077_14_gram14_rightRows.map Grid.ofRows
private theorem box12077_14_gram14_right_eq : splitChild? row12077Orientation.signs box12077_14_gram14_run0 0 0 10 11 (-141622774436083) true = box12077_14_gram14_right := by decide +kernel

private def box12077_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram14_left.bind (run row12077Orientation.signs 5 0xa6b984b9b4a9a9b8a3b7))).map Grid.toRows)
private def box12077_14_gram15_run0 : Option (Grid 12) := box12077_14_gram15_run0Rows.map Grid.ofRows
private theorem box12077_14_gram15_run0_eq : (box12077_14_gram14_left.bind (run row12077Orientation.signs 5 0xa6b984b9b4a9a9b8a3b7)) = box12077_14_gram15_run0 := by decide +kernel

private theorem box12077_14_gram15_run : box12077_14_gram14_left.bind (run row12077Orientation.signs 5 0xa6b984b9b4a9a9b8a3b7) = box12077_14_gram15_run0 :=
  box12077_14_gram15_run0_eq

private def box12077_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram15_run0 0 0 8 10 (-136905664883820) false).map Grid.toRows)
private def box12077_14_gram15_left : Option (Grid 12) := box12077_14_gram15_leftRows.map Grid.ofRows
private theorem box12077_14_gram15_left_eq : splitChild? row12077Orientation.signs box12077_14_gram15_run0 0 0 8 10 (-136905664883820) false = box12077_14_gram15_left := by decide +kernel

private def box12077_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram15_run0 0 0 8 10 (-136905664883820) true).map Grid.toRows)
private def box12077_14_gram15_right : Option (Grid 12) := box12077_14_gram15_rightRows.map Grid.ofRows
private theorem box12077_14_gram15_right_eq : splitChild? row12077Orientation.signs box12077_14_gram15_run0 0 0 8 10 (-136905664883820) true = box12077_14_gram15_right := by decide +kernel

private def box12077_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram15_left.bind (run row12077Orientation.signs 32 0x321021a9329892b682b6b295a295a164b263916391a261a22130321021a995b8b5a86398619892a632a6b586a6858193a163816391a261a2213093b865a8639893b632a6a68565a36183a1636130a9b8a6b863b853a8b3a7a385a285a684))).map Grid.toRows)
private def box12077_14_gram16_run0 : Option (Grid 12) := box12077_14_gram16_run0Rows.map Grid.ofRows
private theorem box12077_14_gram16_run0_eq : (box12077_14_gram15_left.bind (run row12077Orientation.signs 32 0x321021a9329892b682b6b295a295a164b263916391a261a22130321021a995b8b5a86398619892a632a6b586a6858193a163816391a261a2213093b865a8639893b632a6a68565a36183a1636130a9b8a6b863b853a8b3a7a385a285a684)) = box12077_14_gram16_run0 := by decide +kernel

private def box12077_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram16_run0.bind (run row12077Orientation.signs 15 0x321021a9329892b682b6b295a295a164b263916391a261a22130321021a9))).map Grid.toRows)
private def box12077_14_gram16_run32 : Option (Grid 12) := box12077_14_gram16_run32Rows.map Grid.ofRows
private theorem box12077_14_gram16_run32_eq : (box12077_14_gram16_run0.bind (run row12077Orientation.signs 15 0x321021a9329892b682b6b295a295a164b263916391a261a22130321021a9)) = box12077_14_gram16_run32 := by decide +kernel

private theorem box12077_14_gram16_run : box12077_14_gram15_left.bind (run row12077Orientation.signs 47 0x321021a9329892b682b6b295a295a164b263916391a261a22130321021a995b8b5a86398619892a632a6b586a6858193a163816391a261a2213093b865a8639893b632a6a68565a36183a1636130a9b8a6b863b853a8b3a7a385a285a684) = box12077_14_gram16_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x321021a9329892b682b6b295a295a164b263916391a261a22130321021a995b8b5a86398619892a632a6b586a6858193a163816391a261a2213093b865a8639893b632a6a68565a36183a1636130a9b8a6b863b853a8b3a7a385a285a684 box12077_14_gram16_run0_eq (box12077_14_gram16_run32_eq)

def box12077_14_gram16 : Tree 12 := .close 47 0x321021a9329892b682b6b295a295a164b263916391a261a22130321021a995b8b5a86398619892a632a6b586a6858193a163816391a261a2213093b865a8639893b632a6a68565a36183a1636130a9b8a6b863b853a8b3a7a385a285a684
private theorem box12077_14_gram16_checked : box12077_14_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram16_run (by decide +kernel)

private def box12077_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram15_right.bind (run row12077Orientation.signs 32 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8a3b7a1b7b3a792b682b6b286b295a2958295ba85a2858265b19491a295b865b8b5a8a1b792b6b586b286a38565a8b194658275a882a697ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_14_gram17_run0 : Option (Grid 12) := box12077_14_gram17_run0Rows.map Grid.ofRows
private theorem box12077_14_gram17_run0_eq : (box12077_14_gram15_right.bind (run row12077Orientation.signs 32 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8a3b7a1b7b3a792b682b6b286b295a2958295ba85a2858265b19491a295b865b8b5a8a1b792b6b586b286a38565a8b194658275a882a697ba87bab4a9a9b8a6b8)) = box12077_14_gram17_run0 := by decide +kernel

private def box12077_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram17_run0.bind (run row12077Orientation.signs 32 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8))).map Grid.toRows)
private def box12077_14_gram17_run32 : Option (Grid 12) := box12077_14_gram17_run32Rows.map Grid.ofRows
private theorem box12077_14_gram17_run32_eq : (box12077_14_gram17_run0.bind (run row12077Orientation.signs 32 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8)) = box12077_14_gram17_run32 := by decide +kernel

private def box12077_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram17_run32.bind (run row12077Orientation.signs 22 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a194))).map Grid.toRows)
private def box12077_14_gram17_run64 : Option (Grid 12) := box12077_14_gram17_run64Rows.map Grid.ofRows
private theorem box12077_14_gram17_run64_eq : (box12077_14_gram17_run32.bind (run row12077Orientation.signs 22 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a194)) = box12077_14_gram17_run64 := by decide +kernel

private theorem box12077_14_gram17_run : box12077_14_gram15_right.bind (run row12077Orientation.signs 86 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8a3b7a1b7b3a792b682b6b286b295a2958295ba85a2858265b19491a295b865b8b5a8a1b792b6b586b286a38565a8b194658275a882a697ba87bab4a9a9b8a6b8) = box12077_14_gram17_run64 :=
  run_from_eq row12077Orientation.signs 32 54 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8a3b7a1b7b3a792b682b6b286b295a2958295ba85a2858265b19491a295b865b8b5a8a1b792b6b586b286a38565a8b194658275a882a697ba87bab4a9a9b8a6b8 box12077_14_gram17_run0_eq (run_from_eq row12077Orientation.signs 32 22 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8 box12077_14_gram17_run32_eq (box12077_14_gram17_run64_eq))

private def box12077_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram17_run64 0 0 8 10 (-126092934621309) false).map Grid.toRows)
private def box12077_14_gram17_left : Option (Grid 12) := box12077_14_gram17_leftRows.map Grid.ofRows
private theorem box12077_14_gram17_left_eq : splitChild? row12077Orientation.signs box12077_14_gram17_run64 0 0 8 10 (-126092934621309) false = box12077_14_gram17_left := by decide +kernel

private def box12077_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram17_run64 0 0 8 10 (-126092934621309) true).map Grid.toRows)
private def box12077_14_gram17_right : Option (Grid 12) := box12077_14_gram17_rightRows.map Grid.ofRows
private theorem box12077_14_gram17_right_eq : splitChild? row12077Orientation.signs box12077_14_gram17_run64 0 0 8 10 (-126092934621309) true = box12077_14_gram17_right := by decide +kernel

private def box12077_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram17_left.bind (run row12077Orientation.signs 2 0x65323210))).map Grid.toRows)
private def box12077_14_gram18_run0 : Option (Grid 12) := box12077_14_gram18_run0Rows.map Grid.ofRows
private theorem box12077_14_gram18_run0_eq : (box12077_14_gram17_left.bind (run row12077Orientation.signs 2 0x65323210)) = box12077_14_gram18_run0 := by decide +kernel

private theorem box12077_14_gram18_run : box12077_14_gram17_left.bind (run row12077Orientation.signs 2 0x65323210) = box12077_14_gram18_run0 :=
  box12077_14_gram18_run0_eq

def box12077_14_gram18 : Tree 12 := .close 2 0x65323210
private theorem box12077_14_gram18_checked : box12077_14_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12077_14_gram18_run (by decide +kernel)

private def box12077_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram17_right.bind (run row12077Orientation.signs 2 0x65323210))).map Grid.toRows)
private def box12077_14_gram19_run0 : Option (Grid 12) := box12077_14_gram19_run0Rows.map Grid.ofRows
private theorem box12077_14_gram19_run0_eq : (box12077_14_gram17_right.bind (run row12077Orientation.signs 2 0x65323210)) = box12077_14_gram19_run0 := by decide +kernel

private theorem box12077_14_gram19_run : box12077_14_gram17_right.bind (run row12077Orientation.signs 2 0x65323210) = box12077_14_gram19_run0 :=
  box12077_14_gram19_run0_eq

def box12077_14_gram19 : Tree 12 := .close 2 0x65323210
private theorem box12077_14_gram19_checked : box12077_14_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram19_run (by decide +kernel)

def box12077_14_gram17 : Tree 12 := .split 86 0x21a963b853b832b8b3a7a385a19491a253922130321021a9a19491a22130321021a9a19491a221303210a19491a221303210a19491a22130321021977295a285a19491a22130321075a972a9a1b7219792b682b693b5b2957295a285b19491a297ba75a9b4a972a9a9b853a8a3b7a1b7b3a792b682b6b286b295a2958295ba85a2858265b19491a295b865b8b5a8a1b792b6b586b286a38565a8b194658275a882a697ba87bab4a9a9b8a6b8 8 10 (-126092934621309) box12077_14_gram18 box12077_14_gram19
private theorem box12077_14_gram17_checked : box12077_14_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram17_run box12077_14_gram17_left_eq box12077_14_gram17_right_eq box12077_14_gram18_checked box12077_14_gram19_checked

def box12077_14_gram15 : Tree 12 := .split 5 0xa6b984b9b4a9a9b8a3b7 8 10 (-136905664883820) box12077_14_gram16 box12077_14_gram17
private theorem box12077_14_gram15_checked : box12077_14_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram15_run box12077_14_gram15_left_eq box12077_14_gram15_right_eq box12077_14_gram16_checked box12077_14_gram17_checked

private def box12077_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram14_right.bind (run row12077Orientation.signs 15 0xb8a5a8b9b5a8a9b6b586a68565a8658282a6a685658282a6a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_14_gram20_run0 : Option (Grid 12) := box12077_14_gram20_run0Rows.map Grid.ofRows
private theorem box12077_14_gram20_run0_eq : (box12077_14_gram14_right.bind (run row12077Orientation.signs 15 0xb8a5a8b9b5a8a9b6b586a68565a8658282a6a685658282a6a6b8a6b9a9b8)) = box12077_14_gram20_run0 := by decide +kernel

private theorem box12077_14_gram20_run : box12077_14_gram14_right.bind (run row12077Orientation.signs 15 0xb8a5a8b9b5a8a9b6b586a68565a8658282a6a685658282a6a6b8a6b9a9b8) = box12077_14_gram20_run0 :=
  box12077_14_gram20_run0_eq

def box12077_14_gram20 : Tree 12 := .close 15 0xb8a5a8b9b5a8a9b6b586a68565a8658282a6a685658282a6a6b8a6b9a9b8
private theorem box12077_14_gram20_checked : box12077_14_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12077_14_gram20_run (by decide +kernel)

def box12077_14_gram14 : Tree 12 := .split 2 0xa685a285 10 11 (-141622774436083) box12077_14_gram15 box12077_14_gram20
private theorem box12077_14_gram14_checked : box12077_14_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram14_run box12077_14_gram14_left_eq box12077_14_gram14_right_eq box12077_14_gram15_checked box12077_14_gram20_checked

def box12077_14_gram12 : Tree 12 := .split 0 0x0 8 10 (-158531125408842) box12077_14_gram13 box12077_14_gram14
private theorem box12077_14_gram12_checked : box12077_14_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram12_run box12077_14_gram12_left_eq box12077_14_gram12_right_eq box12077_14_gram13_checked box12077_14_gram14_checked

def box12077_14_gram2 : Tree 12 := .split 2 0x84a582a5 10 11 (-164191656871557) box12077_14_gram3 box12077_14_gram12
theorem box12077_14_gram2_checked : box12077_14_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram2_run box12077_14_gram2_left_eq box12077_14_gram2_right_eq box12077_14_gram3_checked box12077_14_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

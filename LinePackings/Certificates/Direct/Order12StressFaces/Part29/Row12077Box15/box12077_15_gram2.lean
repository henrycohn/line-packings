module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

/-! # Gram checks for row 12077 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram1_left.bind (run row12077Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box12077_15_gram2_run0 : Option (Grid 12) := box12077_15_gram2_run0Rows.map Grid.ofRows
private theorem box12077_15_gram2_run0_eq : (box12077_15_gram1_left.bind (run row12077Orientation.signs 1 0x84a5)) = box12077_15_gram2_run0 := by decide +kernel

private theorem box12077_15_gram2_run : box12077_15_gram1_left.bind (run row12077Orientation.signs 1 0x84a5) = box12077_15_gram2_run0 :=
  box12077_15_gram2_run0_eq

private def box12077_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram2_run0 0 0 10 11 (-164743236225480) false).map Grid.toRows)
private def box12077_15_gram2_left : Option (Grid 12) := box12077_15_gram2_leftRows.map Grid.ofRows
private theorem box12077_15_gram2_left_eq : splitChild? row12077Orientation.signs box12077_15_gram2_run0 0 0 10 11 (-164743236225480) false = box12077_15_gram2_left := by decide +kernel

private def box12077_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram2_run0 0 0 10 11 (-164743236225480) true).map Grid.toRows)
private def box12077_15_gram2_right : Option (Grid 12) := box12077_15_gram2_rightRows.map Grid.ofRows
private theorem box12077_15_gram2_right_eq : splitChild? row12077Orientation.signs box12077_15_gram2_run0 0 0 10 11 (-164743236225480) true = box12077_15_gram2_right := by decide +kernel

private def box12077_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram2_left.bind (run row12077Orientation.signs 7 0x93b663b8b3a784b9a3b8b4a8a3b7))).map Grid.toRows)
private def box12077_15_gram3_run0 : Option (Grid 12) := box12077_15_gram3_run0Rows.map Grid.ofRows
private theorem box12077_15_gram3_run0_eq : (box12077_15_gram2_left.bind (run row12077Orientation.signs 7 0x93b663b8b3a784b9a3b8b4a8a3b7)) = box12077_15_gram3_run0 := by decide +kernel

private theorem box12077_15_gram3_run : box12077_15_gram2_left.bind (run row12077Orientation.signs 7 0x93b663b8b3a784b9a3b8b4a8a3b7) = box12077_15_gram3_run0 :=
  box12077_15_gram3_run0_eq

private def box12077_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram3_run0 0 0 8 10 (-158078026403057) false).map Grid.toRows)
private def box12077_15_gram3_left : Option (Grid 12) := box12077_15_gram3_leftRows.map Grid.ofRows
private theorem box12077_15_gram3_left_eq : splitChild? row12077Orientation.signs box12077_15_gram3_run0 0 0 8 10 (-158078026403057) false = box12077_15_gram3_left := by decide +kernel

private def box12077_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram3_run0 0 0 8 10 (-158078026403057) true).map Grid.toRows)
private def box12077_15_gram3_right : Option (Grid 12) := box12077_15_gram3_rightRows.map Grid.ofRows
private theorem box12077_15_gram3_right_eq : splitChild? row12077Orientation.signs box12077_15_gram3_run0 0 0 8 10 (-158078026403057) true = box12077_15_gram3_right := by decide +kernel

private def box12077_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684))).map Grid.toRows)
private def box12077_15_gram4_run0 : Option (Grid 12) := box12077_15_gram4_run0Rows.map Grid.ofRows
private theorem box12077_15_gram4_run0_eq : (box12077_15_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684)) = box12077_15_gram4_run0 := by decide +kernel

private theorem box12077_15_gram4_run : box12077_15_gram3_left.bind (run row12077Orientation.signs 2 0xb0a6a684) = box12077_15_gram4_run0 :=
  box12077_15_gram4_run0_eq

def box12077_15_gram4 : Tree 12 := .close 2 0xb0a6a684
private theorem box12077_15_gram4_checked : box12077_15_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram4_run (by decide +kernel)

private def box12077_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram3_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_15_gram5_run0 : Option (Grid 12) := box12077_15_gram5_run0Rows.map Grid.ofRows
private theorem box12077_15_gram5_run0_eq : (box12077_15_gram3_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_15_gram5_run0 := by decide +kernel

private theorem box12077_15_gram5_run : box12077_15_gram3_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_15_gram5_run0 :=
  box12077_15_gram5_run0_eq

private def box12077_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram5_run0 0 0 10 11 (-187221046937460) false).map Grid.toRows)
private def box12077_15_gram5_left : Option (Grid 12) := box12077_15_gram5_leftRows.map Grid.ofRows
private theorem box12077_15_gram5_left_eq : splitChild? row12077Orientation.signs box12077_15_gram5_run0 0 0 10 11 (-187221046937460) false = box12077_15_gram5_left := by decide +kernel

private def box12077_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram5_run0 0 0 10 11 (-187221046937460) true).map Grid.toRows)
private def box12077_15_gram5_right : Option (Grid 12) := box12077_15_gram5_rightRows.map Grid.ofRows
private theorem box12077_15_gram5_right_eq : splitChild? row12077Orientation.signs box12077_15_gram5_run0 0 0 10 11 (-187221046937460) true = box12077_15_gram5_right := by decide +kernel

private def box12077_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram5_left.bind (run row12077Orientation.signs 32 0xb1a7b1a4a164a6b36132ba7161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b36183613093b86398a3b7a1b7b3a7b19460848193b1739173403193b8a3b7b3a743a684b964b9a9b8a6b8a3b8b4a8a3b7))).map Grid.toRows)
private def box12077_15_gram6_run0 : Option (Grid 12) := box12077_15_gram6_run0Rows.map Grid.ofRows
private theorem box12077_15_gram6_run0_eq : (box12077_15_gram5_left.bind (run row12077Orientation.signs 32 0xb1a7b1a4a164a6b36132ba7161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b36183613093b86398a3b7a1b7b3a7b19460848193b1739173403193b8a3b7b3a743a684b964b9a9b8a6b8a3b8b4a8a3b7)) = box12077_15_gram6_run0 := by decide +kernel

private def box12077_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram6_run0.bind (run row12077Orientation.signs 12 0xb1a7b1a4a164a6b36132ba7161302130321021a991b86398))).map Grid.toRows)
private def box12077_15_gram6_run32 : Option (Grid 12) := box12077_15_gram6_run32Rows.map Grid.ofRows
private theorem box12077_15_gram6_run32_eq : (box12077_15_gram6_run0.bind (run row12077Orientation.signs 12 0xb1a7b1a4a164a6b36132ba7161302130321021a991b86398)) = box12077_15_gram6_run32 := by decide +kernel

private theorem box12077_15_gram6_run : box12077_15_gram5_left.bind (run row12077Orientation.signs 44 0xb1a7b1a4a164a6b36132ba7161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b36183613093b86398a3b7a1b7b3a7b19460848193b1739173403193b8a3b7b3a743a684b964b9a9b8a6b8a3b8b4a8a3b7) = box12077_15_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 12 0xb1a7b1a4a164a6b36132ba7161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b36183613093b86398a3b7a1b7b3a7b19460848193b1739173403193b8a3b7b3a743a684b964b9a9b8a6b8a3b8b4a8a3b7 box12077_15_gram6_run0_eq (box12077_15_gram6_run32_eq)

def box12077_15_gram6 : Tree 12 := .close 44 0xb1a7b1a4a164a6b36132ba7161302130321021a991b86398a9b7a1b7b1a76184a164816497b3a6b36183613093b86398a3b7a1b7b3a7b19460848193b1739173403193b8a3b7b3a743a684b964b9a9b8a6b8a3b8b4a8a3b7
private theorem box12077_15_gram6_checked : box12077_15_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram6_run (by decide +kernel)

private def box12077_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram5_right.bind (run row12077Orientation.signs 12 0x97ba639887b38193613093b86398b3a7a9b893b8a3b7b3a7))).map Grid.toRows)
private def box12077_15_gram7_run0 : Option (Grid 12) := box12077_15_gram7_run0Rows.map Grid.ofRows
private theorem box12077_15_gram7_run0_eq : (box12077_15_gram5_right.bind (run row12077Orientation.signs 12 0x97ba639887b38193613093b86398b3a7a9b893b8a3b7b3a7)) = box12077_15_gram7_run0 := by decide +kernel

private theorem box12077_15_gram7_run : box12077_15_gram5_right.bind (run row12077Orientation.signs 12 0x97ba639887b38193613093b86398b3a7a9b893b8a3b7b3a7) = box12077_15_gram7_run0 :=
  box12077_15_gram7_run0_eq

private def box12077_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram7_run0 0 0 8 10 (-136711083994815) false).map Grid.toRows)
private def box12077_15_gram7_left : Option (Grid 12) := box12077_15_gram7_leftRows.map Grid.ofRows
private theorem box12077_15_gram7_left_eq : splitChild? row12077Orientation.signs box12077_15_gram7_run0 0 0 8 10 (-136711083994815) false = box12077_15_gram7_left := by decide +kernel

private def box12077_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram7_run0 0 0 8 10 (-136711083994815) true).map Grid.toRows)
private def box12077_15_gram7_right : Option (Grid 12) := box12077_15_gram7_rightRows.map Grid.ofRows
private theorem box12077_15_gram7_right_eq : splitChild? row12077Orientation.signs box12077_15_gram7_run0 0 0 8 10 (-136711083994815) true = box12077_15_gram7_right := by decide +kernel

private def box12077_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram7_left.bind (run row12077Orientation.signs 32 0x321032a621a6a2856184a16482b381b361b36183b263a26361a2b2312130321021a96398a9b7a3b7a1b7b3a732a6b194a684a16481936183b1739173a163975384b964b975a9a9b8a6b8a3b893b875a8b4a853a8a3b7b3a7a385a285a684))).map Grid.toRows)
private def box12077_15_gram8_run0 : Option (Grid 12) := box12077_15_gram8_run0Rows.map Grid.ofRows
private theorem box12077_15_gram8_run0_eq : (box12077_15_gram7_left.bind (run row12077Orientation.signs 32 0x321032a621a6a2856184a16482b381b361b36183b263a26361a2b2312130321021a96398a9b7a3b7a1b7b3a732a6b194a684a16481936183b1739173a163975384b964b975a9a9b8a6b8a3b893b875a8b4a853a8a3b7b3a7a385a285a684)) = box12077_15_gram8_run0 := by decide +kernel

private def box12077_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram8_run0.bind (run row12077Orientation.signs 15 0x321032a621a6a2856184a16482b381b361b36183b263a26361a2b2312130))).map Grid.toRows)
private def box12077_15_gram8_run32 : Option (Grid 12) := box12077_15_gram8_run32Rows.map Grid.ofRows
private theorem box12077_15_gram8_run32_eq : (box12077_15_gram8_run0.bind (run row12077Orientation.signs 15 0x321032a621a6a2856184a16482b381b361b36183b263a26361a2b2312130)) = box12077_15_gram8_run32 := by decide +kernel

private theorem box12077_15_gram8_run : box12077_15_gram7_left.bind (run row12077Orientation.signs 47 0x321032a621a6a2856184a16482b381b361b36183b263a26361a2b2312130321021a96398a9b7a3b7a1b7b3a732a6b194a684a16481936183b1739173a163975384b964b975a9a9b8a6b8a3b893b875a8b4a853a8a3b7b3a7a385a285a684) = box12077_15_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x321032a621a6a2856184a16482b381b361b36183b263a26361a2b2312130321021a96398a9b7a3b7a1b7b3a732a6b194a684a16481936183b1739173a163975384b964b975a9a9b8a6b8a3b893b875a8b4a853a8a3b7b3a7a385a285a684 box12077_15_gram8_run0_eq (box12077_15_gram8_run32_eq)

def box12077_15_gram8 : Tree 12 := .close 47 0x321032a621a6a2856184a16482b381b361b36183b263a26361a2b2312130321021a96398a9b7a3b7a1b7b3a732a6b194a684a16481936183b1739173a163975384b964b975a9a9b8a6b8a3b893b875a8b4a853a8a3b7b3a7a385a285a684
private theorem box12077_15_gram8_checked : box12077_15_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram8_run (by decide +kernel)

private def box12077_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram7_right.bind (run row12077Orientation.signs 2 0xb58353a8))).map Grid.toRows)
private def box12077_15_gram9_run0 : Option (Grid 12) := box12077_15_gram9_run0Rows.map Grid.ofRows
private theorem box12077_15_gram9_run0_eq : (box12077_15_gram7_right.bind (run row12077Orientation.signs 2 0xb58353a8)) = box12077_15_gram9_run0 := by decide +kernel

private theorem box12077_15_gram9_run : box12077_15_gram7_right.bind (run row12077Orientation.signs 2 0xb58353a8) = box12077_15_gram9_run0 :=
  box12077_15_gram9_run0_eq

private def box12077_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram9_run0 0 0 10 11 (-175982141581470) false).map Grid.toRows)
private def box12077_15_gram9_left : Option (Grid 12) := box12077_15_gram9_leftRows.map Grid.ofRows
private theorem box12077_15_gram9_left_eq : splitChild? row12077Orientation.signs box12077_15_gram9_run0 0 0 10 11 (-175982141581470) false = box12077_15_gram9_left := by decide +kernel

private def box12077_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram9_run0 0 0 10 11 (-175982141581470) true).map Grid.toRows)
private def box12077_15_gram9_right : Option (Grid 12) := box12077_15_gram9_rightRows.map Grid.ofRows
private theorem box12077_15_gram9_right_eq : splitChild? row12077Orientation.signs box12077_15_gram9_run0 0 0 10 11 (-175982141581470) true = box12077_15_gram9_right := by decide +kernel

private def box12077_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram9_left.bind (run row12077Orientation.signs 32 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a16491838163604360324081436140313260613093b865a863986198b3a781939183a6b893b8a3b7b3a7a2956583817387ba74baa6b984b964b9a9b8a3b8b4a8a3b7))).map Grid.toRows)
private def box12077_15_gram10_run0 : Option (Grid 12) := box12077_15_gram10_run0Rows.map Grid.ofRows
private theorem box12077_15_gram10_run0_eq : (box12077_15_gram9_left.bind (run row12077Orientation.signs 32 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a16491838163604360324081436140313260613093b865a863986198b3a781939183a6b893b8a3b7b3a7a2956583817387ba74baa6b984b964b9a9b8a3b8b4a8a3b7)) = box12077_15_gram10_run0 := by decide +kernel

private def box12077_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram10_run0.bind (run row12077Orientation.signs 32 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a164))).map Grid.toRows)
private def box12077_15_gram10_run32 : Option (Grid 12) := box12077_15_gram10_run32Rows.map Grid.ofRows
private theorem box12077_15_gram10_run32_eq : (box12077_15_gram10_run0.bind (run row12077Orientation.signs 32 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a164)) = box12077_15_gram10_run32 := by decide +kernel

private def box12077_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram10_run32.bind (run row12077Orientation.signs 24 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a7))).map Grid.toRows)
private def box12077_15_gram10_run64 : Option (Grid 12) := box12077_15_gram10_run64Rows.map Grid.ofRows
private theorem box12077_15_gram10_run64_eq : (box12077_15_gram10_run32.bind (run row12077Orientation.signs 24 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a7)) = box12077_15_gram10_run64 := by decide +kernel

private theorem box12077_15_gram10_run : box12077_15_gram9_left.bind (run row12077Orientation.signs 88 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a16491838163604360324081436140313260613093b865a863986198b3a781939183a6b893b8a3b7b3a7a2956583817387ba74baa6b984b964b9a9b8a3b8b4a8a3b7) = box12077_15_gram10_run64 :=
  run_from_eq row12077Orientation.signs 32 56 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a16491838163604360324081436140313260613093b865a863986198b3a781939183a6b893b8a3b7b3a7a2956583817387ba74baa6b984b964b9a9b8a3b8b4a8a3b7 box12077_15_gram10_run0_eq (run_from_eq row12077Orientation.signs 32 24 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a164 box12077_15_gram10_run32_eq (box12077_15_gram10_run64_eq))

def box12077_15_gram10 : Tree 12 := .close 88 0xb0a7a08580b3b063a063b05370435362506260324081436160316130321081b961b953b843b891b870a8a3b7b3a7b1a721a6a295a085b194a364a1648164a0b38193a07361a25062913260324361b031603161302130321061a921a995b865b8b5a86398a1b7b1a7b586b1947084a16491838163604360324081436140313260613093b865a863986198b3a781939183a6b893b8a3b7b3a7a2956583817387ba74baa6b984b964b9a9b8a3b8b4a8a3b7
private theorem box12077_15_gram10_checked : box12077_15_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram10_run (by decide +kernel)

private def box12077_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram9_right.bind (run row12077Orientation.signs 4 0x75a8b5a3658397ba))).map Grid.toRows)
private def box12077_15_gram11_run0 : Option (Grid 12) := box12077_15_gram11_run0Rows.map Grid.ofRows
private theorem box12077_15_gram11_run0_eq : (box12077_15_gram9_right.bind (run row12077Orientation.signs 4 0x75a8b5a3658397ba)) = box12077_15_gram11_run0 := by decide +kernel

private theorem box12077_15_gram11_run : box12077_15_gram9_right.bind (run row12077Orientation.signs 4 0x75a8b5a3658397ba) = box12077_15_gram11_run0 :=
  box12077_15_gram11_run0_eq

private def box12077_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram11_run0 0 0 8 10 (-126027612790694) false).map Grid.toRows)
private def box12077_15_gram11_left : Option (Grid 12) := box12077_15_gram11_leftRows.map Grid.ofRows
private theorem box12077_15_gram11_left_eq : splitChild? row12077Orientation.signs box12077_15_gram11_run0 0 0 8 10 (-126027612790694) false = box12077_15_gram11_left := by decide +kernel

private def box12077_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram11_run0 0 0 8 10 (-126027612790694) true).map Grid.toRows)
private def box12077_15_gram11_right : Option (Grid 12) := box12077_15_gram11_rightRows.map Grid.ofRows
private theorem box12077_15_gram11_right_eq : splitChild? row12077Orientation.signs box12077_15_gram11_run0 0 0 8 10 (-126027612790694) true = box12077_15_gram11_right := by decide +kernel

private def box12077_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram11_left.bind (run row12077Orientation.signs 19 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b893b8b5a8b3a7a385))).map Grid.toRows)
private def box12077_15_gram12_run0 : Option (Grid 12) := box12077_15_gram12_run0Rows.map Grid.ofRows
private theorem box12077_15_gram12_run0_eq : (box12077_15_gram11_left.bind (run row12077Orientation.signs 19 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b893b8b5a8b3a7a385)) = box12077_15_gram12_run0 := by decide +kernel

private theorem box12077_15_gram12_run : box12077_15_gram11_left.bind (run row12077Orientation.signs 19 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b893b8b5a8b3a7a385) = box12077_15_gram12_run0 :=
  box12077_15_gram12_run0_eq

def box12077_15_gram12 : Tree 12 := .close 19 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b893b8b5a8b3a7a385
private theorem box12077_15_gram12_checked : box12077_15_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram12_run (by decide +kernel)

private def box12077_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram11_right.bind (run row12077Orientation.signs 16 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b8b5a8))).map Grid.toRows)
private def box12077_15_gram13_run0 : Option (Grid 12) := box12077_15_gram13_run0Rows.map Grid.ofRows
private theorem box12077_15_gram13_run0_eq : (box12077_15_gram11_right.bind (run row12077Orientation.signs 16 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b8b5a8)) = box12077_15_gram13_run0 := by decide +kernel

private theorem box12077_15_gram13_run : box12077_15_gram11_right.bind (run row12077Orientation.signs 16 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b8b5a8) = box12077_15_gram13_run0 :=
  box12077_15_gram13_run0_eq

def box12077_15_gram13 : Tree 12 := .close 16 0x31203298219792b682b6b286b29582957295826597ba75a9a9b895b865b8b5a8
private theorem box12077_15_gram13_checked : box12077_15_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram13_run (by decide +kernel)

def box12077_15_gram11 : Tree 12 := .split 4 0x75a8b5a3658397ba 8 10 (-126027612790694) box12077_15_gram12 box12077_15_gram13
private theorem box12077_15_gram11_checked : box12077_15_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram11_run box12077_15_gram11_left_eq box12077_15_gram11_right_eq box12077_15_gram12_checked box12077_15_gram13_checked

def box12077_15_gram9 : Tree 12 := .split 2 0xb58353a8 10 11 (-175982141581470) box12077_15_gram10 box12077_15_gram11
private theorem box12077_15_gram9_checked : box12077_15_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram9_run box12077_15_gram9_left_eq box12077_15_gram9_right_eq box12077_15_gram10_checked box12077_15_gram11_checked

def box12077_15_gram7 : Tree 12 := .split 12 0x97ba639887b38193613093b86398b3a7a9b893b8a3b7b3a7 8 10 (-136711083994815) box12077_15_gram8 box12077_15_gram9
private theorem box12077_15_gram7_checked : box12077_15_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram7_run box12077_15_gram7_left_eq box12077_15_gram7_right_eq box12077_15_gram8_checked box12077_15_gram9_checked

def box12077_15_gram5 : Tree 12 := .split 1 0xa285 10 11 (-187221046937460) box12077_15_gram6 box12077_15_gram7
private theorem box12077_15_gram5_checked : box12077_15_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram5_run box12077_15_gram5_left_eq box12077_15_gram5_right_eq box12077_15_gram6_checked box12077_15_gram7_checked

def box12077_15_gram3 : Tree 12 := .split 7 0x93b663b8b3a784b9a3b8b4a8a3b7 8 10 (-158078026403057) box12077_15_gram4 box12077_15_gram5
private theorem box12077_15_gram3_checked : box12077_15_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram3_run box12077_15_gram3_left_eq box12077_15_gram3_right_eq box12077_15_gram4_checked box12077_15_gram5_checked

private theorem box12077_15_gram14_run : box12077_15_gram2_right.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram2_right :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram2_right

private def box12077_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram2_right 0 0 8 10 (-158078026403057) false).map Grid.toRows)
private def box12077_15_gram14_left : Option (Grid 12) := box12077_15_gram14_leftRows.map Grid.ofRows
private theorem box12077_15_gram14_left_eq : splitChild? row12077Orientation.signs box12077_15_gram2_right 0 0 8 10 (-158078026403057) false = box12077_15_gram14_left := by decide +kernel

private def box12077_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram2_right 0 0 8 10 (-158078026403057) true).map Grid.toRows)
private def box12077_15_gram14_right : Option (Grid 12) := box12077_15_gram14_rightRows.map Grid.ofRows
private theorem box12077_15_gram14_right_eq : splitChild? row12077Orientation.signs box12077_15_gram2_right 0 0 8 10 (-158078026403057) true = box12077_15_gram14_right := by decide +kernel

private def box12077_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram14_left.bind (run row12077Orientation.signs 21 0xa9212130321021a932a6a295a984a684a384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385))).map Grid.toRows)
private def box12077_15_gram15_run0 : Option (Grid 12) := box12077_15_gram15_run0Rows.map Grid.ofRows
private theorem box12077_15_gram15_run0_eq : (box12077_15_gram14_left.bind (run row12077Orientation.signs 21 0xa9212130321021a932a6a295a984a684a384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385)) = box12077_15_gram15_run0 := by decide +kernel

private theorem box12077_15_gram15_run : box12077_15_gram14_left.bind (run row12077Orientation.signs 21 0xa9212130321021a932a6a295a984a684a384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385) = box12077_15_gram15_run0 :=
  box12077_15_gram15_run0_eq

def box12077_15_gram15 : Tree 12 := .close 21 0xa9212130321021a932a6a295a984a684a384918481b3b173a1636130a6b984b9a9b863b8b4a8b3a7a385
private theorem box12077_15_gram15_checked : box12077_15_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram15_run (by decide +kernel)

private def box12077_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram14_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_15_gram16_run0 : Option (Grid 12) := box12077_15_gram16_run0Rows.map Grid.ofRows
private theorem box12077_15_gram16_run0_eq : (box12077_15_gram14_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_15_gram16_run0 := by decide +kernel

private theorem box12077_15_gram16_run : box12077_15_gram14_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_15_gram16_run0 :=
  box12077_15_gram16_run0_eq

private def box12077_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram16_run0 0 0 10 11 (-142265425513501) false).map Grid.toRows)
private def box12077_15_gram16_left : Option (Grid 12) := box12077_15_gram16_leftRows.map Grid.ofRows
private theorem box12077_15_gram16_left_eq : splitChild? row12077Orientation.signs box12077_15_gram16_run0 0 0 10 11 (-142265425513501) false = box12077_15_gram16_left := by decide +kernel

private def box12077_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram16_run0 0 0 10 11 (-142265425513501) true).map Grid.toRows)
private def box12077_15_gram16_right : Option (Grid 12) := box12077_15_gram16_rightRows.map Grid.ofRows
private theorem box12077_15_gram16_right_eq : splitChild? row12077Orientation.signs box12077_15_gram16_run0 0 0 10 11 (-142265425513501) true = box12077_15_gram16_right := by decide +kernel

private def box12077_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram16_left.bind (run row12077Orientation.signs 5 0xa6b984b9b4a9a9b8a3b7))).map Grid.toRows)
private def box12077_15_gram17_run0 : Option (Grid 12) := box12077_15_gram17_run0Rows.map Grid.ofRows
private theorem box12077_15_gram17_run0_eq : (box12077_15_gram16_left.bind (run row12077Orientation.signs 5 0xa6b984b9b4a9a9b8a3b7)) = box12077_15_gram17_run0 := by decide +kernel

private theorem box12077_15_gram17_run : box12077_15_gram16_left.bind (run row12077Orientation.signs 5 0xa6b984b9b4a9a9b8a3b7) = box12077_15_gram17_run0 :=
  box12077_15_gram17_run0_eq

private def box12077_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram17_run0 0 0 8 10 (-136711083994815) false).map Grid.toRows)
private def box12077_15_gram17_left : Option (Grid 12) := box12077_15_gram17_leftRows.map Grid.ofRows
private theorem box12077_15_gram17_left_eq : splitChild? row12077Orientation.signs box12077_15_gram17_run0 0 0 8 10 (-136711083994815) false = box12077_15_gram17_left := by decide +kernel

private def box12077_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram17_run0 0 0 8 10 (-136711083994815) true).map Grid.toRows)
private def box12077_15_gram17_right : Option (Grid 12) := box12077_15_gram17_rightRows.map Grid.ofRows
private theorem box12077_15_gram17_right_eq : splitChild? row12077Orientation.signs box12077_15_gram17_run0 0 0 8 10 (-136711083994815) true = box12077_15_gram17_right := by decide +kernel

private def box12077_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram17_left.bind (run row12077Orientation.signs 32 0xa6212130321061a921a9619892b632a6b286b295a2958295a6858265a16491836183816361a22130321021a995b865b8b5a8639892a6b586a6858193a16391a261a293b865a8639893b665a3a1636130a9b8a6b863b853a8b3a7a385a285a684))).map Grid.toRows)
private def box12077_15_gram18_run0 : Option (Grid 12) := box12077_15_gram18_run0Rows.map Grid.ofRows
private theorem box12077_15_gram18_run0_eq : (box12077_15_gram17_left.bind (run row12077Orientation.signs 32 0xa6212130321061a921a9619892b632a6b286b295a2958295a6858265a16491836183816361a22130321021a995b865b8b5a8639892a6b586a6858193a16391a261a293b865a8639893b665a3a1636130a9b8a6b863b853a8b3a7a385a285a684)) = box12077_15_gram18_run0 := by decide +kernel

private def box12077_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram18_run0.bind (run row12077Orientation.signs 16 0xa6212130321061a921a9619892b632a6b286b295a2958295a6858265a1649183))).map Grid.toRows)
private def box12077_15_gram18_run32 : Option (Grid 12) := box12077_15_gram18_run32Rows.map Grid.ofRows
private theorem box12077_15_gram18_run32_eq : (box12077_15_gram18_run0.bind (run row12077Orientation.signs 16 0xa6212130321061a921a9619892b632a6b286b295a2958295a6858265a1649183)) = box12077_15_gram18_run32 := by decide +kernel

private theorem box12077_15_gram18_run : box12077_15_gram17_left.bind (run row12077Orientation.signs 48 0xa6212130321061a921a9619892b632a6b286b295a2958295a6858265a16491836183816361a22130321021a995b865b8b5a8639892a6b586a6858193a16391a261a293b865a8639893b665a3a1636130a9b8a6b863b853a8b3a7a385a285a684) = box12077_15_gram18_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0xa6212130321061a921a9619892b632a6b286b295a2958295a6858265a16491836183816361a22130321021a995b865b8b5a8639892a6b586a6858193a16391a261a293b865a8639893b665a3a1636130a9b8a6b863b853a8b3a7a385a285a684 box12077_15_gram18_run0_eq (box12077_15_gram18_run32_eq)

def box12077_15_gram18 : Tree 12 := .close 48 0xa6212130321061a921a9619892b632a6b286b295a2958295a6858265a16491836183816361a22130321021a995b865b8b5a8639892a6b586a6858193a16391a261a293b865a8639893b665a3a1636130a9b8a6b863b853a8b3a7a385a285a684
private theorem box12077_15_gram18_checked : box12077_15_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram18_run (by decide +kernel)

private def box12077_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram17_right.bind (run row12077Orientation.signs 23 0x92b682b6b295a285b2869286829595b8b5a8a385b56253b865a882a6b586b286a685658275a882a697ba87baa6b8))).map Grid.toRows)
private def box12077_15_gram19_run0 : Option (Grid 12) := box12077_15_gram19_run0Rows.map Grid.ofRows
private theorem box12077_15_gram19_run0_eq : (box12077_15_gram17_right.bind (run row12077Orientation.signs 23 0x92b682b6b295a285b2869286829595b8b5a8a385b56253b865a882a6b586b286a685658275a882a697ba87baa6b8)) = box12077_15_gram19_run0 := by decide +kernel

private theorem box12077_15_gram19_run : box12077_15_gram17_right.bind (run row12077Orientation.signs 23 0x92b682b6b295a285b2869286829595b8b5a8a385b56253b865a882a6b586b286a685658275a882a697ba87baa6b8) = box12077_15_gram19_run0 :=
  box12077_15_gram19_run0_eq

private def box12077_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram19_run0 0 0 10 11 (-153504330869491) false).map Grid.toRows)
private def box12077_15_gram19_left : Option (Grid 12) := box12077_15_gram19_leftRows.map Grid.ofRows
private theorem box12077_15_gram19_left_eq : splitChild? row12077Orientation.signs box12077_15_gram19_run0 0 0 10 11 (-153504330869491) false = box12077_15_gram19_left := by decide +kernel

private def box12077_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram19_run0 0 0 10 11 (-153504330869491) true).map Grid.toRows)
private def box12077_15_gram19_right : Option (Grid 12) := box12077_15_gram19_rightRows.map Grid.ofRows
private theorem box12077_15_gram19_right_eq : splitChild? row12077Orientation.signs box12077_15_gram19_run0 0 0 10 11 (-153504330869491) true = box12077_15_gram19_right := by decide +kernel

private def box12077_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram19_left.bind (run row12077Orientation.signs 32 0x923193212130321021a993b832b8b3a793b5a385a19491a253922130321021977295a19491322130321075a972a9219793b57295917297ba72a9a9b853b8b3a7))).map Grid.toRows)
private def box12077_15_gram20_run0 : Option (Grid 12) := box12077_15_gram20_run0Rows.map Grid.ofRows
private theorem box12077_15_gram20_run0_eq : (box12077_15_gram19_left.bind (run row12077Orientation.signs 32 0x923193212130321021a993b832b8b3a793b5a385a19491a253922130321021977295a19491322130321075a972a9219793b57295917297ba72a9a9b853b8b3a7)) = box12077_15_gram20_run0 := by decide +kernel

private theorem box12077_15_gram20_run : box12077_15_gram19_left.bind (run row12077Orientation.signs 32 0x923193212130321021a993b832b8b3a793b5a385a19491a253922130321021977295a19491322130321075a972a9219793b57295917297ba72a9a9b853b8b3a7) = box12077_15_gram20_run0 :=
  box12077_15_gram20_run0_eq

def box12077_15_gram20 : Tree 12 := .close 32 0x923193212130321021a993b832b8b3a793b5a385a19491a253922130321021977295a19491322130321075a972a9219793b57295917297ba72a9a9b853b8b3a7
private theorem box12077_15_gram20_checked : box12077_15_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram20_run (by decide +kernel)

private def box12077_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram19_right.bind (run row12077Orientation.signs 2 0xb5a8a8b5))).map Grid.toRows)
private def box12077_15_gram21_run0 : Option (Grid 12) := box12077_15_gram21_run0Rows.map Grid.ofRows
private theorem box12077_15_gram21_run0_eq : (box12077_15_gram19_right.bind (run row12077Orientation.signs 2 0xb5a8a8b5)) = box12077_15_gram21_run0 := by decide +kernel

private theorem box12077_15_gram21_run : box12077_15_gram19_right.bind (run row12077Orientation.signs 2 0xb5a8a8b5) = box12077_15_gram21_run0 :=
  box12077_15_gram21_run0_eq

def box12077_15_gram21 : Tree 12 := .close 2 0xb5a8a8b5
private theorem box12077_15_gram21_checked : box12077_15_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram21_run (by decide +kernel)

def box12077_15_gram19 : Tree 12 := .split 23 0x92b682b6b295a285b2869286829595b8b5a8a385b56253b865a882a6b586b286a685658275a882a697ba87baa6b8 10 11 (-153504330869491) box12077_15_gram20 box12077_15_gram21
private theorem box12077_15_gram19_checked : box12077_15_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram19_run box12077_15_gram19_left_eq box12077_15_gram19_right_eq box12077_15_gram20_checked box12077_15_gram21_checked

def box12077_15_gram17 : Tree 12 := .split 5 0xa6b984b9b4a9a9b8a3b7 8 10 (-136711083994815) box12077_15_gram18 box12077_15_gram19
private theorem box12077_15_gram17_checked : box12077_15_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram17_run box12077_15_gram17_left_eq box12077_15_gram17_right_eq box12077_15_gram18_checked box12077_15_gram19_checked

private def box12077_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_15_gram22_run0 : Option (Grid 12) := box12077_15_gram22_run0Rows.map Grid.ofRows
private theorem box12077_15_gram22_run0_eq : (box12077_15_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_15_gram22_run0 := by decide +kernel

private theorem box12077_15_gram22_run : box12077_15_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_15_gram22_run0 :=
  box12077_15_gram22_run0_eq

private def box12077_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram22_run0 0 0 8 10 (-136711083994815) false).map Grid.toRows)
private def box12077_15_gram22_left : Option (Grid 12) := box12077_15_gram22_leftRows.map Grid.ofRows
private theorem box12077_15_gram22_left_eq : splitChild? row12077Orientation.signs box12077_15_gram22_run0 0 0 8 10 (-136711083994815) false = box12077_15_gram22_left := by decide +kernel

private def box12077_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram22_run0 0 0 8 10 (-136711083994815) true).map Grid.toRows)
private def box12077_15_gram22_right : Option (Grid 12) := box12077_15_gram22_rightRows.map Grid.ofRows
private theorem box12077_15_gram22_right_eq : splitChild? row12077Orientation.signs box12077_15_gram22_run0 0 0 8 10 (-136711083994815) true = box12077_15_gram22_right := by decide +kernel

private def box12077_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram22_left.bind (run row12077Orientation.signs 8 0xb8a6ba86a6856582a6b882a682a5a285))).map Grid.toRows)
private def box12077_15_gram23_run0 : Option (Grid 12) := box12077_15_gram23_run0Rows.map Grid.ofRows
private theorem box12077_15_gram23_run0_eq : (box12077_15_gram22_left.bind (run row12077Orientation.signs 8 0xb8a6ba86a6856582a6b882a682a5a285)) = box12077_15_gram23_run0 := by decide +kernel

private theorem box12077_15_gram23_run : box12077_15_gram22_left.bind (run row12077Orientation.signs 8 0xb8a6ba86a6856582a6b882a682a5a285) = box12077_15_gram23_run0 :=
  box12077_15_gram23_run0_eq

def box12077_15_gram23 : Tree 12 := .close 8 0xb8a6ba86a6856582a6b882a682a5a285
private theorem box12077_15_gram23_checked : box12077_15_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram23_run (by decide +kernel)

private def box12077_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram22_right.bind (run row12077Orientation.signs 6 0xb8a6a6856582a6b882a6a685))).map Grid.toRows)
private def box12077_15_gram24_run0 : Option (Grid 12) := box12077_15_gram24_run0Rows.map Grid.ofRows
private theorem box12077_15_gram24_run0_eq : (box12077_15_gram22_right.bind (run row12077Orientation.signs 6 0xb8a6a6856582a6b882a6a685)) = box12077_15_gram24_run0 := by decide +kernel

private theorem box12077_15_gram24_run : box12077_15_gram22_right.bind (run row12077Orientation.signs 6 0xb8a6a6856582a6b882a6a685) = box12077_15_gram24_run0 :=
  box12077_15_gram24_run0_eq

def box12077_15_gram24 : Tree 12 := .close 6 0xb8a6a6856582a6b882a6a685
private theorem box12077_15_gram24_checked : box12077_15_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram24_run (by decide +kernel)

def box12077_15_gram22 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-136711083994815) box12077_15_gram23 box12077_15_gram24
private theorem box12077_15_gram22_checked : box12077_15_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram22_run box12077_15_gram22_left_eq box12077_15_gram22_right_eq box12077_15_gram23_checked box12077_15_gram24_checked

def box12077_15_gram16 : Tree 12 := .split 1 0xa285 10 11 (-142265425513501) box12077_15_gram17 box12077_15_gram22
private theorem box12077_15_gram16_checked : box12077_15_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram16_run box12077_15_gram16_left_eq box12077_15_gram16_right_eq box12077_15_gram17_checked box12077_15_gram22_checked

def box12077_15_gram14 : Tree 12 := .split 0 0x0 8 10 (-158078026403057) box12077_15_gram15 box12077_15_gram16
private theorem box12077_15_gram14_checked : box12077_15_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram14_run box12077_15_gram14_left_eq box12077_15_gram14_right_eq box12077_15_gram15_checked box12077_15_gram16_checked

def box12077_15_gram2 : Tree 12 := .split 1 0x84a5 10 11 (-164743236225480) box12077_15_gram3 box12077_15_gram14
theorem box12077_15_gram2_checked : box12077_15_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram2_run box12077_15_gram2_left_eq box12077_15_gram2_right_eq box12077_15_gram3_checked box12077_15_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

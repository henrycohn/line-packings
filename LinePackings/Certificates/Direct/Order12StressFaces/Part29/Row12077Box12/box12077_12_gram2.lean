module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box12.Bounds

/-! # Gram checks for row 12077 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram1_left.bind (run row12077Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box12077_12_gram2_run0 : Option (Grid 12) := box12077_12_gram2_run0Rows.map Grid.ofRows
private theorem box12077_12_gram2_run0_eq : (box12077_12_gram1_left.bind (run row12077Orientation.signs 1 0x84a5)) = box12077_12_gram2_run0 := by decide +kernel

private theorem box12077_12_gram2_run : box12077_12_gram1_left.bind (run row12077Orientation.signs 1 0x84a5) = box12077_12_gram2_run0 :=
  box12077_12_gram2_run0_eq

private def box12077_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram2_run0 0 0 10 11 (-163089952817595) false).map Grid.toRows)
private def box12077_12_gram2_left : Option (Grid 12) := box12077_12_gram2_leftRows.map Grid.ofRows
private theorem box12077_12_gram2_left_eq : splitChild? row12077Orientation.signs box12077_12_gram2_run0 0 0 10 11 (-163089952817595) false = box12077_12_gram2_left := by decide +kernel

private def box12077_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram2_run0 0 0 10 11 (-163089952817595) true).map Grid.toRows)
private def box12077_12_gram2_right : Option (Grid 12) := box12077_12_gram2_rightRows.map Grid.ofRows
private theorem box12077_12_gram2_right_eq : splitChild? row12077Orientation.signs box12077_12_gram2_run0 0 0 10 11 (-163089952817595) true = box12077_12_gram2_right := by decide +kernel

private def box12077_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram2_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b8))).map Grid.toRows)
private def box12077_12_gram3_run0 : Option (Grid 12) := box12077_12_gram3_run0Rows.map Grid.ofRows
private theorem box12077_12_gram3_run0_eq : (box12077_12_gram2_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b8)) = box12077_12_gram3_run0 := by decide +kernel

private theorem box12077_12_gram3_run : box12077_12_gram2_left.bind (run row12077Orientation.signs 3 0xa3b7b3a7a3b8) = box12077_12_gram3_run0 :=
  box12077_12_gram3_run0_eq

private def box12077_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram3_run0 0 0 8 10 (-159407277986785) false).map Grid.toRows)
private def box12077_12_gram3_left : Option (Grid 12) := box12077_12_gram3_leftRows.map Grid.ofRows
private theorem box12077_12_gram3_left_eq : splitChild? row12077Orientation.signs box12077_12_gram3_run0 0 0 8 10 (-159407277986785) false = box12077_12_gram3_left := by decide +kernel

private def box12077_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram3_run0 0 0 8 10 (-159407277986785) true).map Grid.toRows)
private def box12077_12_gram3_right : Option (Grid 12) := box12077_12_gram3_rightRows.map Grid.ofRows
private theorem box12077_12_gram3_right_eq : splitChild? row12077Orientation.signs box12077_12_gram3_run0 0 0 8 10 (-159407277986785) true = box12077_12_gram3_right := by decide +kernel

private def box12077_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12077_12_gram4_run0 : Option (Grid 12) := box12077_12_gram4_run0Rows.map Grid.ofRows
private theorem box12077_12_gram4_run0_eq : (box12077_12_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8)) = box12077_12_gram4_run0 := by decide +kernel

private theorem box12077_12_gram4_run : box12077_12_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8) = box12077_12_gram4_run0 :=
  box12077_12_gram4_run0_eq

def box12077_12_gram4 : Tree 12 := .close 1 0xb4a8
private theorem box12077_12_gram4_checked : box12077_12_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram4_run (by decide +kernel)

private def box12077_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram3_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_12_gram5_run0 : Option (Grid 12) := box12077_12_gram5_run0Rows.map Grid.ofRows
private theorem box12077_12_gram5_run0_eq : (box12077_12_gram3_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_12_gram5_run0 := by decide +kernel

private theorem box12077_12_gram5_run : box12077_12_gram3_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_12_gram5_run0 :=
  box12077_12_gram5_run0_eq

private def box12077_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram5_run0 0 0 10 11 (-185840251373118) false).map Grid.toRows)
private def box12077_12_gram5_left : Option (Grid 12) := box12077_12_gram5_leftRows.map Grid.ofRows
private theorem box12077_12_gram5_left_eq : splitChild? row12077Orientation.signs box12077_12_gram5_run0 0 0 10 11 (-185840251373118) false = box12077_12_gram5_left := by decide +kernel

private def box12077_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram5_run0 0 0 10 11 (-185840251373118) true).map Grid.toRows)
private def box12077_12_gram5_right : Option (Grid 12) := box12077_12_gram5_rightRows.map Grid.ofRows
private theorem box12077_12_gram5_right_eq : splitChild? row12077Orientation.signs box12077_12_gram5_run0 0 0 10 11 (-185840251373118) true = box12077_12_gram5_right := by decide +kernel

private def box12077_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram5_left.bind (run row12077Orientation.signs 32 0x61a461a2a64161302130321021a9a1b7b1a7b1a46184a1648164618360436032408143613260613063986198a9b7a1b7b194608497b381b38193b1739173403193b8b3a793b643a6a68484b964b9a9b8a6b8a3b863b8b4a8a3b7b3a7))).map Grid.toRows)
private def box12077_12_gram6_run0 : Option (Grid 12) := box12077_12_gram6_run0Rows.map Grid.ofRows
private theorem box12077_12_gram6_run0_eq : (box12077_12_gram5_left.bind (run row12077Orientation.signs 32 0x61a461a2a64161302130321021a9a1b7b1a7b1a46184a1648164618360436032408143613260613063986198a9b7a1b7b194608497b381b38193b1739173403193b8b3a793b643a6a68484b964b9a9b8a6b8a3b863b8b4a8a3b7b3a7)) = box12077_12_gram6_run0 := by decide +kernel

private def box12077_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram6_run0.bind (run row12077Orientation.signs 14 0x61a461a2a64161302130321021a9a1b7b1a7b1a46184a16481646183))).map Grid.toRows)
private def box12077_12_gram6_run32 : Option (Grid 12) := box12077_12_gram6_run32Rows.map Grid.ofRows
private theorem box12077_12_gram6_run32_eq : (box12077_12_gram6_run0.bind (run row12077Orientation.signs 14 0x61a461a2a64161302130321021a9a1b7b1a7b1a46184a16481646183)) = box12077_12_gram6_run32 := by decide +kernel

private theorem box12077_12_gram6_run : box12077_12_gram5_left.bind (run row12077Orientation.signs 46 0x61a461a2a64161302130321021a9a1b7b1a7b1a46184a1648164618360436032408143613260613063986198a9b7a1b7b194608497b381b38193b1739173403193b8b3a793b643a6a68484b964b9a9b8a6b8a3b863b8b4a8a3b7b3a7) = box12077_12_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 14 0x61a461a2a64161302130321021a9a1b7b1a7b1a46184a1648164618360436032408143613260613063986198a9b7a1b7b194608497b381b38193b1739173403193b8b3a793b643a6a68484b964b9a9b8a6b8a3b863b8b4a8a3b7b3a7 box12077_12_gram6_run0_eq (box12077_12_gram6_run32_eq)

def box12077_12_gram6 : Tree 12 := .close 46 0x61a461a2a64161302130321021a9a1b7b1a7b1a46184a1648164618360436032408143613260613063986198a9b7a1b7b194608497b381b38193b1739173403193b8b3a793b643a6a68484b964b9a9b8a6b8a3b863b8b4a8a3b7b3a7
private theorem box12077_12_gram6_checked : box12077_12_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram6_run (by decide +kernel)

private def box12077_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram5_right.bind (run row12077Orientation.signs 2 0x93b6b3a7))).map Grid.toRows)
private def box12077_12_gram7_run0 : Option (Grid 12) := box12077_12_gram7_run0Rows.map Grid.ofRows
private theorem box12077_12_gram7_run0_eq : (box12077_12_gram5_right.bind (run row12077Orientation.signs 2 0x93b6b3a7)) = box12077_12_gram7_run0 := by decide +kernel

private theorem box12077_12_gram7_run : box12077_12_gram5_right.bind (run row12077Orientation.signs 2 0x93b6b3a7) = box12077_12_gram7_run0 :=
  box12077_12_gram7_run0_eq

private def box12077_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram7_run0 0 0 8 10 (-137270758569731) false).map Grid.toRows)
private def box12077_12_gram7_left : Option (Grid 12) := box12077_12_gram7_leftRows.map Grid.ofRows
private theorem box12077_12_gram7_left_eq : splitChild? row12077Orientation.signs box12077_12_gram7_run0 0 0 8 10 (-137270758569731) false = box12077_12_gram7_left := by decide +kernel

private def box12077_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram7_run0 0 0 8 10 (-137270758569731) true).map Grid.toRows)
private def box12077_12_gram7_right : Option (Grid 12) := box12077_12_gram7_rightRows.map Grid.ofRows
private theorem box12077_12_gram7_right_eq : splitChild? row12077Orientation.signs box12077_12_gram7_run0 0 0 8 10 (-137270758569731) true = box12077_12_gram7_right := by decide +kernel

private def box12077_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram7_left.bind (run row12077Orientation.signs 32 0x61a461936183a653a362536265329132613232416130213043b865a86398a1b7b3a732a64286a685b194a68481936583b173917384b964b942b9a3b893b863b8b4a853a8a3b7b3a7b28682a5a385a285))).map Grid.toRows)
private def box12077_12_gram8_run0 : Option (Grid 12) := box12077_12_gram8_run0Rows.map Grid.ofRows
private theorem box12077_12_gram8_run0_eq : (box12077_12_gram7_left.bind (run row12077Orientation.signs 32 0x61a461936183a653a362536265329132613232416130213043b865a86398a1b7b3a732a64286a685b194a68481936583b173917384b964b942b9a3b893b863b8b4a853a8a3b7b3a7b28682a5a385a285)) = box12077_12_gram8_run0 := by decide +kernel

private def box12077_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram8_run0.bind (run row12077Orientation.signs 8 0x61a461936183a653a362536265329132))).map Grid.toRows)
private def box12077_12_gram8_run32 : Option (Grid 12) := box12077_12_gram8_run32Rows.map Grid.ofRows
private theorem box12077_12_gram8_run32_eq : (box12077_12_gram8_run0.bind (run row12077Orientation.signs 8 0x61a461936183a653a362536265329132)) = box12077_12_gram8_run32 := by decide +kernel

private theorem box12077_12_gram8_run : box12077_12_gram7_left.bind (run row12077Orientation.signs 40 0x61a461936183a653a362536265329132613232416130213043b865a86398a1b7b3a732a64286a685b194a68481936583b173917384b964b942b9a3b893b863b8b4a853a8a3b7b3a7b28682a5a385a285) = box12077_12_gram8_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0x61a461936183a653a362536265329132613232416130213043b865a86398a1b7b3a732a64286a685b194a68481936583b173917384b964b942b9a3b893b863b8b4a853a8a3b7b3a7b28682a5a385a285 box12077_12_gram8_run0_eq (box12077_12_gram8_run32_eq)

def box12077_12_gram8 : Tree 12 := .close 40 0x61a461936183a653a362536265329132613232416130213043b865a86398a1b7b3a732a64286a685b194a68481936583b173917384b964b942b9a3b893b863b8b4a853a8a3b7b3a7b28682a5a385a285
private theorem box12077_12_gram8_checked : box12077_12_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram8_run (by decide +kernel)

private def box12077_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram7_right.bind (run row12077Orientation.signs 5 0x403143a6a6b9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram9_run0 : Option (Grid 12) := box12077_12_gram9_run0Rows.map Grid.ofRows
private theorem box12077_12_gram9_run0_eq : (box12077_12_gram7_right.bind (run row12077Orientation.signs 5 0x403143a6a6b9a9b8a6b8)) = box12077_12_gram9_run0 := by decide +kernel

private theorem box12077_12_gram9_run : box12077_12_gram7_right.bind (run row12077Orientation.signs 5 0x403143a6a6b9a9b8a6b8) = box12077_12_gram9_run0 :=
  box12077_12_gram9_run0_eq

private def box12077_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram9_run0 0 0 10 11 (-174465102095357) false).map Grid.toRows)
private def box12077_12_gram9_left : Option (Grid 12) := box12077_12_gram9_leftRows.map Grid.ofRows
private theorem box12077_12_gram9_left_eq : splitChild? row12077Orientation.signs box12077_12_gram9_run0 0 0 10 11 (-174465102095357) false = box12077_12_gram9_left := by decide +kernel

private def box12077_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram9_run0 0 0 10 11 (-174465102095357) true).map Grid.toRows)
private def box12077_12_gram9_right : Option (Grid 12) := box12077_12_gram9_rightRows.map Grid.ofRows
private theorem box12077_12_gram9_right_eq : splitChild? row12077Orientation.signs box12077_12_gram9_run0 0 0 10 11 (-174465102095357) true = box12077_12_gram9_right := by decide +kernel

private def box12077_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram9_left.bind (run row12077Orientation.signs 32 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130213093b865a86398a3b7b3a7608465a38193a163603240313260a6b893b853a8a3b7b3a793b643a6a295608497ba74baa6b984b9b4a9a9b8a6b8a3b863b8a3b7))).map Grid.toRows)
private def box12077_12_gram10_run0 : Option (Grid 12) := box12077_12_gram10_run0Rows.map Grid.ofRows
private theorem box12077_12_gram10_run0_eq : (box12077_12_gram9_left.bind (run row12077Orientation.signs 32 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130213093b865a86398a3b7b3a7608465a38193a163603240313260a6b893b853a8a3b7b3a793b643a6a295608497ba74baa6b984b9b4a9a9b8a6b8a3b863b8a3b7)) = box12077_12_gram10_run0 := by decide +kernel

private def box12077_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram10_run0.bind (run row12077Orientation.signs 32 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130))).map Grid.toRows)
private def box12077_12_gram10_run32 : Option (Grid 12) := box12077_12_gram10_run32Rows.map Grid.ofRows
private theorem box12077_12_gram10_run32_eq : (box12077_12_gram10_run0.bind (run row12077Orientation.signs 32 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130)) = box12077_12_gram10_run32 := by decide +kernel

private def box12077_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram10_run32.bind (run row12077Orientation.signs 5 0x321021a932b891b8a1b7))).map Grid.toRows)
private def box12077_12_gram10_run64 : Option (Grid 12) := box12077_12_gram10_run64Rows.map Grid.ofRows
private theorem box12077_12_gram10_run64_eq : (box12077_12_gram10_run32.bind (run row12077Orientation.signs 5 0x321021a932b891b8a1b7)) = box12077_12_gram10_run64 := by decide +kernel

private theorem box12077_12_gram10_run : box12077_12_gram9_left.bind (run row12077Orientation.signs 69 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130213093b865a86398a3b7b3a7608465a38193a163603240313260a6b893b853a8a3b7b3a793b643a6a295608497ba74baa6b984b9b4a9a9b8a6b8a3b863b8a3b7) = box12077_12_gram10_run64 :=
  run_from_eq row12077Orientation.signs 32 37 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130213093b865a86398a3b7b3a7608465a38193a163603240313260a6b893b853a8a3b7b3a793b643a6a295608497ba74baa6b984b9b4a9a9b8a6b8a3b863b8a3b7 box12077_12_gram10_run0_eq (run_from_eq row12077Orientation.signs 32 5 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130 box12077_12_gram10_run32_eq (box12077_12_gram10_run64_eq))

def box12077_12_gram10 : Tree 12 := .close 69 0x321021a932b891b8a1b7b3a7b1a792b6b28682a5a295a385b1a4a164b263a263816361a2536291322130321021a995b865b8b5a8a1b7b1a7b586b1947194a16491836183b17381636130213093b865a86398a3b7b3a7608465a38193a163603240313260a6b893b853a8a3b7b3a793b643a6a295608497ba74baa6b984b9b4a9a9b8a6b8a3b863b8a3b7
private theorem box12077_12_gram10_checked : box12077_12_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram10_run (by decide +kernel)

private def box12077_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram9_right.bind (run row12077Orientation.signs 32 0x312021a9a1b7b1a7b194a1949132213032103298219792b682b6b286b295a2958295729575a995b8b5a882a6b58693b875a865a893b6918465a3817397ba87ba84b9b4a9a9b8a6b863b853a8b3a7))).map Grid.toRows)
private def box12077_12_gram11_run0 : Option (Grid 12) := box12077_12_gram11_run0Rows.map Grid.ofRows
private theorem box12077_12_gram11_run0_eq : (box12077_12_gram9_right.bind (run row12077Orientation.signs 32 0x312021a9a1b7b1a7b194a1949132213032103298219792b682b6b286b295a2958295729575a995b8b5a882a6b58693b875a865a893b6918465a3817397ba87ba84b9b4a9a9b8a6b863b853a8b3a7)) = box12077_12_gram11_run0 := by decide +kernel

private def box12077_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram11_run0.bind (run row12077Orientation.signs 7 0x312021a9a1b7b1a7b194a1949132))).map Grid.toRows)
private def box12077_12_gram11_run32 : Option (Grid 12) := box12077_12_gram11_run32Rows.map Grid.ofRows
private theorem box12077_12_gram11_run32_eq : (box12077_12_gram11_run0.bind (run row12077Orientation.signs 7 0x312021a9a1b7b1a7b194a1949132)) = box12077_12_gram11_run32 := by decide +kernel

private theorem box12077_12_gram11_run : box12077_12_gram9_right.bind (run row12077Orientation.signs 39 0x312021a9a1b7b1a7b194a1949132213032103298219792b682b6b286b295a2958295729575a995b8b5a882a6b58693b875a865a893b6918465a3817397ba87ba84b9b4a9a9b8a6b863b853a8b3a7) = box12077_12_gram11_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x312021a9a1b7b1a7b194a1949132213032103298219792b682b6b286b295a2958295729575a995b8b5a882a6b58693b875a865a893b6918465a3817397ba87ba84b9b4a9a9b8a6b863b853a8b3a7 box12077_12_gram11_run0_eq (box12077_12_gram11_run32_eq)

def box12077_12_gram11 : Tree 12 := .close 39 0x312021a9a1b7b1a7b194a1949132213032103298219792b682b6b286b295a2958295729575a995b8b5a882a6b58693b875a865a893b6918465a3817397ba87ba84b9b4a9a9b8a6b863b853a8b3a7
private theorem box12077_12_gram11_checked : box12077_12_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram11_run (by decide +kernel)

def box12077_12_gram9 : Tree 12 := .split 5 0x403143a6a6b9a9b8a6b8 10 11 (-174465102095357) box12077_12_gram10 box12077_12_gram11
private theorem box12077_12_gram9_checked : box12077_12_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram9_run box12077_12_gram9_left_eq box12077_12_gram9_right_eq box12077_12_gram10_checked box12077_12_gram11_checked

def box12077_12_gram7 : Tree 12 := .split 2 0x93b6b3a7 8 10 (-137270758569731) box12077_12_gram8 box12077_12_gram9
private theorem box12077_12_gram7_checked : box12077_12_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram7_run box12077_12_gram7_left_eq box12077_12_gram7_right_eq box12077_12_gram8_checked box12077_12_gram9_checked

def box12077_12_gram5 : Tree 12 := .split 1 0xa285 10 11 (-185840251373118) box12077_12_gram6 box12077_12_gram7
private theorem box12077_12_gram5_checked : box12077_12_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram5_run box12077_12_gram5_left_eq box12077_12_gram5_right_eq box12077_12_gram6_checked box12077_12_gram7_checked

def box12077_12_gram3 : Tree 12 := .split 3 0xa3b7b3a7a3b8 8 10 (-159407277986785) box12077_12_gram4 box12077_12_gram5
private theorem box12077_12_gram3_checked : box12077_12_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram3_run box12077_12_gram3_left_eq box12077_12_gram3_right_eq box12077_12_gram4_checked box12077_12_gram5_checked

private theorem box12077_12_gram12_run : box12077_12_gram2_right.bind (run row12077Orientation.signs 0 0x0) = box12077_12_gram2_right :=
  run_from_zero row12077Orientation.signs 0 box12077_12_gram2_right

private def box12077_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram2_right 0 0 8 10 (-159407277986785) false).map Grid.toRows)
private def box12077_12_gram12_left : Option (Grid 12) := box12077_12_gram12_leftRows.map Grid.ofRows
private theorem box12077_12_gram12_left_eq : splitChild? row12077Orientation.signs box12077_12_gram2_right 0 0 8 10 (-159407277986785) false = box12077_12_gram12_left := by decide +kernel

private def box12077_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram2_right 0 0 8 10 (-159407277986785) true).map Grid.toRows)
private def box12077_12_gram12_right : Option (Grid 12) := box12077_12_gram12_rightRows.map Grid.ofRows
private theorem box12077_12_gram12_right_eq : splitChild? row12077Orientation.signs box12077_12_gram2_right 0 0 8 10 (-159407277986785) true = box12077_12_gram12_right := by decide +kernel

private def box12077_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram12_left.bind (run row12077Orientation.signs 24 0x10a3a192a36291322130321021a932a6a285a984a6849184a1636130a6b984b9a9b863b8b4a8b3a782a5a295a985a385))).map Grid.toRows)
private def box12077_12_gram13_run0 : Option (Grid 12) := box12077_12_gram13_run0Rows.map Grid.ofRows
private theorem box12077_12_gram13_run0_eq : (box12077_12_gram12_left.bind (run row12077Orientation.signs 24 0x10a3a192a36291322130321021a932a6a285a984a6849184a1636130a6b984b9a9b863b8b4a8b3a782a5a295a985a385)) = box12077_12_gram13_run0 := by decide +kernel

private theorem box12077_12_gram13_run : box12077_12_gram12_left.bind (run row12077Orientation.signs 24 0x10a3a192a36291322130321021a932a6a285a984a6849184a1636130a6b984b9a9b863b8b4a8b3a782a5a295a985a385) = box12077_12_gram13_run0 :=
  box12077_12_gram13_run0_eq

def box12077_12_gram13 : Tree 12 := .close 24 0x10a3a192a36291322130321021a932a6a285a984a6849184a1636130a6b984b9a9b863b8b4a8b3a782a5a295a985a385
private theorem box12077_12_gram13_checked : box12077_12_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram13_run (by decide +kernel)

private def box12077_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285))).map Grid.toRows)
private def box12077_12_gram14_run0 : Option (Grid 12) := box12077_12_gram14_run0Rows.map Grid.ofRows
private theorem box12077_12_gram14_run0_eq : (box12077_12_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285)) = box12077_12_gram14_run0 := by decide +kernel

private theorem box12077_12_gram14_run : box12077_12_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285) = box12077_12_gram14_run0 :=
  box12077_12_gram14_run0_eq

private def box12077_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram14_run0 0 0 10 11 (-140339654262072) false).map Grid.toRows)
private def box12077_12_gram14_left : Option (Grid 12) := box12077_12_gram14_leftRows.map Grid.ofRows
private theorem box12077_12_gram14_left_eq : splitChild? row12077Orientation.signs box12077_12_gram14_run0 0 0 10 11 (-140339654262072) false = box12077_12_gram14_left := by decide +kernel

private def box12077_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram14_run0 0 0 10 11 (-140339654262072) true).map Grid.toRows)
private def box12077_12_gram14_right : Option (Grid 12) := box12077_12_gram14_rightRows.map Grid.ofRows
private theorem box12077_12_gram14_right_eq : splitChild? row12077Orientation.signs box12077_12_gram14_run0 0 0 10 11 (-140339654262072) true = box12077_12_gram14_right := by decide +kernel

private def box12077_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7))).map Grid.toRows)
private def box12077_12_gram15_run0 : Option (Grid 12) := box12077_12_gram15_run0Rows.map Grid.ofRows
private theorem box12077_12_gram15_run0_eq : (box12077_12_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7)) = box12077_12_gram15_run0 := by decide +kernel

private theorem box12077_12_gram15_run : box12077_12_gram14_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7) = box12077_12_gram15_run0 :=
  box12077_12_gram15_run0_eq

private def box12077_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram15_run0 0 0 8 10 (-137270758569731) false).map Grid.toRows)
private def box12077_12_gram15_left : Option (Grid 12) := box12077_12_gram15_leftRows.map Grid.ofRows
private theorem box12077_12_gram15_left_eq : splitChild? row12077Orientation.signs box12077_12_gram15_run0 0 0 8 10 (-137270758569731) false = box12077_12_gram15_left := by decide +kernel

private def box12077_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_12_gram15_run0 0 0 8 10 (-137270758569731) true).map Grid.toRows)
private def box12077_12_gram15_right : Option (Grid 12) := box12077_12_gram15_rightRows.map Grid.ofRows
private theorem box12077_12_gram15_right_eq : splitChild? row12077Orientation.signs box12077_12_gram15_run0 0 0 8 10 (-137270758569731) true = box12077_12_gram15_right := by decide +kernel

private def box12077_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram15_left.bind (run row12077Orientation.signs 30 0xa19291323241a9212130321021a943a692a642a632a6a68565a39173a163a6b893b8639893b6a68565836130a6b9a9b8a3b863b853a8b3a7a385a285))).map Grid.toRows)
private def box12077_12_gram16_run0 : Option (Grid 12) := box12077_12_gram16_run0Rows.map Grid.ofRows
private theorem box12077_12_gram16_run0_eq : (box12077_12_gram15_left.bind (run row12077Orientation.signs 30 0xa19291323241a9212130321021a943a692a642a632a6a68565a39173a163a6b893b8639893b6a68565836130a6b9a9b8a3b863b853a8b3a7a385a285)) = box12077_12_gram16_run0 := by decide +kernel

private theorem box12077_12_gram16_run : box12077_12_gram15_left.bind (run row12077Orientation.signs 30 0xa19291323241a9212130321021a943a692a642a632a6a68565a39173a163a6b893b8639893b6a68565836130a6b9a9b8a3b863b853a8b3a7a385a285) = box12077_12_gram16_run0 :=
  box12077_12_gram16_run0_eq

def box12077_12_gram16 : Tree 12 := .close 30 0xa19291323241a9212130321021a943a692a642a632a6a68565a39173a163a6b893b8639893b6a68565836130a6b9a9b8a3b863b853a8b3a7a385a285
private theorem box12077_12_gram16_checked : box12077_12_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12077_12_gram16_run (by decide +kernel)

private def box12077_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram15_right.bind (run row12077Orientation.signs 32 0x6532321021a932a8a285a19491a221303210a9b853b832a8a3b7a1b7b3a7219792b682b6b28697b5b295a29582957295ba85a2858265b19491a275a995b865b8b5a8a1b792b6b586b286a38565a8658275a882a697ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_12_gram17_run0 : Option (Grid 12) := box12077_12_gram17_run0Rows.map Grid.ofRows
private theorem box12077_12_gram17_run0_eq : (box12077_12_gram15_right.bind (run row12077Orientation.signs 32 0x6532321021a932a8a285a19491a221303210a9b853b832a8a3b7a1b7b3a7219792b682b6b28697b5b295a29582957295ba85a2858265b19491a275a995b865b8b5a8a1b792b6b586b286a38565a8658275a882a697ba87bab4a9a9b8a6b8)) = box12077_12_gram17_run0 := by decide +kernel

private def box12077_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram17_run0.bind (run row12077Orientation.signs 15 0x6532321021a932a8a285a19491a221303210a9b853b832a8a3b7a1b7b3a7))).map Grid.toRows)
private def box12077_12_gram17_run32 : Option (Grid 12) := box12077_12_gram17_run32Rows.map Grid.ofRows
private theorem box12077_12_gram17_run32_eq : (box12077_12_gram17_run0.bind (run row12077Orientation.signs 15 0x6532321021a932a8a285a19491a221303210a9b853b832a8a3b7a1b7b3a7)) = box12077_12_gram17_run32 := by decide +kernel

private theorem box12077_12_gram17_run : box12077_12_gram15_right.bind (run row12077Orientation.signs 47 0x6532321021a932a8a285a19491a221303210a9b853b832a8a3b7a1b7b3a7219792b682b6b28697b5b295a29582957295ba85a2858265b19491a275a995b865b8b5a8a1b792b6b586b286a38565a8658275a882a697ba87bab4a9a9b8a6b8) = box12077_12_gram17_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x6532321021a932a8a285a19491a221303210a9b853b832a8a3b7a1b7b3a7219792b682b6b28697b5b295a29582957295ba85a2858265b19491a275a995b865b8b5a8a1b792b6b586b286a38565a8658275a882a697ba87bab4a9a9b8a6b8 box12077_12_gram17_run0_eq (box12077_12_gram17_run32_eq)

def box12077_12_gram17 : Tree 12 := .close 47 0x6532321021a932a8a285a19491a221303210a9b853b832a8a3b7a1b7b3a7219792b682b6b28697b5b295a29582957295ba85a2858265b19491a275a995b865b8b5a8a1b792b6b586b286a38565a8658275a882a697ba87bab4a9a9b8a6b8
private theorem box12077_12_gram17_checked : box12077_12_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram17_run (by decide +kernel)

def box12077_12_gram15 : Tree 12 := .split 3 0xa6b9a9b8a3b7 8 10 (-137270758569731) box12077_12_gram16 box12077_12_gram17
private theorem box12077_12_gram15_checked : box12077_12_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram15_run box12077_12_gram15_left_eq box12077_12_gram15_right_eq box12077_12_gram16_checked box12077_12_gram17_checked

private def box12077_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_12_gram14_right.bind (run row12077Orientation.signs 12 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a295a6b9a9b8))).map Grid.toRows)
private def box12077_12_gram18_run0 : Option (Grid 12) := box12077_12_gram18_run0Rows.map Grid.ofRows
private theorem box12077_12_gram18_run0_eq : (box12077_12_gram14_right.bind (run row12077Orientation.signs 12 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a295a6b9a9b8)) = box12077_12_gram18_run0 := by decide +kernel

private theorem box12077_12_gram18_run : box12077_12_gram14_right.bind (run row12077Orientation.signs 12 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a295a6b9a9b8) = box12077_12_gram18_run0 :=
  box12077_12_gram18_run0_eq

def box12077_12_gram18 : Tree 12 := .close 12 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a295a6b9a9b8
private theorem box12077_12_gram18_checked : box12077_12_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12077_12_gram18_run (by decide +kernel)

def box12077_12_gram14 : Tree 12 := .split 2 0xa685a285 10 11 (-140339654262072) box12077_12_gram15 box12077_12_gram18
private theorem box12077_12_gram14_checked : box12077_12_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram14_run box12077_12_gram14_left_eq box12077_12_gram14_right_eq box12077_12_gram15_checked box12077_12_gram18_checked

def box12077_12_gram12 : Tree 12 := .split 0 0x0 8 10 (-159407277986785) box12077_12_gram13 box12077_12_gram14
private theorem box12077_12_gram12_checked : box12077_12_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_12_gram12_run box12077_12_gram12_left_eq box12077_12_gram12_right_eq box12077_12_gram13_checked box12077_12_gram14_checked

def box12077_12_gram2 : Tree 12 := .split 1 0x84a5 10 11 (-163089952817595) box12077_12_gram3 box12077_12_gram12
theorem box12077_12_gram2_checked : box12077_12_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_12_gram2_run box12077_12_gram2_left_eq box12077_12_gram2_right_eq box12077_12_gram3_checked box12077_12_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

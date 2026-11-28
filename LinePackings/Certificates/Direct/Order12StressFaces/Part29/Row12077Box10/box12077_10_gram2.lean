module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

/-! # Gram checks for row 12077 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram1_left.bind (run row12077Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box12077_10_gram2_run0 : Option (Grid 12) := box12077_10_gram2_run0Rows.map Grid.ofRows
private theorem box12077_10_gram2_run0_eq : (box12077_10_gram1_left.bind (run row12077Orientation.signs 1 0x84a5)) = box12077_10_gram2_run0 := by decide +kernel

private theorem box12077_10_gram2_run : box12077_10_gram1_left.bind (run row12077Orientation.signs 1 0x84a5) = box12077_10_gram2_run0 :=
  box12077_10_gram2_run0_eq

private def box12077_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram2_run0 0 0 10 11 (-161990188302143) false).map Grid.toRows)
private def box12077_10_gram2_left : Option (Grid 12) := box12077_10_gram2_leftRows.map Grid.ofRows
private theorem box12077_10_gram2_left_eq : splitChild? row12077Orientation.signs box12077_10_gram2_run0 0 0 10 11 (-161990188302143) false = box12077_10_gram2_left := by decide +kernel

private def box12077_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram2_run0 0 0 10 11 (-161990188302143) true).map Grid.toRows)
private def box12077_10_gram2_right : Option (Grid 12) := box12077_10_gram2_rightRows.map Grid.ofRows
private theorem box12077_10_gram2_right_eq : splitChild? row12077Orientation.signs box12077_10_gram2_run0 0 0 10 11 (-161990188302143) true = box12077_10_gram2_right := by decide +kernel

private def box12077_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram2_left.bind (run row12077Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box12077_10_gram3_run0 : Option (Grid 12) := box12077_10_gram3_run0Rows.map Grid.ofRows
private theorem box12077_10_gram3_run0_eq : (box12077_10_gram2_left.bind (run row12077Orientation.signs 1 0xa3b8)) = box12077_10_gram3_run0 := by decide +kernel

private theorem box12077_10_gram3_run : box12077_10_gram2_left.bind (run row12077Orientation.signs 1 0xa3b8) = box12077_10_gram3_run0 :=
  box12077_10_gram3_run0_eq

private def box12077_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram3_run0 0 0 8 10 (-160244914980894) false).map Grid.toRows)
private def box12077_10_gram3_left : Option (Grid 12) := box12077_10_gram3_leftRows.map Grid.ofRows
private theorem box12077_10_gram3_left_eq : splitChild? row12077Orientation.signs box12077_10_gram3_run0 0 0 8 10 (-160244914980894) false = box12077_10_gram3_left := by decide +kernel

private def box12077_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram3_run0 0 0 8 10 (-160244914980894) true).map Grid.toRows)
private def box12077_10_gram3_right : Option (Grid 12) := box12077_10_gram3_rightRows.map Grid.ofRows
private theorem box12077_10_gram3_right_eq : splitChild? row12077Orientation.signs box12077_10_gram3_run0 0 0 8 10 (-160244914980894) true = box12077_10_gram3_right := by decide +kernel

private def box12077_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12077_10_gram4_run0 : Option (Grid 12) := box12077_10_gram4_run0Rows.map Grid.ofRows
private theorem box12077_10_gram4_run0_eq : (box12077_10_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8)) = box12077_10_gram4_run0 := by decide +kernel

private theorem box12077_10_gram4_run : box12077_10_gram3_left.bind (run row12077Orientation.signs 1 0xb4a8) = box12077_10_gram4_run0 :=
  box12077_10_gram4_run0_eq

def box12077_10_gram4 : Tree 12 := .close 1 0xb4a8
private theorem box12077_10_gram4_checked : box12077_10_gram4.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram4_run (by decide +kernel)

private def box12077_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram3_right.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_10_gram5_run0 : Option (Grid 12) := box12077_10_gram5_run0Rows.map Grid.ofRows
private theorem box12077_10_gram5_run0_eq : (box12077_10_gram3_right.bind (run row12077Orientation.signs 1 0xa285)) = box12077_10_gram5_run0 := by decide +kernel

private theorem box12077_10_gram5_run : box12077_10_gram3_right.bind (run row12077Orientation.signs 1 0xa285) = box12077_10_gram5_run0 :=
  box12077_10_gram5_run0_eq

private def box12077_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram5_run0 0 0 10 11 (-184920933208459) false).map Grid.toRows)
private def box12077_10_gram5_left : Option (Grid 12) := box12077_10_gram5_leftRows.map Grid.ofRows
private theorem box12077_10_gram5_left_eq : splitChild? row12077Orientation.signs box12077_10_gram5_run0 0 0 10 11 (-184920933208459) false = box12077_10_gram5_left := by decide +kernel

private def box12077_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram5_run0 0 0 10 11 (-184920933208459) true).map Grid.toRows)
private def box12077_10_gram5_right : Option (Grid 12) := box12077_10_gram5_rightRows.map Grid.ofRows
private theorem box12077_10_gram5_right_eq : splitChild? row12077Orientation.signs box12077_10_gram5_run0 0 0 10 11 (-184920933208459) true = box12077_10_gram5_right := by decide +kernel

private def box12077_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram5_left.bind (run row12077Orientation.signs 32 0xa641a62161302130321061b921a991b8a9b7a1b7b1a7b1a4a16461838163603261306398a1b7b1948193b173917397ba93b8b3a793b6a9b7a3b7b3a7a68497ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_10_gram6_run0 : Option (Grid 12) := box12077_10_gram6_run0Rows.map Grid.ofRows
private theorem box12077_10_gram6_run0_eq : (box12077_10_gram5_left.bind (run row12077Orientation.signs 32 0xa641a62161302130321061b921a991b8a9b7a1b7b1a7b1a4a16461838163603261306398a1b7b1948193b173917397ba93b8b3a793b6a9b7a3b7b3a7a68497ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7)) = box12077_10_gram6_run0 := by decide +kernel

private def box12077_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram6_run0.bind (run row12077Orientation.signs 8 0xa641a62161302130321061b921a991b8))).map Grid.toRows)
private def box12077_10_gram6_run32 : Option (Grid 12) := box12077_10_gram6_run32Rows.map Grid.ofRows
private theorem box12077_10_gram6_run32_eq : (box12077_10_gram6_run0.bind (run row12077Orientation.signs 8 0xa641a62161302130321061b921a991b8)) = box12077_10_gram6_run32 := by decide +kernel

private theorem box12077_10_gram6_run : box12077_10_gram5_left.bind (run row12077Orientation.signs 40 0xa641a62161302130321061b921a991b8a9b7a1b7b1a7b1a4a16461838163603261306398a1b7b1948193b173917397ba93b8b3a793b6a9b7a3b7b3a7a68497ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7) = box12077_10_gram6_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0xa641a62161302130321061b921a991b8a9b7a1b7b1a7b1a4a16461838163603261306398a1b7b1948193b173917397ba93b8b3a793b6a9b7a3b7b3a7a68497ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7 box12077_10_gram6_run0_eq (box12077_10_gram6_run32_eq)

def box12077_10_gram6 : Tree 12 := .close 40 0xa641a62161302130321061b921a991b8a9b7a1b7b1a7b1a4a16461838163603261306398a1b7b1948193b173917397ba93b8b3a793b6a9b7a3b7b3a7a68497ba64b9a9b8a6b8a3b8b4a8a9b7a3b7b3a7
private theorem box12077_10_gram6_checked : box12077_10_gram6.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram6_run (by decide +kernel)

private def box12077_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram5_right.bind (run row12077Orientation.signs 2 0xa3b7b3a7))).map Grid.toRows)
private def box12077_10_gram7_run0 : Option (Grid 12) := box12077_10_gram7_run0Rows.map Grid.ofRows
private theorem box12077_10_gram7_run0_eq : (box12077_10_gram5_right.bind (run row12077Orientation.signs 2 0xa3b7b3a7)) = box12077_10_gram7_run0 := by decide +kernel

private theorem box12077_10_gram7_run : box12077_10_gram5_right.bind (run row12077Orientation.signs 2 0xa3b7b3a7) = box12077_10_gram7_run0 :=
  box12077_10_gram7_run0_eq

private def box12077_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram7_run0 0 0 8 10 (-137605048961454) false).map Grid.toRows)
private def box12077_10_gram7_left : Option (Grid 12) := box12077_10_gram7_leftRows.map Grid.ofRows
private theorem box12077_10_gram7_left_eq : splitChild? row12077Orientation.signs box12077_10_gram7_run0 0 0 8 10 (-137605048961454) false = box12077_10_gram7_left := by decide +kernel

private def box12077_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram7_run0 0 0 8 10 (-137605048961454) true).map Grid.toRows)
private def box12077_10_gram7_right : Option (Grid 12) := box12077_10_gram7_rightRows.map Grid.ofRows
private theorem box12077_10_gram7_right_eq : splitChild? row12077Orientation.signs box12077_10_gram7_run0 0 0 8 10 (-137605048961454) true = box12077_10_gram7_right := by decide +kernel

private def box12077_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram7_left.bind (run row12077Orientation.signs 29 0xa653a3625362635265323241213043b865a853a86398b3a793b632a64286a685a684658384b964b942b9a3b863b8b4a853a8a3b7b3a7a385a285))).map Grid.toRows)
private def box12077_10_gram8_run0 : Option (Grid 12) := box12077_10_gram8_run0Rows.map Grid.ofRows
private theorem box12077_10_gram8_run0_eq : (box12077_10_gram7_left.bind (run row12077Orientation.signs 29 0xa653a3625362635265323241213043b865a853a86398b3a793b632a64286a685a684658384b964b942b9a3b863b8b4a853a8a3b7b3a7a385a285)) = box12077_10_gram8_run0 := by decide +kernel

private theorem box12077_10_gram8_run : box12077_10_gram7_left.bind (run row12077Orientation.signs 29 0xa653a3625362635265323241213043b865a853a86398b3a793b632a64286a685a684658384b964b942b9a3b863b8b4a853a8a3b7b3a7a385a285) = box12077_10_gram8_run0 :=
  box12077_10_gram8_run0_eq

def box12077_10_gram8 : Tree 12 := .close 29 0xa653a3625362635265323241213043b865a853a86398b3a793b632a64286a685a684658384b964b942b9a3b863b8b4a853a8a3b7b3a7a385a285
private theorem box12077_10_gram8_checked : box12077_10_gram8.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram8_run (by decide +kernel)

private def box12077_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram7_right.bind (run row12077Orientation.signs 5 0x75a897ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram9_run0 : Option (Grid 12) := box12077_10_gram9_run0Rows.map Grid.ofRows
private theorem box12077_10_gram9_run0_eq : (box12077_10_gram7_right.bind (run row12077Orientation.signs 5 0x75a897ba87baa6b9a9b8)) = box12077_10_gram9_run0 := by decide +kernel

private theorem box12077_10_gram9_run : box12077_10_gram7_right.bind (run row12077Orientation.signs 5 0x75a897ba87baa6b9a9b8) = box12077_10_gram9_run0 :=
  box12077_10_gram9_run0_eq

private def box12077_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram9_run0 0 0 10 11 (-173455560755301) false).map Grid.toRows)
private def box12077_10_gram9_left : Option (Grid 12) := box12077_10_gram9_leftRows.map Grid.ofRows
private theorem box12077_10_gram9_left_eq : splitChild? row12077Orientation.signs box12077_10_gram9_run0 0 0 10 11 (-173455560755301) false = box12077_10_gram9_left := by decide +kernel

private def box12077_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram9_run0 0 0 10 11 (-173455560755301) true).map Grid.toRows)
private def box12077_10_gram9_right : Option (Grid 12) := box12077_10_gram9_rightRows.map Grid.ofRows
private theorem box12077_10_gram9_right_eq : splitChild? row12077Orientation.signs box12077_10_gram9_run0 0 0 10 11 (-173455560755301) true = box12077_10_gram9_right := by decide +kernel

private def box12077_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram9_left.bind (run row12077Orientation.signs 32 0x96526532923193212130321091ba21a9a1b7b1a791a732a6a285b194a1649183618381636130213032106398219782957295a19460848193b1739173603240312130321075a995b893b8b5a8b3a72197b586729575a965a853a8a3b7b3a793a643a665a397ba84b9b4a9a9b8a6b8a3b863b853a8a3b7b3a7))).map Grid.toRows)
private def box12077_10_gram10_run0 : Option (Grid 12) := box12077_10_gram10_run0Rows.map Grid.ofRows
private theorem box12077_10_gram10_run0_eq : (box12077_10_gram9_left.bind (run row12077Orientation.signs 32 0x96526532923193212130321091ba21a9a1b7b1a791a732a6a285b194a1649183618381636130213032106398219782957295a19460848193b1739173603240312130321075a995b893b8b5a8b3a72197b586729575a965a853a8a3b7b3a793a643a665a397ba84b9b4a9a9b8a6b8a3b863b853a8a3b7b3a7)) = box12077_10_gram10_run0 := by decide +kernel

private def box12077_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram10_run0.bind (run row12077Orientation.signs 28 0x96526532923193212130321091ba21a9a1b7b1a791a732a6a285b194a1649183618381636130213032106398219782957295a19460848193))).map Grid.toRows)
private def box12077_10_gram10_run32 : Option (Grid 12) := box12077_10_gram10_run32Rows.map Grid.ofRows
private theorem box12077_10_gram10_run32_eq : (box12077_10_gram10_run0.bind (run row12077Orientation.signs 28 0x96526532923193212130321091ba21a9a1b7b1a791a732a6a285b194a1649183618381636130213032106398219782957295a19460848193)) = box12077_10_gram10_run32 := by decide +kernel

private theorem box12077_10_gram10_run : box12077_10_gram9_left.bind (run row12077Orientation.signs 60 0x96526532923193212130321091ba21a9a1b7b1a791a732a6a285b194a1649183618381636130213032106398219782957295a19460848193b1739173603240312130321075a995b893b8b5a8b3a72197b586729575a965a853a8a3b7b3a793a643a665a397ba84b9b4a9a9b8a6b8a3b863b853a8a3b7b3a7) = box12077_10_gram10_run32 :=
  run_from_eq row12077Orientation.signs 32 28 0x96526532923193212130321091ba21a9a1b7b1a791a732a6a285b194a1649183618381636130213032106398219782957295a19460848193b1739173603240312130321075a995b893b8b5a8b3a72197b586729575a965a853a8a3b7b3a793a643a665a397ba84b9b4a9a9b8a6b8a3b863b853a8a3b7b3a7 box12077_10_gram10_run0_eq (box12077_10_gram10_run32_eq)

def box12077_10_gram10 : Tree 12 := .close 60 0x96526532923193212130321091ba21a9a1b7b1a791a732a6a285b194a1649183618381636130213032106398219782957295a19460848193b1739173603240312130321075a995b893b8b5a8b3a72197b586729575a965a853a8a3b7b3a793a643a665a397ba84b9b4a9a9b8a6b8a3b863b853a8a3b7b3a7
private theorem box12077_10_gram10_checked : box12077_10_gram10.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram10_run (by decide +kernel)

private def box12077_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram9_right.bind (run row12077Orientation.signs 32 0x215351b253925192b1322130321032a8a3b7b3a75197219792b682b6b286b295a29582957295a38551a4b19491a22130321054b975a995b853b8b5a8219792b6b586b286a285a19491a22130321072a965a8219782a6a2957295a68565a3a16397ba75a9b4a9a9b8a6b863b853a8a3b7b3a7))).map Grid.toRows)
private def box12077_10_gram11_run0 : Option (Grid 12) := box12077_10_gram11_run0Rows.map Grid.ofRows
private theorem box12077_10_gram11_run0_eq : (box12077_10_gram9_right.bind (run row12077Orientation.signs 32 0x215351b253925192b1322130321032a8a3b7b3a75197219792b682b6b286b295a29582957295a38551a4b19491a22130321054b975a995b853b8b5a8219792b6b586b286a285a19491a22130321072a965a8219782a6a2957295a68565a3a16397ba75a9b4a9a9b8a6b863b853a8a3b7b3a7)) = box12077_10_gram11_run0 := by decide +kernel

private def box12077_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram11_run0.bind (run row12077Orientation.signs 25 0x215351b253925192b1322130321032a8a3b7b3a75197219792b682b6b286b295a29582957295a38551a4b19491a221303210))).map Grid.toRows)
private def box12077_10_gram11_run32 : Option (Grid 12) := box12077_10_gram11_run32Rows.map Grid.ofRows
private theorem box12077_10_gram11_run32_eq : (box12077_10_gram11_run0.bind (run row12077Orientation.signs 25 0x215351b253925192b1322130321032a8a3b7b3a75197219792b682b6b286b295a29582957295a38551a4b19491a221303210)) = box12077_10_gram11_run32 := by decide +kernel

private theorem box12077_10_gram11_run : box12077_10_gram9_right.bind (run row12077Orientation.signs 57 0x215351b253925192b1322130321032a8a3b7b3a75197219792b682b6b286b295a29582957295a38551a4b19491a22130321054b975a995b853b8b5a8219792b6b586b286a285a19491a22130321072a965a8219782a6a2957295a68565a3a16397ba75a9b4a9a9b8a6b863b853a8a3b7b3a7) = box12077_10_gram11_run32 :=
  run_from_eq row12077Orientation.signs 32 25 0x215351b253925192b1322130321032a8a3b7b3a75197219792b682b6b286b295a29582957295a38551a4b19491a22130321054b975a995b853b8b5a8219792b6b586b286a285a19491a22130321072a965a8219782a6a2957295a68565a3a16397ba75a9b4a9a9b8a6b863b853a8a3b7b3a7 box12077_10_gram11_run0_eq (box12077_10_gram11_run32_eq)

def box12077_10_gram11 : Tree 12 := .close 57 0x215351b253925192b1322130321032a8a3b7b3a75197219792b682b6b286b295a29582957295a38551a4b19491a22130321054b975a995b853b8b5a8219792b6b586b286a285a19491a22130321072a965a8219782a6a2957295a68565a3a16397ba75a9b4a9a9b8a6b863b853a8a3b7b3a7
private theorem box12077_10_gram11_checked : box12077_10_gram11.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram11_run (by decide +kernel)

def box12077_10_gram9 : Tree 12 := .split 5 0x75a897ba87baa6b9a9b8 10 11 (-173455560755301) box12077_10_gram10 box12077_10_gram11
private theorem box12077_10_gram9_checked : box12077_10_gram9.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram9_run box12077_10_gram9_left_eq box12077_10_gram9_right_eq box12077_10_gram10_checked box12077_10_gram11_checked

def box12077_10_gram7 : Tree 12 := .split 2 0xa3b7b3a7 8 10 (-137605048961454) box12077_10_gram8 box12077_10_gram9
private theorem box12077_10_gram7_checked : box12077_10_gram7.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram7_run box12077_10_gram7_left_eq box12077_10_gram7_right_eq box12077_10_gram8_checked box12077_10_gram9_checked

def box12077_10_gram5 : Tree 12 := .split 1 0xa285 10 11 (-184920933208459) box12077_10_gram6 box12077_10_gram7
private theorem box12077_10_gram5_checked : box12077_10_gram5.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram5_run box12077_10_gram5_left_eq box12077_10_gram5_right_eq box12077_10_gram6_checked box12077_10_gram7_checked

def box12077_10_gram3 : Tree 12 := .split 1 0xa3b8 8 10 (-160244914980894) box12077_10_gram4 box12077_10_gram5
private theorem box12077_10_gram3_checked : box12077_10_gram3.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram3_run box12077_10_gram3_left_eq box12077_10_gram3_right_eq box12077_10_gram4_checked box12077_10_gram5_checked

private theorem box12077_10_gram12_run : box12077_10_gram2_right.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram2_right :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram2_right

private def box12077_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram2_right 0 0 8 10 (-160244914980894) false).map Grid.toRows)
private def box12077_10_gram12_left : Option (Grid 12) := box12077_10_gram12_leftRows.map Grid.ofRows
private theorem box12077_10_gram12_left_eq : splitChild? row12077Orientation.signs box12077_10_gram2_right 0 0 8 10 (-160244914980894) false = box12077_10_gram12_left := by decide +kernel

private def box12077_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram2_right 0 0 8 10 (-160244914980894) true).map Grid.toRows)
private def box12077_10_gram12_right : Option (Grid 12) := box12077_10_gram12_rightRows.map Grid.ofRows
private theorem box12077_10_gram12_right_eq : splitChild? row12077Orientation.signs box12077_10_gram2_right 0 0 8 10 (-160244914980894) true = box12077_10_gram12_right := by decide +kernel

private def box12077_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram12_left.bind (run row12077Orientation.signs 32 0x329882a5a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a295a385a6849184a1636130a6b984b9a9b863b8b4a853a8b3a7a385))).map Grid.toRows)
private def box12077_10_gram13_run0 : Option (Grid 12) := box12077_10_gram13_run0Rows.map Grid.ofRows
private theorem box12077_10_gram13_run0_eq : (box12077_10_gram12_left.bind (run row12077Orientation.signs 32 0x329882a5a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a295a385a6849184a1636130a6b984b9a9b863b8b4a853a8b3a7a385)) = box12077_10_gram13_run0 := by decide +kernel

private def box12077_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram13_run0.bind (run row12077Orientation.signs 2 0x329882a5))).map Grid.toRows)
private def box12077_10_gram13_run32 : Option (Grid 12) := box12077_10_gram13_run32Rows.map Grid.ofRows
private theorem box12077_10_gram13_run32_eq : (box12077_10_gram13_run0.bind (run row12077Orientation.signs 2 0x329882a5)) = box12077_10_gram13_run32 := by decide +kernel

private theorem box12077_10_gram13_run : box12077_10_gram12_left.bind (run row12077Orientation.signs 34 0x329882a5a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a295a385a6849184a1636130a6b984b9a9b863b8b4a853a8b3a7a385) = box12077_10_gram13_run32 :=
  run_from_eq row12077Orientation.signs 32 2 0x329882a5a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a295a385a6849184a1636130a6b984b9a9b863b8b4a853a8b3a7a385 box12077_10_gram13_run0_eq (box12077_10_gram13_run32_eq)

def box12077_10_gram13 : Tree 12 := .close 34 0x329882a5a28482b3b26342633241432121303210b2a942a921a993b843b86398b3a793b632a64286a295a385a6849184a1636130a6b984b9a9b863b8b4a853a8b3a7a385
private theorem box12077_10_gram13_checked : box12077_10_gram13.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram13_run (by decide +kernel)

private def box12077_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285))).map Grid.toRows)
private def box12077_10_gram14_run0 : Option (Grid 12) := box12077_10_gram14_run0Rows.map Grid.ofRows
private theorem box12077_10_gram14_run0_eq : (box12077_10_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285)) = box12077_10_gram14_run0 := by decide +kernel

private theorem box12077_10_gram14_run : box12077_10_gram12_right.bind (run row12077Orientation.signs 2 0xa685a285) = box12077_10_gram14_run0 :=
  box12077_10_gram14_run0_eq

private def box12077_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram14_run0 0 0 10 11 (-139059443395828) false).map Grid.toRows)
private def box12077_10_gram14_left : Option (Grid 12) := box12077_10_gram14_leftRows.map Grid.ofRows
private theorem box12077_10_gram14_left_eq : splitChild? row12077Orientation.signs box12077_10_gram14_run0 0 0 10 11 (-139059443395828) false = box12077_10_gram14_left := by decide +kernel

private def box12077_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram14_run0 0 0 10 11 (-139059443395828) true).map Grid.toRows)
private def box12077_10_gram14_right : Option (Grid 12) := box12077_10_gram14_rightRows.map Grid.ofRows
private theorem box12077_10_gram14_right_eq : splitChild? row12077Orientation.signs box12077_10_gram14_run0 0 0 10 11 (-139059443395828) true = box12077_10_gram14_right := by decide +kernel

private def box12077_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram14_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_10_gram15_run0 : Option (Grid 12) := box12077_10_gram15_run0Rows.map Grid.ofRows
private theorem box12077_10_gram15_run0_eq : (box12077_10_gram14_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_10_gram15_run0 := by decide +kernel

private theorem box12077_10_gram15_run : box12077_10_gram14_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_10_gram15_run0 :=
  box12077_10_gram15_run0_eq

private def box12077_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram15_run0 0 0 8 10 (-137605048961454) false).map Grid.toRows)
private def box12077_10_gram15_left : Option (Grid 12) := box12077_10_gram15_leftRows.map Grid.ofRows
private theorem box12077_10_gram15_left_eq : splitChild? row12077Orientation.signs box12077_10_gram15_run0 0 0 8 10 (-137605048961454) false = box12077_10_gram15_left := by decide +kernel

private def box12077_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram15_run0 0 0 8 10 (-137605048961454) true).map Grid.toRows)
private def box12077_10_gram15_right : Option (Grid 12) := box12077_10_gram15_rightRows.map Grid.ofRows
private theorem box12077_10_gram15_right_eq : splitChild? row12077Orientation.signs box12077_10_gram15_run0 0 0 8 10 (-137605048961454) true = box12077_10_gram15_right := by decide +kernel

private def box12077_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram15_left.bind (run row12077Orientation.signs 32 0x321021b8329882b6b286b2958265b1948193816391a261a22130a6b895b865b893b8b5a893b632a6a68565b3b5a3b583b173a163a6b9a9b8a6b8a3b863b8b4a853a8b3a7a385a285))).map Grid.toRows)
private def box12077_10_gram16_run0 : Option (Grid 12) := box12077_10_gram16_run0Rows.map Grid.ofRows
private theorem box12077_10_gram16_run0_eq : (box12077_10_gram15_left.bind (run row12077Orientation.signs 32 0x321021b8329882b6b286b2958265b1948193816391a261a22130a6b895b865b893b8b5a893b632a6a68565b3b5a3b583b173a163a6b9a9b8a6b8a3b863b8b4a853a8b3a7a385a285)) = box12077_10_gram16_run0 := by decide +kernel

private def box12077_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram16_run0.bind (run row12077Orientation.signs 4 0x321021b8329882b6))).map Grid.toRows)
private def box12077_10_gram16_run32 : Option (Grid 12) := box12077_10_gram16_run32Rows.map Grid.ofRows
private theorem box12077_10_gram16_run32_eq : (box12077_10_gram16_run0.bind (run row12077Orientation.signs 4 0x321021b8329882b6)) = box12077_10_gram16_run32 := by decide +kernel

private theorem box12077_10_gram16_run : box12077_10_gram15_left.bind (run row12077Orientation.signs 36 0x321021b8329882b6b286b2958265b1948193816391a261a22130a6b895b865b893b8b5a893b632a6a68565b3b5a3b583b173a163a6b9a9b8a6b8a3b863b8b4a853a8b3a7a385a285) = box12077_10_gram16_run32 :=
  run_from_eq row12077Orientation.signs 32 4 0x321021b8329882b6b286b2958265b1948193816391a261a22130a6b895b865b893b8b5a893b632a6a68565b3b5a3b583b173a163a6b9a9b8a6b8a3b863b8b4a853a8b3a7a385a285 box12077_10_gram16_run0_eq (box12077_10_gram16_run32_eq)

def box12077_10_gram16 : Tree 12 := .close 36 0x321021b8329882b6b286b2958265b1948193816391a261a22130a6b895b865b893b8b5a893b632a6a68565b3b5a3b583b173a163a6b9a9b8a6b8a3b863b8b4a853a8b3a7a385a285
private theorem box12077_10_gram16_checked : box12077_10_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram16_run (by decide +kernel)

private def box12077_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram15_right.bind (run row12077Orientation.signs 11 0x85bab5a8a8b5ba85b5a8b586658282a6a295a9b8a6b8))).map Grid.toRows)
private def box12077_10_gram17_run0 : Option (Grid 12) := box12077_10_gram17_run0Rows.map Grid.ofRows
private theorem box12077_10_gram17_run0_eq : (box12077_10_gram15_right.bind (run row12077Orientation.signs 11 0x85bab5a8a8b5ba85b5a8b586658282a6a295a9b8a6b8)) = box12077_10_gram17_run0 := by decide +kernel

private theorem box12077_10_gram17_run : box12077_10_gram15_right.bind (run row12077Orientation.signs 11 0x85bab5a8a8b5ba85b5a8b586658282a6a295a9b8a6b8) = box12077_10_gram17_run0 :=
  box12077_10_gram17_run0_eq

def box12077_10_gram17 : Tree 12 := .close 11 0x85bab5a8a8b5ba85b5a8b586658282a6a295a9b8a6b8
private theorem box12077_10_gram17_checked : box12077_10_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram17_run (by decide +kernel)

def box12077_10_gram15 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-137605048961454) box12077_10_gram16 box12077_10_gram17
private theorem box12077_10_gram15_checked : box12077_10_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram15_run box12077_10_gram15_left_eq box12077_10_gram15_right_eq box12077_10_gram16_checked box12077_10_gram17_checked

private def box12077_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8))).map Grid.toRows)
private def box12077_10_gram18_run0 : Option (Grid 12) := box12077_10_gram18_run0Rows.map Grid.ofRows
private theorem box12077_10_gram18_run0_eq : (box12077_10_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8)) = box12077_10_gram18_run0 := by decide +kernel

private theorem box12077_10_gram18_run : box12077_10_gram14_right.bind (run row12077Orientation.signs 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8) = box12077_10_gram18_run0 :=
  box12077_10_gram18_run0_eq

def box12077_10_gram18 : Tree 12 := .close 11 0xa098a9b6a8b6a685658282a682b9b2a9a6b8a6b9a9b8
private theorem box12077_10_gram18_checked : box12077_10_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram18_run (by decide +kernel)

def box12077_10_gram14 : Tree 12 := .split 2 0xa685a285 10 11 (-139059443395828) box12077_10_gram15 box12077_10_gram18
private theorem box12077_10_gram14_checked : box12077_10_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram14_run box12077_10_gram14_left_eq box12077_10_gram14_right_eq box12077_10_gram15_checked box12077_10_gram18_checked

def box12077_10_gram12 : Tree 12 := .split 0 0x0 8 10 (-160244914980894) box12077_10_gram13 box12077_10_gram14
private theorem box12077_10_gram12_checked : box12077_10_gram12.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram12_run box12077_10_gram12_left_eq box12077_10_gram12_right_eq box12077_10_gram13_checked box12077_10_gram14_checked

def box12077_10_gram2 : Tree 12 := .split 1 0x84a5 10 11 (-161990188302143) box12077_10_gram3 box12077_10_gram12
theorem box12077_10_gram2_checked : box12077_10_gram2.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram2_run box12077_10_gram2_left_eq box12077_10_gram2_right_eq box12077_10_gram3_checked box12077_10_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_6_gram2_run : box21995_6_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram1_left

private def box21995_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram1_left 0 0 0 5 (163333357039776) false).map Grid.toRows)
private def box21995_6_gram2_left : Option (Grid 12) := box21995_6_gram2_leftRows.map Grid.ofRows
private theorem box21995_6_gram2_left_eq : splitChild? row21995Orientation.signs box21995_6_gram1_left 0 0 0 5 (163333357039776) false = box21995_6_gram2_left := by decide +kernel

private def box21995_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram1_left 0 0 0 5 (163333357039776) true).map Grid.toRows)
private def box21995_6_gram2_right : Option (Grid 12) := box21995_6_gram2_rightRows.map Grid.ofRows
private theorem box21995_6_gram2_right_eq : splitChild? row21995Orientation.signs box21995_6_gram1_left 0 0 0 5 (163333357039776) true = box21995_6_gram2_right := by decide +kernel

private def box21995_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram2_left.bind (run row21995Orientation.signs 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_6_gram3_run0 : Option (Grid 12) := box21995_6_gram3_run0Rows.map Grid.ofRows
private theorem box21995_6_gram3_run0_eq : (box21995_6_gram2_left.bind (run row21995Orientation.signs 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150)) = box21995_6_gram3_run0 := by decide +kernel

private theorem box21995_6_gram3_run : box21995_6_gram2_left.bind (run row21995Orientation.signs 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150) = box21995_6_gram3_run0 :=
  box21995_6_gram3_run0_eq

def box21995_6_gram3 : Tree 12 := .close 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150
private theorem box21995_6_gram3_checked : box21995_6_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram3_run (by decide +kernel)

private def box21995_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram2_right.bind (run row21995Orientation.signs 1 0x3210))).map Grid.toRows)
private def box21995_6_gram4_run0 : Option (Grid 12) := box21995_6_gram4_run0Rows.map Grid.ofRows
private theorem box21995_6_gram4_run0_eq : (box21995_6_gram2_right.bind (run row21995Orientation.signs 1 0x3210)) = box21995_6_gram4_run0 := by decide +kernel

private theorem box21995_6_gram4_run : box21995_6_gram2_right.bind (run row21995Orientation.signs 1 0x3210) = box21995_6_gram4_run0 :=
  box21995_6_gram4_run0_eq

private def box21995_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram4_run0 0 0 1 11 (43352836386111) false).map Grid.toRows)
private def box21995_6_gram4_left : Option (Grid 12) := box21995_6_gram4_leftRows.map Grid.ofRows
private theorem box21995_6_gram4_left_eq : splitChild? row21995Orientation.signs box21995_6_gram4_run0 0 0 1 11 (43352836386111) false = box21995_6_gram4_left := by decide +kernel

private def box21995_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram4_run0 0 0 1 11 (43352836386111) true).map Grid.toRows)
private def box21995_6_gram4_right : Option (Grid 12) := box21995_6_gram4_rightRows.map Grid.ofRows
private theorem box21995_6_gram4_right_eq : splitChild? row21995Orientation.signs box21995_6_gram4_run0 0 0 1 11 (43352836386111) true = box21995_6_gram4_right := by decide +kernel

private def box21995_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram4_left.bind (run row21995Orientation.signs 30 0xa5b1a1b4b4a1a051a1b4b4a1a1b4b4a1a1b4b4a1845184a7a1b4a8b1a5b174b1b4a171baa1b485b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751))).map Grid.toRows)
private def box21995_6_gram5_run0 : Option (Grid 12) := box21995_6_gram5_run0Rows.map Grid.ofRows
private theorem box21995_6_gram5_run0_eq : (box21995_6_gram4_left.bind (run row21995Orientation.signs 30 0xa5b1a1b4b4a1a051a1b4b4a1a1b4b4a1a1b4b4a1845184a7a1b4a8b1a5b174b1b4a171baa1b485b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751)) = box21995_6_gram5_run0 := by decide +kernel

private theorem box21995_6_gram5_run : box21995_6_gram4_left.bind (run row21995Orientation.signs 30 0xa5b1a1b4b4a1a051a1b4b4a1a1b4b4a1a1b4b4a1845184a7a1b4a8b1a5b174b1b4a171baa1b485b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751) = box21995_6_gram5_run0 :=
  box21995_6_gram5_run0_eq

private def box21995_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram5_run0 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box21995_6_gram5_left : Option (Grid 12) := box21995_6_gram5_leftRows.map Grid.ofRows
private theorem box21995_6_gram5_left_eq : splitChild? row21995Orientation.signs box21995_6_gram5_run0 0 0 0 5 (184853645763409) false = box21995_6_gram5_left := by decide +kernel

private def box21995_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram5_run0 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box21995_6_gram5_right : Option (Grid 12) := box21995_6_gram5_rightRows.map Grid.ofRows
private theorem box21995_6_gram5_right_eq : splitChild? row21995Orientation.signs box21995_6_gram5_run0 0 0 0 5 (184853645763409) true = box21995_6_gram5_right := by decide +kernel

private def box21995_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram5_left.bind (run row21995Orientation.signs 28 0x6190916091ba61a4a164916491b061b0b690a690a94061a4a094a064b052b25194a0a690946021303210b2858253b051a051405121505310))).map Grid.toRows)
private def box21995_6_gram6_run0 : Option (Grid 12) := box21995_6_gram6_run0Rows.map Grid.ofRows
private theorem box21995_6_gram6_run0_eq : (box21995_6_gram5_left.bind (run row21995Orientation.signs 28 0x6190916091ba61a4a164916491b061b0b690a690a94061a4a094a064b052b25194a0a690946021303210b2858253b051a051405121505310)) = box21995_6_gram6_run0 := by decide +kernel

private theorem box21995_6_gram6_run : box21995_6_gram5_left.bind (run row21995Orientation.signs 28 0x6190916091ba61a4a164916491b061b0b690a690a94061a4a094a064b052b25194a0a690946021303210b2858253b051a051405121505310) = box21995_6_gram6_run0 :=
  box21995_6_gram6_run0_eq

def box21995_6_gram6 : Tree 12 := .close 28 0x6190916091ba61a4a164916491b061b0b690a690a94061a4a094a064b052b25194a0a690946021303210b2858253b051a051405121505310
private theorem box21995_6_gram6_checked : box21995_6_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram6_run (by decide +kernel)

private def box21995_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram5_right.bind (run row21995Orientation.signs 32 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5b2858253a532a5b174b1b4a154a1a321a6403210a2b5a1b52153a532b251a641a32161b0b6903210b6a9a3b8a2b561a42153b052a0b1b251b051a69021505310))).map Grid.toRows)
private def box21995_6_gram7_run0 : Option (Grid 12) := box21995_6_gram7_run0Rows.map Grid.ofRows
private theorem box21995_6_gram7_run0_eq : (box21995_6_gram5_right.bind (run row21995Orientation.signs 32 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5b2858253a532a5b174b1b4a154a1a321a6403210a2b5a1b52153a532b251a641a32161b0b6903210b6a9a3b8a2b561a42153b052a0b1b251b051a69021505310)) = box21995_6_gram7_run0 := by decide +kernel

private def box21995_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram7_run0.bind (run row21995Orientation.signs 32 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5))).map Grid.toRows)
private def box21995_6_gram7_run32 : Option (Grid 12) := box21995_6_gram7_run32Rows.map Grid.ofRows
private theorem box21995_6_gram7_run32_eq : (box21995_6_gram7_run0.bind (run row21995Orientation.signs 32 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5)) = box21995_6_gram7_run32 := by decide +kernel

private def box21995_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram7_run32.bind (run row21995Orientation.signs 23 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352))).map Grid.toRows)
private def box21995_6_gram7_run64 : Option (Grid 12) := box21995_6_gram7_run64Rows.map Grid.ofRows
private theorem box21995_6_gram7_run64_eq : (box21995_6_gram7_run32.bind (run row21995Orientation.signs 23 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352)) = box21995_6_gram7_run64 := by decide +kernel

private theorem box21995_6_gram7_run : box21995_6_gram5_right.bind (run row21995Orientation.signs 87 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5b2858253a532a5b174b1b4a154a1a321a6403210a2b5a1b52153a532b251a641a32161b0b6903210b6a9a3b8a2b561a42153b052a0b1b251b051a69021505310) = box21995_6_gram7_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5b2858253a532a5b174b1b4a154a1a321a6403210a2b5a1b52153a532b251a641a32161b0b6903210b6a9a3b8a2b561a42153b052a0b1b251b051a69021505310 box21995_6_gram7_run0_eq (run_from_eq row21995Orientation.signs 32 23 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5 box21995_6_gram7_run32_eq (box21995_6_gram7_run64_eq))

def box21995_6_gram7 : Tree 12 := .close 87 0x631063b960b961a4a694b352b06161b094a032a0b690a6909460a350a940b610b0a9a3b8a2b561a4a094a064b352a8b1a5b1b251405194a0a69094603210a1b5a0642153a53254814051a321a690321084a7a2b5a1b52153a532a5b174b1b4a15481b251a051a32184a7a2b5a1b5b2858253a532a5b174b1b4a154a1a321a6403210a2b5a1b52153a532b251a641a32161b0b6903210b6a9a3b8a2b561a42153b052a0b1b251b051a69021505310
private theorem box21995_6_gram7_checked : box21995_6_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram7_run (by decide +kernel)

def box21995_6_gram5 : Tree 12 := .split 30 0xa5b1a1b4b4a1a051a1b4b4a1a1b4b4a1a1b4b4a1845184a7a1b4a8b1a5b174b1b4a171baa1b485b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751 0 5 (184853645763409) box21995_6_gram6 box21995_6_gram7
private theorem box21995_6_gram5_checked : box21995_6_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram5_run box21995_6_gram5_left_eq box21995_6_gram5_right_eq box21995_6_gram6_checked box21995_6_gram7_checked

private theorem box21995_6_gram8_run : box21995_6_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram4_right

private def box21995_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram4_right 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box21995_6_gram8_left : Option (Grid 12) := box21995_6_gram8_leftRows.map Grid.ofRows
private theorem box21995_6_gram8_left_eq : splitChild? row21995Orientation.signs box21995_6_gram4_right 0 0 0 5 (184853645763409) false = box21995_6_gram8_left := by decide +kernel

private def box21995_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram4_right 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box21995_6_gram8_right : Option (Grid 12) := box21995_6_gram8_rightRows.map Grid.ofRows
private theorem box21995_6_gram8_right_eq : splitChild? row21995Orientation.signs box21995_6_gram4_right 0 0 0 5 (184853645763409) true = box21995_6_gram8_right := by decide +kernel

private def box21995_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram8_left.bind (run row21995Orientation.signs 10 0xb751b49071207385715370537032b05121505310))).map Grid.toRows)
private def box21995_6_gram9_run0 : Option (Grid 12) := box21995_6_gram9_run0Rows.map Grid.ofRows
private theorem box21995_6_gram9_run0_eq : (box21995_6_gram8_left.bind (run row21995Orientation.signs 10 0xb751b49071207385715370537032b05121505310)) = box21995_6_gram9_run0 := by decide +kernel

private theorem box21995_6_gram9_run : box21995_6_gram8_left.bind (run row21995Orientation.signs 10 0xb751b49071207385715370537032b05121505310) = box21995_6_gram9_run0 :=
  box21995_6_gram9_run0_eq

private def box21995_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram9_run0 0 0 1 11 (54997200536177) false).map Grid.toRows)
private def box21995_6_gram9_left : Option (Grid 12) := box21995_6_gram9_leftRows.map Grid.ofRows
private theorem box21995_6_gram9_left_eq : splitChild? row21995Orientation.signs box21995_6_gram9_run0 0 0 1 11 (54997200536177) false = box21995_6_gram9_left := by decide +kernel

private def box21995_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram9_run0 0 0 1 11 (54997200536177) true).map Grid.toRows)
private def box21995_6_gram9_right : Option (Grid 12) := box21995_6_gram9_rightRows.map Grid.ofRows
private theorem box21995_6_gram9_right_eq : splitChild? row21995Orientation.signs box21995_6_gram9_run0 0 0 1 11 (54997200536177) true = box21995_6_gram9_right := by decide +kernel

private def box21995_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram9_left.bind (run row21995Orientation.signs 24 0xb06440b1b4818451b051b4a084ba84a7b1a4a8b174b1a0b140b1b4a1a051a541b690b490a1b8a8b7a1b454b1b781b051))).map Grid.toRows)
private def box21995_6_gram10_run0 : Option (Grid 12) := box21995_6_gram10_run0Rows.map Grid.ofRows
private theorem box21995_6_gram10_run0_eq : (box21995_6_gram9_left.bind (run row21995Orientation.signs 24 0xb06440b1b4818451b051b4a084ba84a7b1a4a8b174b1a0b140b1b4a1a051a541b690b490a1b8a8b7a1b454b1b781b051)) = box21995_6_gram10_run0 := by decide +kernel

private theorem box21995_6_gram10_run : box21995_6_gram9_left.bind (run row21995Orientation.signs 24 0xb06440b1b4818451b051b4a084ba84a7b1a4a8b174b1a0b140b1b4a1a051a541b690b490a1b8a8b7a1b454b1b781b051) = box21995_6_gram10_run0 :=
  box21995_6_gram10_run0_eq

def box21995_6_gram10 : Tree 12 := .close 24 0xb06440b1b4818451b051b4a084ba84a7b1a4a8b174b1a0b140b1b4a1a051a541b690b490a1b8a8b7a1b454b1b781b051
private theorem box21995_6_gram10_checked : box21995_6_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram10_run (by decide +kernel)

private def box21995_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram9_right.bind (run row21995Orientation.signs 31 0xb06440b1b48184baa8b184b1b4a18451b4608475a1b474b154b1b4a14051b4909460a1b454b1b4a14051a1b8a8b7a1b454b1b781b690b490b4607153b051))).map Grid.toRows)
private def box21995_6_gram11_run0 : Option (Grid 12) := box21995_6_gram11_run0Rows.map Grid.ofRows
private theorem box21995_6_gram11_run0_eq : (box21995_6_gram9_right.bind (run row21995Orientation.signs 31 0xb06440b1b48184baa8b184b1b4a18451b4608475a1b474b154b1b4a14051b4909460a1b454b1b4a14051a1b8a8b7a1b454b1b781b690b490b4607153b051)) = box21995_6_gram11_run0 := by decide +kernel

private theorem box21995_6_gram11_run : box21995_6_gram9_right.bind (run row21995Orientation.signs 31 0xb06440b1b48184baa8b184b1b4a18451b4608475a1b474b154b1b4a14051b4909460a1b454b1b4a14051a1b8a8b7a1b454b1b781b690b490b4607153b051) = box21995_6_gram11_run0 :=
  box21995_6_gram11_run0_eq

def box21995_6_gram11 : Tree 12 := .close 31 0xb06440b1b48184baa8b184b1b4a18451b4608475a1b474b154b1b4a14051b4909460a1b454b1b4a14051a1b8a8b7a1b454b1b781b690b490b4607153b051
private theorem box21995_6_gram11_checked : box21995_6_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram11_run (by decide +kernel)

def box21995_6_gram9 : Tree 12 := .split 10 0xb751b49071207385715370537032b05121505310 1 11 (54997200536177) box21995_6_gram10 box21995_6_gram11
private theorem box21995_6_gram9_checked : box21995_6_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram9_run box21995_6_gram9_left_eq box21995_6_gram9_right_eq box21995_6_gram10_checked box21995_6_gram11_checked

private theorem box21995_6_gram12_run : box21995_6_gram8_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram8_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram8_right

private def box21995_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram8_right 0 0 1 11 (54997200536177) false).map Grid.toRows)
private def box21995_6_gram12_left : Option (Grid 12) := box21995_6_gram12_leftRows.map Grid.ofRows
private theorem box21995_6_gram12_left_eq : splitChild? row21995Orientation.signs box21995_6_gram8_right 0 0 1 11 (54997200536177) false = box21995_6_gram12_left := by decide +kernel

private def box21995_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram8_right 0 0 1 11 (54997200536177) true).map Grid.toRows)
private def box21995_6_gram12_right : Option (Grid 12) := box21995_6_gram12_rightRows.map Grid.ofRows
private theorem box21995_6_gram12_right_eq : splitChild? row21995Orientation.signs box21995_6_gram8_right 0 0 1 11 (54997200536177) true = box21995_6_gram12_right := by decide +kernel

private def box21995_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram12_left.bind (run row21995Orientation.signs 32 0xb094b06440b1b4818451b4a094a0946084ba54b1a0b140b1b4a1a051b460a1b8a1b4a8b140b1b4a1a1b8a8b7a1b4b4a1b781b690b490a1b8a8b7a1b571b5b781b751b051))).map Grid.toRows)
private def box21995_6_gram13_run0 : Option (Grid 12) := box21995_6_gram13_run0Rows.map Grid.ofRows
private theorem box21995_6_gram13_run0_eq : (box21995_6_gram12_left.bind (run row21995Orientation.signs 32 0xb094b06440b1b4818451b4a094a0946084ba54b1a0b140b1b4a1a051b460a1b8a1b4a8b140b1b4a1a1b8a8b7a1b4b4a1b781b690b490a1b8a8b7a1b571b5b781b751b051)) = box21995_6_gram13_run0 := by decide +kernel

private def box21995_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram13_run0.bind (run row21995Orientation.signs 2 0xb094b064))).map Grid.toRows)
private def box21995_6_gram13_run32 : Option (Grid 12) := box21995_6_gram13_run32Rows.map Grid.ofRows
private theorem box21995_6_gram13_run32_eq : (box21995_6_gram13_run0.bind (run row21995Orientation.signs 2 0xb094b064)) = box21995_6_gram13_run32 := by decide +kernel

private theorem box21995_6_gram13_run : box21995_6_gram12_left.bind (run row21995Orientation.signs 34 0xb094b06440b1b4818451b4a094a0946084ba54b1a0b140b1b4a1a051b460a1b8a1b4a8b140b1b4a1a1b8a8b7a1b4b4a1b781b690b490a1b8a8b7a1b571b5b781b751b051) = box21995_6_gram13_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xb094b06440b1b4818451b4a094a0946084ba54b1a0b140b1b4a1a051b460a1b8a1b4a8b140b1b4a1a1b8a8b7a1b4b4a1b781b690b490a1b8a8b7a1b571b5b781b751b051 box21995_6_gram13_run0_eq (box21995_6_gram13_run32_eq)

def box21995_6_gram13 : Tree 12 := .close 34 0xb094b06440b1b4818451b4a094a0946084ba54b1a0b140b1b4a1a051b460a1b8a1b4a8b140b1b4a1a1b8a8b7a1b4b4a1b781b690b490a1b8a8b7a1b571b5b781b751b051
private theorem box21995_6_gram13_checked : box21995_6_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram13_run (by decide +kernel)

private def box21995_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram12_right.bind (run row21995Orientation.signs 3 0xb690b310b051))).map Grid.toRows)
private def box21995_6_gram14_run0 : Option (Grid 12) := box21995_6_gram14_run0Rows.map Grid.ofRows
private theorem box21995_6_gram14_run0_eq : (box21995_6_gram12_right.bind (run row21995Orientation.signs 3 0xb690b310b051)) = box21995_6_gram14_run0 := by decide +kernel

private theorem box21995_6_gram14_run : box21995_6_gram12_right.bind (run row21995Orientation.signs 3 0xb690b310b051) = box21995_6_gram14_run0 :=
  box21995_6_gram14_run0_eq

private def box21995_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram14_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram14_left : Option (Grid 12) := box21995_6_gram14_leftRows.map Grid.ofRows
private theorem box21995_6_gram14_left_eq : splitChild? row21995Orientation.signs box21995_6_gram14_run0 0 0 0 5 (195613790125226) false = box21995_6_gram14_left := by decide +kernel

private def box21995_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram14_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram14_right : Option (Grid 12) := box21995_6_gram14_rightRows.map Grid.ofRows
private theorem box21995_6_gram14_right_eq : splitChild? row21995Orientation.signs box21995_6_gram14_run0 0 0 0 5 (195613790125226) true = box21995_6_gram14_right := by decide +kernel

private def box21995_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram14_left.bind (run row21995Orientation.signs 25 0xb4818451b4a0b46084baa8b154b140b1b4a1a1b8a164a6b0b460a8b2a0b161b0b690a1b88253a8b2a0b2b251b05121505310))).map Grid.toRows)
private def box21995_6_gram15_run0 : Option (Grid 12) := box21995_6_gram15_run0Rows.map Grid.ofRows
private theorem box21995_6_gram15_run0_eq : (box21995_6_gram14_left.bind (run row21995Orientation.signs 25 0xb4818451b4a0b46084baa8b154b140b1b4a1a1b8a164a6b0b460a8b2a0b161b0b690a1b88253a8b2a0b2b251b05121505310)) = box21995_6_gram15_run0 := by decide +kernel

private theorem box21995_6_gram15_run : box21995_6_gram14_left.bind (run row21995Orientation.signs 25 0xb4818451b4a0b46084baa8b154b140b1b4a1a1b8a164a6b0b460a8b2a0b161b0b690a1b88253a8b2a0b2b251b05121505310) = box21995_6_gram15_run0 :=
  box21995_6_gram15_run0_eq

def box21995_6_gram15 : Tree 12 := .close 25 0xb4818451b4a0b46084baa8b154b140b1b4a1a1b8a164a6b0b460a8b2a0b161b0b690a1b88253a8b2a0b2b251b05121505310
private theorem box21995_6_gram15_checked : box21995_6_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram15_run (by decide +kernel)

private def box21995_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram14_right.bind (run row21995Orientation.signs 32 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1b4a1b251a051a1b8a1b42153a8b2a532a5b154b1a2b1b4a1b2513210a1b8a1b42153a8b2a3b2b251b690b46084103210825321538053b351b051325021505310))).map Grid.toRows)
private def box21995_6_gram16_run0 : Option (Grid 12) := box21995_6_gram16_run0Rows.map Grid.ofRows
private theorem box21995_6_gram16_run0_eq : (box21995_6_gram14_right.bind (run row21995Orientation.signs 32 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1b4a1b251a051a1b8a1b42153a8b2a532a5b154b1a2b1b4a1b2513210a1b8a1b42153a8b2a3b2b251b690b46084103210825321538053b351b051325021505310)) = box21995_6_gram16_run0 := by decide +kernel

private def box21995_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram16_run0.bind (run row21995Orientation.signs 32 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1))).map Grid.toRows)
private def box21995_6_gram16_run32 : Option (Grid 12) := box21995_6_gram16_run32Rows.map Grid.ofRows
private theorem box21995_6_gram16_run32_eq : (box21995_6_gram16_run0.bind (run row21995Orientation.signs 32 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1)) = box21995_6_gram16_run32 := by decide +kernel

private def box21995_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram16_run32.bind (run row21995Orientation.signs 6 0xa064a043a0b140b1b4818451))).map Grid.toRows)
private def box21995_6_gram16_run64 : Option (Grid 12) := box21995_6_gram16_run64Rows.map Grid.ofRows
private theorem box21995_6_gram16_run64_eq : (box21995_6_gram16_run32.bind (run row21995Orientation.signs 6 0xa064a043a0b140b1b4818451)) = box21995_6_gram16_run64 := by decide +kernel

private theorem box21995_6_gram16_run : box21995_6_gram14_right.bind (run row21995Orientation.signs 70 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1b4a1b251a051a1b8a1b42153a8b2a532a5b154b1a2b1b4a1b2513210a1b8a1b42153a8b2a3b2b251b690b46084103210825321538053b351b051325021505310) = box21995_6_gram16_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1b4a1b251a051a1b8a1b42153a8b2a532a5b154b1a2b1b4a1b2513210a1b8a1b42153a8b2a3b2b251b690b46084103210825321538053b351b051325021505310 box21995_6_gram16_run0_eq (run_from_eq row21995Orientation.signs 32 6 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1 box21995_6_gram16_run32_eq (box21995_6_gram16_run64_eq))

def box21995_6_gram16 : Tree 12 := .close 70 0xa064a043a0b140b1b48184514351b051a3b0b4a043a0a690b460a35084baa3b8a1b84385b1a4a0948493a8b1a5b154b1a0b140b1435143b0b4a0b4609460984084baa1b8a1b4a8b2a0b140b1b4a1b251a051a1b8a1b42153a8b2a532a5b154b1a2b1b4a1b2513210a1b8a1b42153a8b2a3b2b251b690b46084103210825321538053b351b051325021505310
private theorem box21995_6_gram16_checked : box21995_6_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram16_run (by decide +kernel)

def box21995_6_gram14 : Tree 12 := .split 3 0xb690b310b051 0 5 (195613790125226) box21995_6_gram15 box21995_6_gram16
private theorem box21995_6_gram14_checked : box21995_6_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram14_run box21995_6_gram14_left_eq box21995_6_gram14_right_eq box21995_6_gram15_checked box21995_6_gram16_checked

def box21995_6_gram12 : Tree 12 := .split 0 0x0 1 11 (54997200536177) box21995_6_gram13 box21995_6_gram14
private theorem box21995_6_gram12_checked : box21995_6_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram12_run box21995_6_gram12_left_eq box21995_6_gram12_right_eq box21995_6_gram13_checked box21995_6_gram14_checked

def box21995_6_gram8 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box21995_6_gram9 box21995_6_gram12
private theorem box21995_6_gram8_checked : box21995_6_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram8_run box21995_6_gram8_left_eq box21995_6_gram8_right_eq box21995_6_gram9_checked box21995_6_gram12_checked

def box21995_6_gram4 : Tree 12 := .split 1 0x3210 1 11 (43352836386111) box21995_6_gram5 box21995_6_gram8
private theorem box21995_6_gram4_checked : box21995_6_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram4_run box21995_6_gram4_left_eq box21995_6_gram4_right_eq box21995_6_gram5_checked box21995_6_gram8_checked

def box21995_6_gram2 : Tree 12 := .split 0 0x0 0 5 (163333357039776) box21995_6_gram3 box21995_6_gram4
theorem box21995_6_gram2_checked : box21995_6_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram2_run box21995_6_gram2_left_eq box21995_6_gram2_right_eq box21995_6_gram3_checked box21995_6_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

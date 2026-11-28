module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram0_left.bind (run row27919Orientation.signs 18 0x321050212130321097b8b481b7512130321021b5b175b28771b5985385b2b78182713271))).map Grid.toRows)
private def box27919_8_gram1_run0 : Option (Grid 12) := box27919_8_gram1_run0Rows.map Grid.ofRows
private theorem box27919_8_gram1_run0_eq : (box27919_8_gram0_left.bind (run row27919Orientation.signs 18 0x321050212130321097b8b481b7512130321021b5b175b28771b5985385b2b78182713271)) = box27919_8_gram1_run0 := by decide +kernel

private theorem box27919_8_gram1_run : box27919_8_gram0_left.bind (run row27919Orientation.signs 18 0x321050212130321097b8b481b7512130321021b5b175b28771b5985385b2b78182713271) = box27919_8_gram1_run0 :=
  box27919_8_gram1_run0_eq

private def box27919_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram1_run0 0 0 3 7 (81307731283696) false).map Grid.toRows)
private def box27919_8_gram1_left : Option (Grid 12) := box27919_8_gram1_leftRows.map Grid.ofRows
private theorem box27919_8_gram1_left_eq : splitChild? row27919Orientation.signs box27919_8_gram1_run0 0 0 3 7 (81307731283696) false = box27919_8_gram1_left := by decide +kernel

private def box27919_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram1_run0 0 0 3 7 (81307731283696) true).map Grid.toRows)
private def box27919_8_gram1_right : Option (Grid 12) := box27919_8_gram1_rightRows.map Grid.ofRows
private theorem box27919_8_gram1_right_eq : splitChild? row27919Orientation.signs box27919_8_gram1_run0 0 0 3 7 (81307731283696) true = box27919_8_gram1_right := by decide +kernel

private theorem box27919_8_gram2_run : box27919_8_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram1_left

private def box27919_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram1_left 0 0 1 7 (-144540103871917) false).map Grid.toRows)
private def box27919_8_gram2_left : Option (Grid 12) := box27919_8_gram2_leftRows.map Grid.ofRows
private theorem box27919_8_gram2_left_eq : splitChild? row27919Orientation.signs box27919_8_gram1_left 0 0 1 7 (-144540103871917) false = box27919_8_gram2_left := by decide +kernel

private def box27919_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram1_left 0 0 1 7 (-144540103871917) true).map Grid.toRows)
private def box27919_8_gram2_right : Option (Grid 12) := box27919_8_gram2_rightRows.map Grid.ofRows
private theorem box27919_8_gram2_right_eq : splitChild? row27919Orientation.signs box27919_8_gram1_left 0 0 1 7 (-144540103871917) true = box27919_8_gram2_right := by decide +kernel

private def box27919_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram2_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_8_gram3_run0 : Option (Grid 12) := box27919_8_gram3_run0Rows.map Grid.ofRows
private theorem box27919_8_gram3_run0_eq : (box27919_8_gram2_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_8_gram3_run0 := by decide +kernel

private theorem box27919_8_gram3_run : box27919_8_gram2_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_8_gram3_run0 :=
  box27919_8_gram3_run0_eq

def box27919_8_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27919_8_gram3_checked : box27919_8_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram3_run (by decide +kernel)

private def box27919_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram2_right.bind (run row27919Orientation.signs 3 0x945043505471))).map Grid.toRows)
private def box27919_8_gram4_run0 : Option (Grid 12) := box27919_8_gram4_run0Rows.map Grid.ofRows
private theorem box27919_8_gram4_run0_eq : (box27919_8_gram2_right.bind (run row27919Orientation.signs 3 0x945043505471)) = box27919_8_gram4_run0 := by decide +kernel

private theorem box27919_8_gram4_run : box27919_8_gram2_right.bind (run row27919Orientation.signs 3 0x945043505471) = box27919_8_gram4_run0 :=
  box27919_8_gram4_run0_eq

private def box27919_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram4_run0 0 0 3 7 (51769382840894) false).map Grid.toRows)
private def box27919_8_gram4_left : Option (Grid 12) := box27919_8_gram4_leftRows.map Grid.ofRows
private theorem box27919_8_gram4_left_eq : splitChild? row27919Orientation.signs box27919_8_gram4_run0 0 0 3 7 (51769382840894) false = box27919_8_gram4_left := by decide +kernel

private def box27919_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram4_run0 0 0 3 7 (51769382840894) true).map Grid.toRows)
private def box27919_8_gram4_right : Option (Grid 12) := box27919_8_gram4_rightRows.map Grid.ofRows
private theorem box27919_8_gram4_right_eq : splitChild? row27919Orientation.signs box27919_8_gram4_run0 0 0 3 7 (51769382840894) true = box27919_8_gram4_right := by decide +kernel

private theorem box27919_8_gram5_run : box27919_8_gram4_left.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram4_left :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram4_left

private def box27919_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram4_left 0 0 1 7 (-129606012110709) false).map Grid.toRows)
private def box27919_8_gram5_left : Option (Grid 12) := box27919_8_gram5_leftRows.map Grid.ofRows
private theorem box27919_8_gram5_left_eq : splitChild? row27919Orientation.signs box27919_8_gram4_left 0 0 1 7 (-129606012110709) false = box27919_8_gram5_left := by decide +kernel

private def box27919_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram4_left 0 0 1 7 (-129606012110709) true).map Grid.toRows)
private def box27919_8_gram5_right : Option (Grid 12) := box27919_8_gram5_rightRows.map Grid.ofRows
private theorem box27919_8_gram5_right_eq : splitChild? row27919Orientation.signs box27919_8_gram4_left 0 0 1 7 (-129606012110709) true = box27919_8_gram5_right := by decide +kernel

private def box27919_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram5_left.bind (run row27919Orientation.signs 32 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b985b7b2875287968565b26382b35282b152b1b751b4514251b0514051854150414031b3215021435021303210b28721b5b17585b2b78154714371827132717031))).map Grid.toRows)
private def box27919_8_gram6_run0 : Option (Grid 12) := box27919_8_gram6_run0Rows.map Grid.ofRows
private theorem box27919_8_gram6_run0_eq : (box27919_8_gram5_left.bind (run row27919Orientation.signs 32 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b985b7b2875287968565b26382b35282b152b1b751b4514251b0514051854150414031b3215021435021303210b28721b5b17585b2b78154714371827132717031)) = box27919_8_gram6_run0 := by decide +kernel

private def box27919_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram6_run0.bind (run row27919Orientation.signs 32 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b9))).map Grid.toRows)
private def box27919_8_gram6_run32 : Option (Grid 12) := box27919_8_gram6_run32Rows.map Grid.ofRows
private theorem box27919_8_gram6_run32_eq : (box27919_8_gram6_run0.bind (run row27919Orientation.signs 32 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b9)) = box27919_8_gram6_run32 := by decide +kernel

private def box27919_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram6_run32.bind (run row27919Orientation.signs 32 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b073))).map Grid.toRows)
private def box27919_8_gram6_run64 : Option (Grid 12) := box27919_8_gram6_run64Rows.map Grid.ofRows
private theorem box27919_8_gram6_run64_eq : (box27919_8_gram6_run32.bind (run row27919Orientation.signs 32 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b073)) = box27919_8_gram6_run64 := by decide +kernel

private def box27919_8_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram6_run64.bind (run row27919Orientation.signs 4 0x5396639596a46584))).map Grid.toRows)
private def box27919_8_gram6_run96 : Option (Grid 12) := box27919_8_gram6_run96Rows.map Grid.ofRows
private theorem box27919_8_gram6_run96_eq : (box27919_8_gram6_run64.bind (run row27919Orientation.signs 4 0x5396639596a46584)) = box27919_8_gram6_run96 := by decide +kernel

private theorem box27919_8_gram6_run : box27919_8_gram5_left.bind (run row27919Orientation.signs 100 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b985b7b2875287968565b26382b35282b152b1b751b4514251b0514051854150414031b3215021435021303210b28721b5b17585b2b78154714371827132717031) = box27919_8_gram6_run96 :=
  run_from_eq row27919Orientation.signs 32 68 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b985b7b2875287968565b26382b35282b152b1b751b4514251b0514051854150414031b3215021435021303210b28721b5b17585b2b78154714371827132717031 box27919_8_gram6_run0_eq (run_from_eq row27919Orientation.signs 32 36 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b9 box27919_8_gram6_run32_eq (run_from_eq row27919Orientation.signs 32 4 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b073 box27919_8_gram6_run64_eq (box27919_8_gram6_run96_eq)))

def box27919_8_gram6 : Tree 12 := .close 100 0x5396639596a46584965395b294526452653242b1532121306320321063b932b964a9528792b694a682b596a460739652b3527632653294b02130321063b964a9528782b56485b0739253905395b265b260b296524031b3215321502194b0435021303210528792b682b5b07396539253905365b2b3526352504140315321502143502130321063b985b7b2875287968565b26382b35282b152b1b751b4514251b0514051854150414031b3215021435021303210b28721b5b17585b2b78154714371827132717031
private theorem box27919_8_gram6_checked : box27919_8_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram6_run (by decide +kernel)

private def box27919_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram5_right.bind (run row27919Orientation.signs 7 0x7681b35261525273534154714371))).map Grid.toRows)
private def box27919_8_gram7_run0 : Option (Grid 12) := box27919_8_gram7_run0Rows.map Grid.ofRows
private theorem box27919_8_gram7_run0_eq : (box27919_8_gram5_right.bind (run row27919Orientation.signs 7 0x7681b35261525273534154714371)) = box27919_8_gram7_run0 := by decide +kernel

private theorem box27919_8_gram7_run : box27919_8_gram5_right.bind (run row27919Orientation.signs 7 0x7681b35261525273534154714371) = box27919_8_gram7_run0 :=
  box27919_8_gram7_run0_eq

private def box27919_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram7_run0 0 0 3 7 (37000208619493) false).map Grid.toRows)
private def box27919_8_gram7_left : Option (Grid 12) := box27919_8_gram7_leftRows.map Grid.ofRows
private theorem box27919_8_gram7_left_eq : splitChild? row27919Orientation.signs box27919_8_gram7_run0 0 0 3 7 (37000208619493) false = box27919_8_gram7_left := by decide +kernel

private def box27919_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram7_run0 0 0 3 7 (37000208619493) true).map Grid.toRows)
private def box27919_8_gram7_right : Option (Grid 12) := box27919_8_gram7_rightRows.map Grid.ofRows
private theorem box27919_8_gram7_right_eq : splitChild? row27919Orientation.signs box27919_8_gram7_run0 0 0 3 7 (37000208619493) true = box27919_8_gram7_right := by decide +kernel

private def box27919_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram7_left.bind (run row27919Orientation.signs 32 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a17476835273917390739753965365b2b352a791534163b96387b3754375a19476835273917397539653945365b2b352534163b996b76387b3755273975343717031))).map Grid.toRows)
private def box27919_8_gram8_run0 : Option (Grid 12) := box27919_8_gram8_run0Rows.map Grid.ofRows
private theorem box27919_8_gram8_run0_eq : (box27919_8_gram7_left.bind (run row27919Orientation.signs 32 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a17476835273917390739753965365b2b352a791534163b96387b3754375a19476835273917397539653945365b2b352534163b996b76387b3755273975343717031)) = box27919_8_gram8_run0 := by decide +kernel

private def box27919_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram8_run0.bind (run row27919Orientation.signs 32 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a174))).map Grid.toRows)
private def box27919_8_gram8_run32 : Option (Grid 12) := box27919_8_gram8_run32Rows.map Grid.ofRows
private theorem box27919_8_gram8_run32_eq : (box27919_8_gram8_run0.bind (run row27919Orientation.signs 32 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a174)) = box27919_8_gram8_run32 := by decide +kernel

private def box27919_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram8_run32.bind (run row27919Orientation.signs 32 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a763975396539253))).map Grid.toRows)
private def box27919_8_gram8_run64 : Option (Grid 12) := box27919_8_gram8_run64Rows.map Grid.ofRows
private theorem box27919_8_gram8_run64_eq : (box27919_8_gram8_run32.bind (run row27919Orientation.signs 32 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a763975396539253)) = box27919_8_gram8_run64 := by decide +kernel

private def box27919_8_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram8_run64.bind (run row27919Orientation.signs 13 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b9))).map Grid.toRows)
private def box27919_8_gram8_run96 : Option (Grid 12) := box27919_8_gram8_run96Rows.map Grid.ofRows
private theorem box27919_8_gram8_run96_eq : (box27919_8_gram8_run64.bind (run row27919Orientation.signs 13 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b9)) = box27919_8_gram8_run96 := by decide +kernel

private theorem box27919_8_gram8_run : box27919_8_gram7_left.bind (run row27919Orientation.signs 109 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a17476835273917390739753965365b2b352a791534163b96387b3754375a19476835273917397539653945365b2b352534163b996b76387b3755273975343717031) = box27919_8_gram8_run96 :=
  run_from_eq row27919Orientation.signs 32 77 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a17476835273917390739753965365b2b352a791534163b96387b3754375a19476835273917397539653945365b2b352534163b996b76387b3755273975343717031 box27919_8_gram8_run0_eq (run_from_eq row27919Orientation.signs 32 45 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a174 box27919_8_gram8_run32_eq (run_from_eq row27919Orientation.signs 32 13 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a763975396539253 box27919_8_gram8_run64_eq (box27919_8_gram8_run96_eq)))

def box27919_8_gram8 : Tree 12 := .close 109 0x50a450a3a573a56365b2a0625341a231a031a7402130a31063b960a96387b2a632a5a395a295b3754375a574a17476839673a763a0625341a031ba21a740974063b96387a395a295a574a174768390736073a76397539653925365b2a062b352a0314031974063b9638792a6a395b3754375a57476835273607396539453a25365b2b352a7915341403163b96387a395b3754375a394a574a17476835273917390739753965365b2b352a791534163b96387b3754375a19476835273917397539653945365b2b352534163b996b76387b3755273975343717031
private theorem box27919_8_gram8_checked : box27919_8_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram8_run (by decide +kernel)

private def box27919_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram7_right.bind (run row27919Orientation.signs 13 0x3210605250212130321021303210527321735073975332717031))).map Grid.toRows)
private def box27919_8_gram9_run0 : Option (Grid 12) := box27919_8_gram9_run0Rows.map Grid.ofRows
private theorem box27919_8_gram9_run0_eq : (box27919_8_gram7_right.bind (run row27919Orientation.signs 13 0x3210605250212130321021303210527321735073975332717031)) = box27919_8_gram9_run0 := by decide +kernel

private theorem box27919_8_gram9_run : box27919_8_gram7_right.bind (run row27919Orientation.signs 13 0x3210605250212130321021303210527321735073975332717031) = box27919_8_gram9_run0 :=
  box27919_8_gram9_run0_eq

private def box27919_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram9_run0 0 0 1 7 (-122138966230105) false).map Grid.toRows)
private def box27919_8_gram9_left : Option (Grid 12) := box27919_8_gram9_leftRows.map Grid.ofRows
private theorem box27919_8_gram9_left_eq : splitChild? row27919Orientation.signs box27919_8_gram9_run0 0 0 1 7 (-122138966230105) false = box27919_8_gram9_left := by decide +kernel

private def box27919_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram9_run0 0 0 1 7 (-122138966230105) true).map Grid.toRows)
private def box27919_8_gram9_right : Option (Grid 12) := box27919_8_gram9_rightRows.map Grid.ofRows
private theorem box27919_8_gram9_right_eq : splitChild? row27919Orientation.signs box27919_8_gram9_run0 0 0 1 7 (-122138966230105) true = box27919_8_gram9_right := by decide +kernel

private def box27919_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram9_left.bind (run row27919Orientation.signs 32 0xa274a754a763a56365b2a5626352a7427632b28142512130321063b95287a395a295b3758175857396539253a54365b2b352a541854153412130632063b996b7b287b375a39482735273945385b2b352b7815471437182713271))).map Grid.toRows)
private def box27919_8_gram10_run0 : Option (Grid 12) := box27919_8_gram10_run0Rows.map Grid.ofRows
private theorem box27919_8_gram10_run0_eq : (box27919_8_gram9_left.bind (run row27919Orientation.signs 32 0xa274a754a763a56365b2a5626352a7427632b28142512130321063b95287a395a295b3758175857396539253a54365b2b352a541854153412130632063b996b7b287b375a39482735273945385b2b352b7815471437182713271)) = box27919_8_gram10_run0 := by decide +kernel

private def box27919_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram10_run0.bind (run row27919Orientation.signs 13 0xa274a754a763a56365b2a5626352a7427632b281425121303210))).map Grid.toRows)
private def box27919_8_gram10_run32 : Option (Grid 12) := box27919_8_gram10_run32Rows.map Grid.ofRows
private theorem box27919_8_gram10_run32_eq : (box27919_8_gram10_run0.bind (run row27919Orientation.signs 13 0xa274a754a763a56365b2a5626352a7427632b281425121303210)) = box27919_8_gram10_run32 := by decide +kernel

private theorem box27919_8_gram10_run : box27919_8_gram9_left.bind (run row27919Orientation.signs 45 0xa274a754a763a56365b2a5626352a7427632b28142512130321063b95287a395a295b3758175857396539253a54365b2b352a541854153412130632063b996b7b287b375a39482735273945385b2b352b7815471437182713271) = box27919_8_gram10_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0xa274a754a763a56365b2a5626352a7427632b28142512130321063b95287a395a295b3758175857396539253a54365b2b352a541854153412130632063b996b7b287b375a39482735273945385b2b352b7815471437182713271 box27919_8_gram10_run0_eq (box27919_8_gram10_run32_eq)

def box27919_8_gram10 : Tree 12 := .close 45 0xa274a754a763a56365b2a5626352a7427632b28142512130321063b95287a395a295b3758175857396539253a54365b2b352a541854153412130632063b996b7b287b375a39482735273945385b2b352b7815471437182713271
private theorem box27919_8_gram10_checked : box27919_8_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram10_run (by decide +kernel)

private def box27919_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram9_right.bind (run row27919Orientation.signs 32 0x30a5a39550a4a574a074a754a793a593a062a3526052a590a74065a39073a253a053a543a0626052a0319740632063b996b7a395a295b375a17452739073507397539253a5436052a541534150414031a3949453547143717031))).map Grid.toRows)
private def box27919_8_gram11_run0 : Option (Grid 12) := box27919_8_gram11_run0Rows.map Grid.ofRows
private theorem box27919_8_gram11_run0_eq : (box27919_8_gram9_right.bind (run row27919Orientation.signs 32 0x30a5a39550a4a574a074a754a793a593a062a3526052a590a74065a39073a253a053a543a0626052a0319740632063b996b7a395a295b375a17452739073507397539253a5436052a541534150414031a3949453547143717031)) = box27919_8_gram11_run0 := by decide +kernel

private def box27919_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram11_run0.bind (run row27919Orientation.signs 13 0x30a5a39550a4a574a074a754a793a593a062a3526052a590a740))).map Grid.toRows)
private def box27919_8_gram11_run32 : Option (Grid 12) := box27919_8_gram11_run32Rows.map Grid.ofRows
private theorem box27919_8_gram11_run32_eq : (box27919_8_gram11_run0.bind (run row27919Orientation.signs 13 0x30a5a39550a4a574a074a754a793a593a062a3526052a590a740)) = box27919_8_gram11_run32 := by decide +kernel

private theorem box27919_8_gram11_run : box27919_8_gram9_right.bind (run row27919Orientation.signs 45 0x30a5a39550a4a574a074a754a793a593a062a3526052a590a74065a39073a253a053a543a0626052a0319740632063b996b7a395a295b375a17452739073507397539253a5436052a541534150414031a3949453547143717031) = box27919_8_gram11_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x30a5a39550a4a574a074a754a793a593a062a3526052a590a74065a39073a253a053a543a0626052a0319740632063b996b7a395a295b375a17452739073507397539253a5436052a541534150414031a3949453547143717031 box27919_8_gram11_run0_eq (box27919_8_gram11_run32_eq)

def box27919_8_gram11 : Tree 12 := .close 45 0x30a5a39550a4a574a074a754a793a593a062a3526052a590a74065a39073a253a053a543a0626052a0319740632063b996b7a395a295b375a17452739073507397539253a5436052a541534150414031a3949453547143717031
private theorem box27919_8_gram11_checked : box27919_8_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram11_run (by decide +kernel)

def box27919_8_gram9 : Tree 12 := .split 13 0x3210605250212130321021303210527321735073975332717031 1 7 (-122138966230105) box27919_8_gram10 box27919_8_gram11
private theorem box27919_8_gram9_checked : box27919_8_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram9_run box27919_8_gram9_left_eq box27919_8_gram9_right_eq box27919_8_gram10_checked box27919_8_gram11_checked

def box27919_8_gram7 : Tree 12 := .split 7 0x7681b35261525273534154714371 3 7 (37000208619493) box27919_8_gram8 box27919_8_gram9
private theorem box27919_8_gram7_checked : box27919_8_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram7_run box27919_8_gram7_left_eq box27919_8_gram7_right_eq box27919_8_gram8_checked box27919_8_gram9_checked

def box27919_8_gram5 : Tree 12 := .split 0 0x0 1 7 (-129606012110709) box27919_8_gram6 box27919_8_gram7
private theorem box27919_8_gram5_checked : box27919_8_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram5_run box27919_8_gram5_left_eq box27919_8_gram5_right_eq box27919_8_gram6_checked box27919_8_gram7_checked

private def box27919_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram4_right.bind (run row27919Orientation.signs 11 0x52875021213032102130321021303210827321303271))).map Grid.toRows)
private def box27919_8_gram12_run0 : Option (Grid 12) := box27919_8_gram12_run0Rows.map Grid.ofRows
private theorem box27919_8_gram12_run0_eq : (box27919_8_gram4_right.bind (run row27919Orientation.signs 11 0x52875021213032102130321021303210827321303271)) = box27919_8_gram12_run0 := by decide +kernel

private theorem box27919_8_gram12_run : box27919_8_gram4_right.bind (run row27919Orientation.signs 11 0x52875021213032102130321021303210827321303271) = box27919_8_gram12_run0 :=
  box27919_8_gram12_run0_eq

private def box27919_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram12_run0 0 0 3 7 (66104302157990) false).map Grid.toRows)
private def box27919_8_gram12_left : Option (Grid 12) := box27919_8_gram12_leftRows.map Grid.ofRows
private theorem box27919_8_gram12_left_eq : splitChild? row27919Orientation.signs box27919_8_gram12_run0 0 0 3 7 (66104302157990) false = box27919_8_gram12_left := by decide +kernel

private def box27919_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram12_run0 0 0 3 7 (66104302157990) true).map Grid.toRows)
private def box27919_8_gram12_right : Option (Grid 12) := box27919_8_gram12_rightRows.map Grid.ofRows
private theorem box27919_8_gram12_right_eq : splitChild? row27919Orientation.signs box27919_8_gram12_run0 0 0 3 7 (66104302157990) true = box27919_8_gram12_right := by decide +kernel

private def box27919_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram12_left.bind (run row27919Orientation.signs 30 0x965365b27652b281532163b95287968385739853b35263528541b3215321632052878175857365b26052b28185415321528781758573827385415321))).map Grid.toRows)
private def box27919_8_gram13_run0 : Option (Grid 12) := box27919_8_gram13_run0Rows.map Grid.ofRows
private theorem box27919_8_gram13_run0_eq : (box27919_8_gram12_left.bind (run row27919Orientation.signs 30 0x965365b27652b281532163b95287968385739853b35263528541b3215321632052878175857365b26052b28185415321528781758573827385415321)) = box27919_8_gram13_run0 := by decide +kernel

private theorem box27919_8_gram13_run : box27919_8_gram12_left.bind (run row27919Orientation.signs 30 0x965365b27652b281532163b95287968385739853b35263528541b3215321632052878175857365b26052b28185415321528781758573827385415321) = box27919_8_gram13_run0 :=
  box27919_8_gram13_run0_eq

private def box27919_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram13_run0 0 0 1 7 (-128948544338791) false).map Grid.toRows)
private def box27919_8_gram13_left : Option (Grid 12) := box27919_8_gram13_leftRows.map Grid.ofRows
private theorem box27919_8_gram13_left_eq : splitChild? row27919Orientation.signs box27919_8_gram13_run0 0 0 1 7 (-128948544338791) false = box27919_8_gram13_left := by decide +kernel

private def box27919_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram13_run0 0 0 1 7 (-128948544338791) true).map Grid.toRows)
private def box27919_8_gram13_right : Option (Grid 12) := box27919_8_gram13_rightRows.map Grid.ofRows
private theorem box27919_8_gram13_right_eq : splitChild? row27919Orientation.signs box27919_8_gram13_run0 0 0 1 7 (-128948544338791) true = box27919_8_gram13_right := by decide +kernel

private def box27919_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram13_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_8_gram14_run0 : Option (Grid 12) := box27919_8_gram14_run0Rows.map Grid.ofRows
private theorem box27919_8_gram14_run0_eq : (box27919_8_gram13_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_8_gram14_run0 := by decide +kernel

private theorem box27919_8_gram14_run : box27919_8_gram13_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_8_gram14_run0 :=
  box27919_8_gram14_run0_eq

def box27919_8_gram14 : Tree 12 := .close 1 0x3271
private theorem box27919_8_gram14_checked : box27919_8_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram14_run (by decide +kernel)

private def box27919_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram13_right.bind (run row27919Orientation.signs 24 0x4251a541b32163b95287a394a1949673917343729152763242518541945063b990735073975392537053547143717031))).map Grid.toRows)
private def box27919_8_gram15_run0 : Option (Grid 12) := box27919_8_gram15_run0Rows.map Grid.ofRows
private theorem box27919_8_gram15_run0_eq : (box27919_8_gram13_right.bind (run row27919Orientation.signs 24 0x4251a541b32163b95287a394a1949673917343729152763242518541945063b990735073975392537053547143717031)) = box27919_8_gram15_run0 := by decide +kernel

private theorem box27919_8_gram15_run : box27919_8_gram13_right.bind (run row27919Orientation.signs 24 0x4251a541b32163b95287a394a1949673917343729152763242518541945063b990735073975392537053547143717031) = box27919_8_gram15_run0 :=
  box27919_8_gram15_run0_eq

private def box27919_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram15_run0 0 0 3 7 (58936842499442) false).map Grid.toRows)
private def box27919_8_gram15_left : Option (Grid 12) := box27919_8_gram15_leftRows.map Grid.ofRows
private theorem box27919_8_gram15_left_eq : splitChild? row27919Orientation.signs box27919_8_gram15_run0 0 0 3 7 (58936842499442) false = box27919_8_gram15_left := by decide +kernel

private def box27919_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram15_run0 0 0 3 7 (58936842499442) true).map Grid.toRows)
private def box27919_8_gram15_right : Option (Grid 12) := box27919_8_gram15_rightRows.map Grid.ofRows
private theorem box27919_8_gram15_right_eq : splitChild? row27919Orientation.signs box27919_8_gram15_run0 0 0 3 7 (58936842499442) true = box27919_8_gram15_right := by decide +kernel

private def box27919_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram15_left.bind (run row27919Orientation.signs 29 0x94a0a053a562a062a052a542a295a3949253a54365b2b2814251a5414031532194505287a394a194857381739073607350739453705343727031))).map Grid.toRows)
private def box27919_8_gram16_run0 : Option (Grid 12) := box27919_8_gram16_run0Rows.map Grid.ofRows
private theorem box27919_8_gram16_run0_eq : (box27919_8_gram15_left.bind (run row27919Orientation.signs 29 0x94a0a053a562a062a052a542a295a3949253a54365b2b2814251a5414031532194505287a394a194857381739073607350739453705343727031)) = box27919_8_gram16_run0 := by decide +kernel

private theorem box27919_8_gram16_run : box27919_8_gram15_left.bind (run row27919Orientation.signs 29 0x94a0a053a562a062a052a542a295a3949253a54365b2b2814251a5414031532194505287a394a194857381739073607350739453705343727031) = box27919_8_gram16_run0 :=
  box27919_8_gram16_run0_eq

def box27919_8_gram16 : Tree 12 := .close 29 0x94a0a053a562a062a052a542a295a3949253a54365b2b2814251a5414031532194505287a394a194857381739073607350739453705343727031
private theorem box27919_8_gram16_checked : box27919_8_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram16_run (by decide +kernel)

private def box27919_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram15_right.bind (run row27919Orientation.signs 32 0xa0545073a563a053a54365b24372a562a362a062b28140315321502121306320321063b9b3875287a395a295b785a394967385738273817321736073975394539253a54343727632437132717031))).map Grid.toRows)
private def box27919_8_gram17_run0 : Option (Grid 12) := box27919_8_gram17_run0Rows.map Grid.ofRows
private theorem box27919_8_gram17_run0_eq : (box27919_8_gram15_right.bind (run row27919Orientation.signs 32 0xa0545073a563a053a54365b24372a562a362a062b28140315321502121306320321063b9b3875287a395a295b785a394967385738273817321736073975394539253a54343727632437132717031)) = box27919_8_gram17_run0 := by decide +kernel

private def box27919_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram17_run0.bind (run row27919Orientation.signs 7 0xa0545073a563a053a54365b24372))).map Grid.toRows)
private def box27919_8_gram17_run32 : Option (Grid 12) := box27919_8_gram17_run32Rows.map Grid.ofRows
private theorem box27919_8_gram17_run32_eq : (box27919_8_gram17_run0.bind (run row27919Orientation.signs 7 0xa0545073a563a053a54365b24372)) = box27919_8_gram17_run32 := by decide +kernel

private theorem box27919_8_gram17_run : box27919_8_gram15_right.bind (run row27919Orientation.signs 39 0xa0545073a563a053a54365b24372a562a362a062b28140315321502121306320321063b9b3875287a395a295b785a394967385738273817321736073975394539253a54343727632437132717031) = box27919_8_gram17_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0xa0545073a563a053a54365b24372a562a362a062b28140315321502121306320321063b9b3875287a395a295b785a394967385738273817321736073975394539253a54343727632437132717031 box27919_8_gram17_run0_eq (box27919_8_gram17_run32_eq)

def box27919_8_gram17 : Tree 12 := .close 39 0xa0545073a563a053a54365b24372a562a362a062b28140315321502121306320321063b9b3875287a395a295b785a394967385738273817321736073975394539253a54343727632437132717031
private theorem box27919_8_gram17_checked : box27919_8_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram17_run (by decide +kernel)

def box27919_8_gram15 : Tree 12 := .split 24 0x4251a541b32163b95287a394a1949673917343729152763242518541945063b990735073975392537053547143717031 3 7 (58936842499442) box27919_8_gram16 box27919_8_gram17
private theorem box27919_8_gram15_checked : box27919_8_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram15_run box27919_8_gram15_left_eq box27919_8_gram15_right_eq box27919_8_gram16_checked box27919_8_gram17_checked

def box27919_8_gram13 : Tree 12 := .split 30 0x965365b27652b281532163b95287968385739853b35263528541b3215321632052878175857365b26052b28185415321528781758573827385415321 1 7 (-128948544338791) box27919_8_gram14 box27919_8_gram15
private theorem box27919_8_gram13_checked : box27919_8_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram13_run box27919_8_gram13_left_eq box27919_8_gram13_right_eq box27919_8_gram14_checked box27919_8_gram15_checked

private def box27919_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram12_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_8_gram18_run0 : Option (Grid 12) := box27919_8_gram18_run0Rows.map Grid.ofRows
private theorem box27919_8_gram18_run0_eq : (box27919_8_gram12_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_8_gram18_run0 := by decide +kernel

private theorem box27919_8_gram18_run : box27919_8_gram12_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_8_gram18_run0 :=
  box27919_8_gram18_run0_eq

def box27919_8_gram18 : Tree 12 := .close 3 0x321021733271
private theorem box27919_8_gram18_checked : box27919_8_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram18_run (by decide +kernel)

def box27919_8_gram12 : Tree 12 := .split 11 0x52875021213032102130321021303210827321303271 3 7 (66104302157990) box27919_8_gram13 box27919_8_gram18
private theorem box27919_8_gram12_checked : box27919_8_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram12_run box27919_8_gram12_left_eq box27919_8_gram12_right_eq box27919_8_gram13_checked box27919_8_gram18_checked

def box27919_8_gram4 : Tree 12 := .split 3 0x945043505471 3 7 (51769382840894) box27919_8_gram5 box27919_8_gram12
private theorem box27919_8_gram4_checked : box27919_8_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram4_run box27919_8_gram4_left_eq box27919_8_gram4_right_eq box27919_8_gram5_checked box27919_8_gram12_checked

def box27919_8_gram2 : Tree 12 := .split 0 0x0 1 7 (-144540103871917) box27919_8_gram3 box27919_8_gram4
private theorem box27919_8_gram2_checked : box27919_8_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram2_run box27919_8_gram2_left_eq box27919_8_gram2_right_eq box27919_8_gram3_checked box27919_8_gram4_checked

private def box27919_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram1_right.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_8_gram19_run0 : Option (Grid 12) := box27919_8_gram19_run0Rows.map Grid.ofRows
private theorem box27919_8_gram19_run0_eq : (box27919_8_gram1_right.bind (run row27919Orientation.signs 1 0x3271)) = box27919_8_gram19_run0 := by decide +kernel

private theorem box27919_8_gram19_run : box27919_8_gram1_right.bind (run row27919Orientation.signs 1 0x3271) = box27919_8_gram19_run0 :=
  box27919_8_gram19_run0_eq

def box27919_8_gram19 : Tree 12 := .close 1 0x3271
private theorem box27919_8_gram19_checked : box27919_8_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram19_run (by decide +kernel)

def box27919_8_gram1 : Tree 12 := .split 18 0x321050212130321097b8b481b7512130321021b5b175b28771b5985385b2b78182713271 3 7 (81307731283696) box27919_8_gram2 box27919_8_gram19
theorem box27919_8_gram1_checked : box27919_8_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram1_run box27919_8_gram1_left_eq box27919_8_gram1_right_eq box27919_8_gram2_checked box27919_8_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

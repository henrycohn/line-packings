module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

/-! # Gram checks for row 27141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram1_left.bind (run row27141Orientation.signs 6 0x8653a16593a463a4a694a964))).map Grid.toRows)
private def box27141_14_gram2_run0 : Option (Grid 12) := box27141_14_gram2_run0Rows.map Grid.ofRows
private theorem box27141_14_gram2_run0_eq : (box27141_14_gram1_left.bind (run row27141Orientation.signs 6 0x8653a16593a463a4a694a964)) = box27141_14_gram2_run0 := by decide +kernel

private theorem box27141_14_gram2_run : box27141_14_gram1_left.bind (run row27141Orientation.signs 6 0x8653a16593a463a4a694a964) = box27141_14_gram2_run0 :=
  box27141_14_gram2_run0_eq

private def box27141_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram2_run0 0 0 1 6 (76870494558632) false).map Grid.toRows)
private def box27141_14_gram2_left : Option (Grid 12) := box27141_14_gram2_leftRows.map Grid.ofRows
private theorem box27141_14_gram2_left_eq : splitChild? row27141Orientation.signs box27141_14_gram2_run0 0 0 1 6 (76870494558632) false = box27141_14_gram2_left := by decide +kernel

private def box27141_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram2_run0 0 0 1 6 (76870494558632) true).map Grid.toRows)
private def box27141_14_gram2_right : Option (Grid 12) := box27141_14_gram2_rightRows.map Grid.ofRows
private theorem box27141_14_gram2_right_eq : splitChild? row27141Orientation.signs box27141_14_gram2_run0 0 0 1 6 (76870494558632) true = box27141_14_gram2_right := by decide +kernel

private def box27141_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_14_gram3_run0 : Option (Grid 12) := box27141_14_gram3_run0Rows.map Grid.ofRows
private theorem box27141_14_gram3_run0_eq : (box27141_14_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_14_gram3_run0 := by decide +kernel

private theorem box27141_14_gram3_run : box27141_14_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_14_gram3_run0 :=
  box27141_14_gram3_run0_eq

def box27141_14_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_14_gram3_checked : box27141_14_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram3_run (by decide +kernel)

private def box27141_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164))).map Grid.toRows)
private def box27141_14_gram4_run0 : Option (Grid 12) := box27141_14_gram4_run0Rows.map Grid.ofRows
private theorem box27141_14_gram4_run0_eq : (box27141_14_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164)) = box27141_14_gram4_run0 := by decide +kernel

private theorem box27141_14_gram4_run : box27141_14_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164) = box27141_14_gram4_run0 :=
  box27141_14_gram4_run0_eq

private def box27141_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram4_run0 0 0 4 6 (-106122509628714) false).map Grid.toRows)
private def box27141_14_gram4_left : Option (Grid 12) := box27141_14_gram4_leftRows.map Grid.ofRows
private theorem box27141_14_gram4_left_eq : splitChild? row27141Orientation.signs box27141_14_gram4_run0 0 0 4 6 (-106122509628714) false = box27141_14_gram4_left := by decide +kernel

private def box27141_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram4_run0 0 0 4 6 (-106122509628714) true).map Grid.toRows)
private def box27141_14_gram4_right : Option (Grid 12) := box27141_14_gram4_rightRows.map Grid.ofRows
private theorem box27141_14_gram4_right_eq : splitChild? row27141Orientation.signs box27141_14_gram4_run0 0 0 4 6 (-106122509628714) true = box27141_14_gram4_right := by decide +kernel

private def box27141_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram4_left.bind (run row27141Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27141_14_gram5_run0 : Option (Grid 12) := box27141_14_gram5_run0Rows.map Grid.ofRows
private theorem box27141_14_gram5_run0_eq : (box27141_14_gram4_left.bind (run row27141Orientation.signs 1 0xa694)) = box27141_14_gram5_run0 := by decide +kernel

private theorem box27141_14_gram5_run : box27141_14_gram4_left.bind (run row27141Orientation.signs 1 0xa694) = box27141_14_gram5_run0 :=
  box27141_14_gram5_run0_eq

def box27141_14_gram5 : Tree 12 := .close 1 0xa694
private theorem box27141_14_gram5_checked : box27141_14_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram5_run (by decide +kernel)

private def box27141_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram4_right.bind (run row27141Orientation.signs 19 0xba90b0655041a140a064b6546094906454a384935463904360436394a364936493a46394a964))).map Grid.toRows)
private def box27141_14_gram6_run0 : Option (Grid 12) := box27141_14_gram6_run0Rows.map Grid.ofRows
private theorem box27141_14_gram6_run0_eq : (box27141_14_gram4_right.bind (run row27141Orientation.signs 19 0xba90b0655041a140a064b6546094906454a384935463904360436394a364936493a46394a964)) = box27141_14_gram6_run0 := by decide +kernel

private theorem box27141_14_gram6_run : box27141_14_gram4_right.bind (run row27141Orientation.signs 19 0xba90b0655041a140a064b6546094906454a384935463904360436394a364936493a46394a964) = box27141_14_gram6_run0 :=
  box27141_14_gram6_run0_eq

private def box27141_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram6_run0 0 0 1 6 (98946982422611) false).map Grid.toRows)
private def box27141_14_gram6_left : Option (Grid 12) := box27141_14_gram6_leftRows.map Grid.ofRows
private theorem box27141_14_gram6_left_eq : splitChild? row27141Orientation.signs box27141_14_gram6_run0 0 0 1 6 (98946982422611) false = box27141_14_gram6_left := by decide +kernel

private def box27141_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram6_run0 0 0 1 6 (98946982422611) true).map Grid.toRows)
private def box27141_14_gram6_right : Option (Grid 12) := box27141_14_gram6_rightRows.map Grid.ofRows
private theorem box27141_14_gram6_right_eq : splitChild? row27141Orientation.signs box27141_14_gram6_run0 0 0 1 6 (98946982422611) true = box27141_14_gram6_right := by decide +kernel

private def box27141_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram6_left.bind (run row27141Orientation.signs 32 0x926192a0a2602160a940914021a9a28792a6a6b56094906460a2a062ba61a8618261b65192a0a287b1a586b1b691ba61a8618261b1a586b1b691ba6186b9b1a5b691ba612160))).map Grid.toRows)
private def box27141_14_gram7_run0 : Option (Grid 12) := box27141_14_gram7_run0Rows.map Grid.ofRows
private theorem box27141_14_gram7_run0_eq : (box27141_14_gram6_left.bind (run row27141Orientation.signs 32 0x926192a0a2602160a940914021a9a28792a6a6b56094906460a2a062ba61a8618261b65192a0a287b1a586b1b691ba61a8618261b1a586b1b691ba6186b9b1a5b691ba612160)) = box27141_14_gram7_run0 := by decide +kernel

private def box27141_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram7_run0.bind (run row27141Orientation.signs 3 0x926192a0a260))).map Grid.toRows)
private def box27141_14_gram7_run32 : Option (Grid 12) := box27141_14_gram7_run32Rows.map Grid.ofRows
private theorem box27141_14_gram7_run32_eq : (box27141_14_gram7_run0.bind (run row27141Orientation.signs 3 0x926192a0a260)) = box27141_14_gram7_run32 := by decide +kernel

private theorem box27141_14_gram7_run : box27141_14_gram6_left.bind (run row27141Orientation.signs 35 0x926192a0a2602160a940914021a9a28792a6a6b56094906460a2a062ba61a8618261b65192a0a287b1a586b1b691ba61a8618261b1a586b1b691ba6186b9b1a5b691ba612160) = box27141_14_gram7_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0x926192a0a2602160a940914021a9a28792a6a6b56094906460a2a062ba61a8618261b65192a0a287b1a586b1b691ba61a8618261b1a586b1b691ba6186b9b1a5b691ba612160 box27141_14_gram7_run0_eq (box27141_14_gram7_run32_eq)

def box27141_14_gram7 : Tree 12 := .close 35 0x926192a0a2602160a940914021a9a28792a6a6b56094906460a2a062ba61a8618261b65192a0a287b1a586b1b691ba61a8618261b1a586b1b691ba6186b9b1a5b691ba612160
private theorem box27141_14_gram7_checked : box27141_14_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram7_run (by decide +kernel)

private def box27141_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram6_right.bind (run row27141Orientation.signs 14 0x846386948463869484638694846386948463869476a2a263b0618631))).map Grid.toRows)
private def box27141_14_gram8_run0 : Option (Grid 12) := box27141_14_gram8_run0Rows.map Grid.ofRows
private theorem box27141_14_gram8_run0_eq : (box27141_14_gram6_right.bind (run row27141Orientation.signs 14 0x846386948463869484638694846386948463869476a2a263b0618631)) = box27141_14_gram8_run0 := by decide +kernel

private theorem box27141_14_gram8_run : box27141_14_gram6_right.bind (run row27141Orientation.signs 14 0x846386948463869484638694846386948463869476a2a263b0618631) = box27141_14_gram8_run0 :=
  box27141_14_gram8_run0_eq

private def box27141_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram8_run0 0 0 4 6 (-94028471151417) false).map Grid.toRows)
private def box27141_14_gram8_left : Option (Grid 12) := box27141_14_gram8_leftRows.map Grid.ofRows
private theorem box27141_14_gram8_left_eq : splitChild? row27141Orientation.signs box27141_14_gram8_run0 0 0 4 6 (-94028471151417) false = box27141_14_gram8_left := by decide +kernel

private def box27141_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram8_run0 0 0 4 6 (-94028471151417) true).map Grid.toRows)
private def box27141_14_gram8_right : Option (Grid 12) := box27141_14_gram8_rightRows.map Grid.ofRows
private theorem box27141_14_gram8_right_eq : splitChild? row27141Orientation.signs box27141_14_gram8_run0 0 0 4 6 (-94028471151417) true = box27141_14_gram8_right := by decide +kernel

private def box27141_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram8_left.bind (run row27141Orientation.signs 32 0x706270a997a876a886a797a6a8768694a863846398b1862121609840762070a982a797a6b1a586946094a9649064a863846361438631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041))).map Grid.toRows)
private def box27141_14_gram9_run0 : Option (Grid 12) := box27141_14_gram9_run0Rows.map Grid.ofRows
private theorem box27141_14_gram9_run0_eq : (box27141_14_gram8_left.bind (run row27141Orientation.signs 32 0x706270a997a876a886a797a6a8768694a863846398b1862121609840762070a982a797a6b1a586946094a9649064a863846361438631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041)) = box27141_14_gram9_run0 := by decide +kernel

private def box27141_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram9_run0.bind (run row27141Orientation.signs 16 0x706270a997a876a886a797a6a8768694a863846398b1862121609840762070a9))).map Grid.toRows)
private def box27141_14_gram9_run32 : Option (Grid 12) := box27141_14_gram9_run32Rows.map Grid.ofRows
private theorem box27141_14_gram9_run32_eq : (box27141_14_gram9_run0.bind (run row27141Orientation.signs 16 0x706270a997a876a886a797a6a8768694a863846398b1862121609840762070a9)) = box27141_14_gram9_run32 := by decide +kernel

private theorem box27141_14_gram9_run : box27141_14_gram8_left.bind (run row27141Orientation.signs 48 0x706270a997a876a886a797a6a8768694a863846398b1862121609840762070a982a797a6b1a586946094a9649064a863846361438631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041) = box27141_14_gram9_run32 :=
  run_from_eq row27141Orientation.signs 32 16 0x706270a997a876a886a797a6a8768694a863846398b1862121609840762070a982a797a6b1a586946094a9649064a863846361438631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041 box27141_14_gram9_run0_eq (box27141_14_gram9_run32_eq)

def box27141_14_gram9 : Tree 12 := .close 48 0x706270a997a876a886a797a6a8768694a863846398b1862121609840762070a982a797a6b1a586946094a9649064a863846361438631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041
private theorem box27141_14_gram9_checked : box27141_14_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram9_run (by decide +kernel)

private def box27141_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram8_right.bind (run row27141Orientation.signs 32 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084846398b1b0918640b1a5869480948463a14398b1ba90b4908640b1a58694a364a06484639143b09180915261ba902160869463946094a9649364a06490648463))).map Grid.toRows)
private def box27141_14_gram10_run0 : Option (Grid 12) := box27141_14_gram10_run0Rows.map Grid.ofRows
private theorem box27141_14_gram10_run0_eq : (box27141_14_gram8_right.bind (run row27141Orientation.signs 32 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084846398b1b0918640b1a5869480948463a14398b1ba90b4908640b1a58694a364a06484639143b09180915261ba902160869463946094a9649364a06490648463)) = box27141_14_gram10_run0 := by decide +kernel

private def box27141_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram10_run0.bind (run row27141Orientation.signs 32 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084))).map Grid.toRows)
private def box27141_14_gram10_run32 : Option (Grid 12) := box27141_14_gram10_run32Rows.map Grid.ofRows
private theorem box27141_14_gram10_run32_eq : (box27141_14_gram10_run0.bind (run row27141Orientation.signs 32 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084)) = box27141_14_gram10_run32 := by decide +kernel

private def box27141_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram10_run32.bind (run row27141Orientation.signs 32 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490))).map Grid.toRows)
private def box27141_14_gram10_run64 : Option (Grid 12) := box27141_14_gram10_run64Rows.map Grid.ofRows
private theorem box27141_14_gram10_run64_eq : (box27141_14_gram10_run32.bind (run row27141Orientation.signs 32 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490)) = box27141_14_gram10_run64 := by decide +kernel

private def box27141_14_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram10_run64.bind (run row27141Orientation.signs 10 0xa28786948094b084846398b1a8618261b1a58694))).map Grid.toRows)
private def box27141_14_gram10_run96 : Option (Grid 12) := box27141_14_gram10_run96Rows.map Grid.ofRows
private theorem box27141_14_gram10_run96_eq : (box27141_14_gram10_run64.bind (run row27141Orientation.signs 10 0xa28786948094b084846398b1a8618261b1a58694)) = box27141_14_gram10_run96 := by decide +kernel

private theorem box27141_14_gram10_run : box27141_14_gram8_right.bind (run row27141Orientation.signs 106 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084846398b1b0918640b1a5869480948463a14398b1ba90b4908640b1a58694a364a06484639143b09180915261ba902160869463946094a9649364a06490648463) = box27141_14_gram10_run96 :=
  run_from_eq row27141Orientation.signs 32 74 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084846398b1b0918640b1a5869480948463a14398b1ba90b4908640b1a58694a364a06484639143b09180915261ba902160869463946094a9649364a06490648463 box27141_14_gram10_run0_eq (run_from_eq row27141Orientation.signs 32 42 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084 box27141_14_gram10_run32_eq (run_from_eq row27141Orientation.signs 32 10 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490 box27141_14_gram10_run64_eq (box27141_14_gram10_run96_eq)))

private def box27141_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram10_run96 0 0 1 6 (109985226354600) false).map Grid.toRows)
private def box27141_14_gram10_left : Option (Grid 12) := box27141_14_gram10_leftRows.map Grid.ofRows
private theorem box27141_14_gram10_left_eq : splitChild? row27141Orientation.signs box27141_14_gram10_run96 0 0 1 6 (109985226354600) false = box27141_14_gram10_left := by decide +kernel

private def box27141_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram10_run96 0 0 1 6 (109985226354600) true).map Grid.toRows)
private def box27141_14_gram10_right : Option (Grid 12) := box27141_14_gram10_rightRows.map Grid.ofRows
private theorem box27141_14_gram10_right_eq : splitChild? row27141Orientation.signs box27141_14_gram10_run96 0 0 1 6 (109985226354600) true = box27141_14_gram10_right := by decide +kernel

private def box27141_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram10_left.bind (run row27141Orientation.signs 32 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b0649064806452a3a26360a2a062763298b1b691a861826132a0ba90b4908640a2877386b1a58694b084b65454a38463a2637632a691a961a8615361826132a0ba90b4908640))).map Grid.toRows)
private def box27141_14_gram11_run0 : Option (Grid 12) := box27141_14_gram11_run0Rows.map Grid.ofRows
private theorem box27141_14_gram11_run0_eq : (box27141_14_gram10_left.bind (run row27141Orientation.signs 32 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b0649064806452a3a26360a2a062763298b1b691a861826132a0ba90b4908640a2877386b1a58694b084b65454a38463a2637632a691a961a8615361826132a0ba90b4908640)) = box27141_14_gram11_run0 := by decide +kernel

private def box27141_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram11_run0.bind (run row27141Orientation.signs 32 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b06490648064))).map Grid.toRows)
private def box27141_14_gram11_run32 : Option (Grid 12) := box27141_14_gram11_run32Rows.map Grid.ofRows
private theorem box27141_14_gram11_run32_eq : (box27141_14_gram11_run0.bind (run row27141Orientation.signs 32 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b06490648064)) = box27141_14_gram11_run32 := by decide +kernel

private def box27141_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram11_run32.bind (run row27141Orientation.signs 2 0xa386a876))).map Grid.toRows)
private def box27141_14_gram11_run64 : Option (Grid 12) := box27141_14_gram11_run64Rows.map Grid.ofRows
private theorem box27141_14_gram11_run64_eq : (box27141_14_gram11_run32.bind (run row27141Orientation.signs 2 0xa386a876)) = box27141_14_gram11_run64 := by decide +kernel

private theorem box27141_14_gram11_run : box27141_14_gram10_left.bind (run row27141Orientation.signs 66 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b0649064806452a3a26360a2a062763298b1b691a861826132a0ba90b4908640a2877386b1a58694b084b65454a38463a2637632a691a961a8615361826132a0ba90b4908640) = box27141_14_gram11_run64 :=
  run_from_eq row27141Orientation.signs 32 34 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b0649064806452a3a26360a2a062763298b1b691a861826132a0ba90b4908640a2877386b1a58694b084b65454a38463a2637632a691a961a8615361826132a0ba90b4908640 box27141_14_gram11_run0_eq (run_from_eq row27141Orientation.signs 32 2 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b06490648064 box27141_14_gram11_run32_eq (box27141_14_gram11_run64_eq))

def box27141_14_gram11 : Tree 12 := .close 66 0xa386a876a6b586b4b684a86384637632b6918691862132a0ba90b4902160a9409840914084308130631082a7a28773a67386b1a52165869480946094b084b0649064806452a3a26360a2a062763298b1b691a861826132a0ba90b4908640a2877386b1a58694b084b65454a38463a2637632a691a961a8615361826132a0ba90b4908640
private theorem box27141_14_gram11_checked : box27141_14_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram11_run (by decide +kernel)

private def box27141_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram10_right.bind (run row27141Orientation.signs 32 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490a2877386b1a586948094b084a9648463a263763298b1b0918261a651a04132a0ba90b490a287b1a58694b084a164a0648463b091a861826160418631ba90b490))).map Grid.toRows)
private def box27141_14_gram12_run0 : Option (Grid 12) := box27141_14_gram12_run0Rows.map Grid.ofRows
private theorem box27141_14_gram12_run0_eq : (box27141_14_gram10_right.bind (run row27141Orientation.signs 32 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490a2877386b1a586948094b084a9648463a263763298b1b0918261a651a04132a0ba90b490a287b1a58694b084a164a0648463b091a861826160418631ba90b490)) = box27141_14_gram12_run0 := by decide +kernel

private def box27141_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram12_run0.bind (run row27141Orientation.signs 32 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490))).map Grid.toRows)
private def box27141_14_gram12_run32 : Option (Grid 12) := box27141_14_gram12_run32Rows.map Grid.ofRows
private theorem box27141_14_gram12_run32_eq : (box27141_14_gram12_run0.bind (run row27141Orientation.signs 32 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490)) = box27141_14_gram12_run32 := by decide +kernel

private def box27141_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram12_run32.bind (run row27141Orientation.signs 32 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90))).map Grid.toRows)
private def box27141_14_gram12_run64 : Option (Grid 12) := box27141_14_gram12_run64Rows.map Grid.ofRows
private theorem box27141_14_gram12_run64_eq : (box27141_14_gram12_run32.bind (run row27141Orientation.signs 32 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90)) = box27141_14_gram12_run64 := by decide +kernel

private def box27141_14_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram12_run64.bind (run row27141Orientation.signs 10 0x63a886a7a687638773a6a876869476a3a8638463))).map Grid.toRows)
private def box27141_14_gram12_run96 : Option (Grid 12) := box27141_14_gram12_run96Rows.map Grid.ofRows
private theorem box27141_14_gram12_run96_eq : (box27141_14_gram12_run64.bind (run row27141Orientation.signs 10 0x63a886a7a687638773a6a876869476a3a8638463)) = box27141_14_gram12_run96 := by decide +kernel

private theorem box27141_14_gram12_run : box27141_14_gram10_right.bind (run row27141Orientation.signs 106 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490a2877386b1a586948094b084a9648463a263763298b1b0918261a651a04132a0ba90b490a287b1a58694b084a164a0648463b091a861826160418631ba90b490) = box27141_14_gram12_run96 :=
  run_from_eq row27141Orientation.signs 32 74 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490a2877386b1a586948094b084a9648463a263763298b1b0918261a651a04132a0ba90b490a287b1a58694b084a164a0648463b091a861826160418631ba90b490 box27141_14_gram12_run0_eq (run_from_eq row27141Orientation.signs 32 42 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490 box27141_14_gram12_run32_eq (run_from_eq row27141Orientation.signs 32 10 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90 box27141_14_gram12_run64_eq (box27141_14_gram12_run96_eq)))

def box27141_14_gram12 : Tree 12 := .close 106 0x63a886a7a687638773a6a876869476a3a8638463763298b132a086a7a28773a67386b1a58694a8638463a263763298b1826132a0ba9086a7a28773a67386b1a58694b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1a861826132a0ba90b490a2877386b1a586948094b0848463a263763298b1b091a861826132a0ba90b490a2877386b1a586948094b084a9648463a263763298b1b0918261a651a04132a0ba90b490a287b1a58694b084a164a0648463b091a861826160418631ba90b490
private theorem box27141_14_gram12_checked : box27141_14_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram12_run (by decide +kernel)

def box27141_14_gram10 : Tree 12 := .split 106 0xa28786948094b084846398b1a8618261b1a58694846398b1ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b4908640b1a586948094b084846398b1ba90b490864073a6b1a586948094b084846398b18091ba90b4908640b1a58694b0848463ba90b4909840864086948094b084846398b1b0918640b1a5869480948463a14398b1ba90b4908640b1a58694a364a06484639143b09180915261ba902160869463946094a9649364a06490648463 1 6 (109985226354600) box27141_14_gram11 box27141_14_gram12
private theorem box27141_14_gram10_checked : box27141_14_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram10_run box27141_14_gram10_left_eq box27141_14_gram10_right_eq box27141_14_gram11_checked box27141_14_gram12_checked

def box27141_14_gram8 : Tree 12 := .split 14 0x846386948463869484638694846386948463869476a2a263b0618631 4 6 (-94028471151417) box27141_14_gram9 box27141_14_gram10
private theorem box27141_14_gram8_checked : box27141_14_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram8_run box27141_14_gram8_left_eq box27141_14_gram8_right_eq box27141_14_gram9_checked box27141_14_gram10_checked

def box27141_14_gram6 : Tree 12 := .split 19 0xba90b0655041a140a064b6546094906454a384935463904360436394a364936493a46394a964 1 6 (98946982422611) box27141_14_gram7 box27141_14_gram8
private theorem box27141_14_gram6_checked : box27141_14_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram6_run box27141_14_gram6_left_eq box27141_14_gram6_right_eq box27141_14_gram7_checked box27141_14_gram8_checked

def box27141_14_gram4 : Tree 12 := .split 3 0x60a4a041a164 4 6 (-106122509628714) box27141_14_gram5 box27141_14_gram6
private theorem box27141_14_gram4_checked : box27141_14_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram4_run box27141_14_gram4_left_eq box27141_14_gram4_right_eq box27141_14_gram5_checked box27141_14_gram6_checked

def box27141_14_gram2 : Tree 12 := .split 6 0x8653a16593a463a4a694a964 1 6 (76870494558632) box27141_14_gram3 box27141_14_gram4
theorem box27141_14_gram2_checked : box27141_14_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram2_run box27141_14_gram2_left_eq box27141_14_gram2_right_eq box27141_14_gram3_checked box27141_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27141_13_gram1_run : box27141_13_gram0_left.bind (run row27141Orientation.signs 0 0x0) = box27141_13_gram0_left :=
  run_from_zero row27141Orientation.signs 0 box27141_13_gram0_left

private def box27141_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram0_left 0 0 4 6 (-81527440134490) false).map Grid.toRows)
private def box27141_13_gram1_left : Option (Grid 12) := box27141_13_gram1_leftRows.map Grid.ofRows
private theorem box27141_13_gram1_left_eq : splitChild? row27141Orientation.signs box27141_13_gram0_left 0 0 4 6 (-81527440134490) false = box27141_13_gram1_left := by decide +kernel

private def box27141_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram0_left 0 0 4 6 (-81527440134490) true).map Grid.toRows)
private def box27141_13_gram1_right : Option (Grid 12) := box27141_13_gram1_rightRows.map Grid.ofRows
private theorem box27141_13_gram1_right_eq : splitChild? row27141Orientation.signs box27141_13_gram0_left 0 0 4 6 (-81527440134490) true = box27141_13_gram1_right := by decide +kernel

private def box27141_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram1_left.bind (run row27141Orientation.signs 6 0x93a4a9648653a16563a4a694))).map Grid.toRows)
private def box27141_13_gram2_run0 : Option (Grid 12) := box27141_13_gram2_run0Rows.map Grid.ofRows
private theorem box27141_13_gram2_run0_eq : (box27141_13_gram1_left.bind (run row27141Orientation.signs 6 0x93a4a9648653a16563a4a694)) = box27141_13_gram2_run0 := by decide +kernel

private theorem box27141_13_gram2_run : box27141_13_gram1_left.bind (run row27141Orientation.signs 6 0x93a4a9648653a16563a4a694) = box27141_13_gram2_run0 :=
  box27141_13_gram2_run0_eq

private def box27141_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram2_run0 0 0 1 6 (76002818065444) false).map Grid.toRows)
private def box27141_13_gram2_left : Option (Grid 12) := box27141_13_gram2_leftRows.map Grid.ofRows
private theorem box27141_13_gram2_left_eq : splitChild? row27141Orientation.signs box27141_13_gram2_run0 0 0 1 6 (76002818065444) false = box27141_13_gram2_left := by decide +kernel

private def box27141_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram2_run0 0 0 1 6 (76002818065444) true).map Grid.toRows)
private def box27141_13_gram2_right : Option (Grid 12) := box27141_13_gram2_rightRows.map Grid.ofRows
private theorem box27141_13_gram2_right_eq : splitChild? row27141Orientation.signs box27141_13_gram2_run0 0 0 1 6 (76002818065444) true = box27141_13_gram2_right := by decide +kernel

private def box27141_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_13_gram3_run0 : Option (Grid 12) := box27141_13_gram3_run0Rows.map Grid.ofRows
private theorem box27141_13_gram3_run0_eq : (box27141_13_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_13_gram3_run0 := by decide +kernel

private theorem box27141_13_gram3_run : box27141_13_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_13_gram3_run0 :=
  box27141_13_gram3_run0_eq

def box27141_13_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_13_gram3_checked : box27141_13_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram3_run (by decide +kernel)

private def box27141_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164))).map Grid.toRows)
private def box27141_13_gram4_run0 : Option (Grid 12) := box27141_13_gram4_run0Rows.map Grid.ofRows
private theorem box27141_13_gram4_run0_eq : (box27141_13_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164)) = box27141_13_gram4_run0 := by decide +kernel

private theorem box27141_13_gram4_run : box27141_13_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164) = box27141_13_gram4_run0 :=
  box27141_13_gram4_run0_eq

private def box27141_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram4_run0 0 0 4 6 (-106149566231653) false).map Grid.toRows)
private def box27141_13_gram4_left : Option (Grid 12) := box27141_13_gram4_leftRows.map Grid.ofRows
private theorem box27141_13_gram4_left_eq : splitChild? row27141Orientation.signs box27141_13_gram4_run0 0 0 4 6 (-106149566231653) false = box27141_13_gram4_left := by decide +kernel

private def box27141_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram4_run0 0 0 4 6 (-106149566231653) true).map Grid.toRows)
private def box27141_13_gram4_right : Option (Grid 12) := box27141_13_gram4_rightRows.map Grid.ofRows
private theorem box27141_13_gram4_right_eq : splitChild? row27141Orientation.signs box27141_13_gram4_run0 0 0 4 6 (-106149566231653) true = box27141_13_gram4_right := by decide +kernel

private def box27141_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram4_left.bind (run row27141Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27141_13_gram5_run0 : Option (Grid 12) := box27141_13_gram5_run0Rows.map Grid.ofRows
private theorem box27141_13_gram5_run0_eq : (box27141_13_gram4_left.bind (run row27141Orientation.signs 1 0xa694)) = box27141_13_gram5_run0 := by decide +kernel

private theorem box27141_13_gram5_run : box27141_13_gram4_left.bind (run row27141Orientation.signs 1 0xa694) = box27141_13_gram5_run0 :=
  box27141_13_gram5_run0_eq

def box27141_13_gram5 : Tree 12 := .close 1 0xa694
private theorem box27141_13_gram5_checked : box27141_13_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram5_run (by decide +kernel)

private def box27141_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram4_right.bind (run row27141Orientation.signs 24 0x869484638694ba90b065a064b65454a350416094a364906454a3849354639843904360436394936493a46394a194a964))).map Grid.toRows)
private def box27141_13_gram6_run0 : Option (Grid 12) := box27141_13_gram6_run0Rows.map Grid.ofRows
private theorem box27141_13_gram6_run0_eq : (box27141_13_gram4_right.bind (run row27141Orientation.signs 24 0x869484638694ba90b065a064b65454a350416094a364906454a3849354639843904360436394936493a46394a194a964)) = box27141_13_gram6_run0 := by decide +kernel

private theorem box27141_13_gram6_run : box27141_13_gram4_right.bind (run row27141Orientation.signs 24 0x869484638694ba90b065a064b65454a350416094a364906454a3849354639843904360436394936493a46394a194a964) = box27141_13_gram6_run0 :=
  box27141_13_gram6_run0_eq

private def box27141_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram6_run0 0 0 1 6 (98162346027132) false).map Grid.toRows)
private def box27141_13_gram6_left : Option (Grid 12) := box27141_13_gram6_leftRows.map Grid.ofRows
private theorem box27141_13_gram6_left_eq : splitChild? row27141Orientation.signs box27141_13_gram6_run0 0 0 1 6 (98162346027132) false = box27141_13_gram6_left := by decide +kernel

private def box27141_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram6_run0 0 0 1 6 (98162346027132) true).map Grid.toRows)
private def box27141_13_gram6_right : Option (Grid 12) := box27141_13_gram6_rightRows.map Grid.ofRows
private theorem box27141_13_gram6_right_eq : splitChild? row27141Orientation.signs box27141_13_gram6_run0 0 0 1 6 (98162346027132) true = box27141_13_gram6_right := by decide +kernel

private def box27141_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram6_left.bind (run row27141Orientation.signs 22 0xa961a940a140a620a2876094906460a2a062a8618261a28786b1b691a8618261b1a5a16386b1b691ba612160))).map Grid.toRows)
private def box27141_13_gram7_run0 : Option (Grid 12) := box27141_13_gram7_run0Rows.map Grid.ofRows
private theorem box27141_13_gram7_run0_eq : (box27141_13_gram6_left.bind (run row27141Orientation.signs 22 0xa961a940a140a620a2876094906460a2a062a8618261a28786b1b691a8618261b1a5a16386b1b691ba612160)) = box27141_13_gram7_run0 := by decide +kernel

private theorem box27141_13_gram7_run : box27141_13_gram6_left.bind (run row27141Orientation.signs 22 0xa961a940a140a620a2876094906460a2a062a8618261a28786b1b691a8618261b1a5a16386b1b691ba612160) = box27141_13_gram7_run0 :=
  box27141_13_gram7_run0_eq

def box27141_13_gram7 : Tree 12 := .close 22 0xa961a940a140a620a2876094906460a2a062a8618261a28786b1b691a8618261b1a5a16386b1b691ba612160
private theorem box27141_13_gram7_checked : box27141_13_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram7_run (by decide +kernel)

private def box27141_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram6_right.bind (run row27141Orientation.signs 10 0x846376a286948463a2635041a164b091b0618631))).map Grid.toRows)
private def box27141_13_gram8_run0 : Option (Grid 12) := box27141_13_gram8_run0Rows.map Grid.ofRows
private theorem box27141_13_gram8_run0_eq : (box27141_13_gram6_right.bind (run row27141Orientation.signs 10 0x846376a286948463a2635041a164b091b0618631)) = box27141_13_gram8_run0 := by decide +kernel

private theorem box27141_13_gram8_run : box27141_13_gram6_right.bind (run row27141Orientation.signs 10 0x846376a286948463a2635041a164b091b0618631) = box27141_13_gram8_run0 :=
  box27141_13_gram8_run0_eq

private def box27141_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram8_run0 0 0 4 6 (-93838503183072) false).map Grid.toRows)
private def box27141_13_gram8_left : Option (Grid 12) := box27141_13_gram8_leftRows.map Grid.ofRows
private theorem box27141_13_gram8_left_eq : splitChild? row27141Orientation.signs box27141_13_gram8_run0 0 0 4 6 (-93838503183072) false = box27141_13_gram8_left := by decide +kernel

private def box27141_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram8_run0 0 0 4 6 (-93838503183072) true).map Grid.toRows)
private def box27141_13_gram8_right : Option (Grid 12) := box27141_13_gram8_rightRows.map Grid.ofRows
private theorem box27141_13_gram8_right_eq : splitChild? row27141Orientation.signs box27141_13_gram8_run0 0 0 4 6 (-93838503183072) true = box27141_13_gram8_right := by decide +kernel

private def box27141_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram8_left.bind (run row27141Orientation.signs 32 0x762070a997a876a898a786a797a6a8768694a8638463706298b186212160762070a982a797a6b1a586946094a9649064a8638463706282618631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041))).map Grid.toRows)
private def box27141_13_gram9_run0 : Option (Grid 12) := box27141_13_gram9_run0Rows.map Grid.ofRows
private theorem box27141_13_gram9_run0_eq : (box27141_13_gram8_left.bind (run row27141Orientation.signs 32 0x762070a997a876a898a786a797a6a8768694a8638463706298b186212160762070a982a797a6b1a586946094a9649064a8638463706282618631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041)) = box27141_13_gram9_run0 := by decide +kernel

private def box27141_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram9_run0.bind (run row27141Orientation.signs 18 0x762070a997a876a898a786a797a6a8768694a8638463706298b186212160762070a982a7))).map Grid.toRows)
private def box27141_13_gram9_run32 : Option (Grid 12) := box27141_13_gram9_run32Rows.map Grid.ofRows
private theorem box27141_13_gram9_run32_eq : (box27141_13_gram9_run0.bind (run row27141Orientation.signs 18 0x762070a997a876a898a786a797a6a8768694a8638463706298b186212160762070a982a7)) = box27141_13_gram9_run32 := by decide +kernel

private theorem box27141_13_gram9_run : box27141_13_gram8_left.bind (run row27141Orientation.signs 50 0x762070a997a876a898a786a797a6a8768694a8638463706298b186212160762070a982a797a6b1a586946094a9649064a8638463706282618631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041) = box27141_13_gram9_run32 :=
  run_from_eq row27141Orientation.signs 32 18 0x762070a997a876a898a786a797a6a8768694a8638463706298b186212160762070a982a797a6b1a586946094a9649064a8638463706282618631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041 box27141_13_gram9_run0_eq (box27141_13_gram9_run32_eq)

def box27141_13_gram9 : Tree 12 := .close 50 0x762070a997a876a898a786a797a6a8768694a8638463706298b186212160762070a982a797a6b1a586946094a9649064a8638463706282618631ba90a260762070a997a690a6b06563a460a4a694869463946094a964a0649064b6545043706254616041
private theorem box27141_13_gram9_checked : box27141_13_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram9_run (by decide +kernel)

private def box27141_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram8_right.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091ba90b4908640a140b1a58694b084a364a0648463716398439143b091809152615061ba90b49021609840864091408694639480946094a9649364a06490648463))).map Grid.toRows)
private def box27141_13_gram10_run0 : Option (Grid 12) := box27141_13_gram10_run0Rows.map Grid.ofRows
private theorem box27141_13_gram10_run0_eq : (box27141_13_gram8_right.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091ba90b4908640a140b1a58694b084a364a0648463716398439143b091809152615061ba90b49021609840864091408694639480946094a9649364a06490648463)) = box27141_13_gram10_run0 := by decide +kernel

private def box27141_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram10_run0.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091))).map Grid.toRows)
private def box27141_13_gram10_run32 : Option (Grid 12) := box27141_13_gram10_run32Rows.map Grid.ofRows
private theorem box27141_13_gram10_run32_eq : (box27141_13_gram10_run0.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091)) = box27141_13_gram10_run32 := by decide +kernel

private def box27141_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram10_run32.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084))).map Grid.toRows)
private def box27141_13_gram10_run64 : Option (Grid 12) := box27141_13_gram10_run64Rows.map Grid.ofRows
private theorem box27141_13_gram10_run64_eq : (box27141_13_gram10_run32.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084)) = box27141_13_gram10_run64 := by decide +kernel

private def box27141_13_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram10_run64.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094))).map Grid.toRows)
private def box27141_13_gram10_run96 : Option (Grid 12) := box27141_13_gram10_run96Rows.map Grid.ofRows
private theorem box27141_13_gram10_run96_eq : (box27141_13_gram10_run64.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094)) = box27141_13_gram10_run96 := by decide +kernel

private def box27141_13_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram10_run96.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b091))).map Grid.toRows)
private def box27141_13_gram10_run128 : Option (Grid 12) := box27141_13_gram10_run128Rows.map Grid.ofRows
private theorem box27141_13_gram10_run128_eq : (box27141_13_gram10_run96.bind (run row27141Orientation.signs 32 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b091)) = box27141_13_gram10_run128 := by decide +kernel

private def box27141_13_gram10_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram10_run128.bind (run row27141Orientation.signs 29 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386))).map Grid.toRows)
private def box27141_13_gram10_run160 : Option (Grid 12) := box27141_13_gram10_run160Rows.map Grid.ofRows
private theorem box27141_13_gram10_run160_eq : (box27141_13_gram10_run128.bind (run row27141Orientation.signs 29 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386)) = box27141_13_gram10_run160 := by decide +kernel

private theorem box27141_13_gram10_run : box27141_13_gram8_right.bind (run row27141Orientation.signs 189 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091ba90b4908640a140b1a58694b084a364a0648463716398439143b091809152615061ba90b49021609840864091408694639480946094a9649364a06490648463) = box27141_13_gram10_run160 :=
  run_from_eq row27141Orientation.signs 32 157 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091ba90b4908640a140b1a58694b084a364a0648463716398439143b091809152615061ba90b49021609840864091408694639480946094a9649364a06490648463 box27141_13_gram10_run0_eq (run_from_eq row27141Orientation.signs 32 125 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091 box27141_13_gram10_run32_eq (run_from_eq row27141Orientation.signs 32 93 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084 box27141_13_gram10_run64_eq (run_from_eq row27141Orientation.signs 32 61 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094 box27141_13_gram10_run96_eq (run_from_eq row27141Orientation.signs 32 29 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b091 box27141_13_gram10_run128_eq (box27141_13_gram10_run160_eq)))))

def box27141_13_gram10 : Tree 12 := .close 189 0x32a882a7a387a28773a67386a876a6b5b675b7658694b68475a3a86375638463a263763298b1b7818671826132a0ba9071a9a28797a673a67386b1a58694b0849064a8638463a26360a2763298b19781826132a0ba90b490984071a986a7a28797a673a673867186b1a586948094b0848463a263763298b1b0919781a861826132a0ba90b4908640a28771a673867186b1a586948094b0848463a263763298b1a861826132a0ba90b490864071a9a28797a67386b1a586948094b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a586948094b0848463763298b1a861826132a0ba90b4908640a28773a6b1a586948094b084846398b1a8618261ba90b4908640b1a586948094b084846398b1ba90b49032508640b1a586948094b084846398b18091ba90b490b1a58694b084846398b18091ba90b4908640a140b1a58694b084a364a0648463716398439143b091809152615061ba90b49021609840864091408694639480946094a9649364a06490648463
private theorem box27141_13_gram10_checked : box27141_13_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram10_run (by decide +kernel)

def box27141_13_gram8 : Tree 12 := .split 10 0x846376a286948463a2635041a164b091b0618631 4 6 (-93838503183072) box27141_13_gram9 box27141_13_gram10
private theorem box27141_13_gram8_checked : box27141_13_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram8_run box27141_13_gram8_left_eq box27141_13_gram8_right_eq box27141_13_gram9_checked box27141_13_gram10_checked

def box27141_13_gram6 : Tree 12 := .split 24 0x869484638694ba90b065a064b65454a350416094a364906454a3849354639843904360436394936493a46394a194a964 1 6 (98162346027132) box27141_13_gram7 box27141_13_gram8
private theorem box27141_13_gram6_checked : box27141_13_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram6_run box27141_13_gram6_left_eq box27141_13_gram6_right_eq box27141_13_gram7_checked box27141_13_gram8_checked

def box27141_13_gram4 : Tree 12 := .split 3 0x60a4a041a164 4 6 (-106149566231653) box27141_13_gram5 box27141_13_gram6
private theorem box27141_13_gram4_checked : box27141_13_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram4_run box27141_13_gram4_left_eq box27141_13_gram4_right_eq box27141_13_gram5_checked box27141_13_gram6_checked

def box27141_13_gram2 : Tree 12 := .split 6 0x93a4a9648653a16563a4a694 1 6 (76002818065444) box27141_13_gram3 box27141_13_gram4
private theorem box27141_13_gram2_checked : box27141_13_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram2_run box27141_13_gram2_left_eq box27141_13_gram2_right_eq box27141_13_gram3_checked box27141_13_gram4_checked

private theorem box27141_13_gram11_run : box27141_13_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_13_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_13_gram1_right

private def box27141_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram1_right 0 0 1 6 (76002818065444) false).map Grid.toRows)
private def box27141_13_gram11_left : Option (Grid 12) := box27141_13_gram11_leftRows.map Grid.ofRows
private theorem box27141_13_gram11_left_eq : splitChild? row27141Orientation.signs box27141_13_gram1_right 0 0 1 6 (76002818065444) false = box27141_13_gram11_left := by decide +kernel

private def box27141_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram1_right 0 0 1 6 (76002818065444) true).map Grid.toRows)
private def box27141_13_gram11_right : Option (Grid 12) := box27141_13_gram11_rightRows.map Grid.ofRows
private theorem box27141_13_gram11_right_eq : splitChild? row27141Orientation.signs box27141_13_gram1_right 0 0 1 6 (76002818065444) true = box27141_13_gram11_right := by decide +kernel

private def box27141_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram11_left.bind (run row27141Orientation.signs 6 0xb1a6ba96b165a164b691b651))).map Grid.toRows)
private def box27141_13_gram12_run0 : Option (Grid 12) := box27141_13_gram12_run0Rows.map Grid.ofRows
private theorem box27141_13_gram12_run0_eq : (box27141_13_gram11_left.bind (run row27141Orientation.signs 6 0xb1a6ba96b165a164b691b651)) = box27141_13_gram12_run0 := by decide +kernel

private theorem box27141_13_gram12_run : box27141_13_gram11_left.bind (run row27141Orientation.signs 6 0xb1a6ba96b165a164b691b651) = box27141_13_gram12_run0 :=
  box27141_13_gram12_run0_eq

def box27141_13_gram12 : Tree 12 := .close 6 0xb1a6ba96b165a164b691b651
private theorem box27141_13_gram12_checked : box27141_13_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram12_run (by decide +kernel)

private def box27141_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram11_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27141_13_gram13_run0 : Option (Grid 12) := box27141_13_gram13_run0Rows.map Grid.ofRows
private theorem box27141_13_gram13_run0_eq : (box27141_13_gram11_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_13_gram13_run0 := by decide +kernel

private theorem box27141_13_gram13_run : box27141_13_gram11_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_13_gram13_run0 :=
  box27141_13_gram13_run0_eq

private def box27141_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram13_run0 0 0 4 6 (-54604866118409) false).map Grid.toRows)
private def box27141_13_gram13_left : Option (Grid 12) := box27141_13_gram13_leftRows.map Grid.ofRows
private theorem box27141_13_gram13_left_eq : splitChild? row27141Orientation.signs box27141_13_gram13_run0 0 0 4 6 (-54604866118409) false = box27141_13_gram13_left := by decide +kernel

private def box27141_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram13_run0 0 0 4 6 (-54604866118409) true).map Grid.toRows)
private def box27141_13_gram13_right : Option (Grid 12) := box27141_13_gram13_rightRows.map Grid.ofRows
private theorem box27141_13_gram13_right_eq : splitChild? row27141Orientation.signs box27141_13_gram13_run0 0 0 4 6 (-54604866118409) true = box27141_13_gram13_right := by decide +kernel

private def box27141_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram13_left.bind (run row27141Orientation.signs 6 0x6394a04193a463a4a194a964))).map Grid.toRows)
private def box27141_13_gram14_run0 : Option (Grid 12) := box27141_13_gram14_run0Rows.map Grid.ofRows
private theorem box27141_13_gram14_run0_eq : (box27141_13_gram13_left.bind (run row27141Orientation.signs 6 0x6394a04193a463a4a194a964)) = box27141_13_gram14_run0 := by decide +kernel

private theorem box27141_13_gram14_run : box27141_13_gram13_left.bind (run row27141Orientation.signs 6 0x6394a04193a463a4a194a964) = box27141_13_gram14_run0 :=
  box27141_13_gram14_run0_eq

private def box27141_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram14_run0 0 0 1 6 (98162346027132) false).map Grid.toRows)
private def box27141_13_gram14_left : Option (Grid 12) := box27141_13_gram14_leftRows.map Grid.ofRows
private theorem box27141_13_gram14_left_eq : splitChild? row27141Orientation.signs box27141_13_gram14_run0 0 0 1 6 (98162346027132) false = box27141_13_gram14_left := by decide +kernel

private def box27141_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram14_run0 0 0 1 6 (98162346027132) true).map Grid.toRows)
private def box27141_13_gram14_right : Option (Grid 12) := box27141_13_gram14_rightRows.map Grid.ofRows
private theorem box27141_13_gram14_right_eq : splitChild? row27141Orientation.signs box27141_13_gram14_run0 0 0 1 6 (98162346027132) true = box27141_13_gram14_right := by decide +kernel

private def box27141_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram14_left.bind (run row27141Orientation.signs 2 0x43616341))).map Grid.toRows)
private def box27141_13_gram15_run0 : Option (Grid 12) := box27141_13_gram15_run0Rows.map Grid.ofRows
private theorem box27141_13_gram15_run0_eq : (box27141_13_gram14_left.bind (run row27141Orientation.signs 2 0x43616341)) = box27141_13_gram15_run0 := by decide +kernel

private theorem box27141_13_gram15_run : box27141_13_gram14_left.bind (run row27141Orientation.signs 2 0x43616341) = box27141_13_gram15_run0 :=
  box27141_13_gram15_run0_eq

def box27141_13_gram15 : Tree 12 := .close 2 0x43616341
private theorem box27141_13_gram15_checked : box27141_13_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram15_run (by decide +kernel)

private def box27141_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram14_right.bind (run row27141Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27141_13_gram16_run0 : Option (Grid 12) := box27141_13_gram16_run0Rows.map Grid.ofRows
private theorem box27141_13_gram16_run0_eq : (box27141_13_gram14_right.bind (run row27141Orientation.signs 1 0x86b9)) = box27141_13_gram16_run0 := by decide +kernel

private theorem box27141_13_gram16_run : box27141_13_gram14_right.bind (run row27141Orientation.signs 1 0x86b9) = box27141_13_gram16_run0 :=
  box27141_13_gram16_run0_eq

private def box27141_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram16_run0 0 0 4 6 (-68066153126450) false).map Grid.toRows)
private def box27141_13_gram16_left : Option (Grid 12) := box27141_13_gram16_leftRows.map Grid.ofRows
private theorem box27141_13_gram16_left_eq : splitChild? row27141Orientation.signs box27141_13_gram16_run0 0 0 4 6 (-68066153126450) false = box27141_13_gram16_left := by decide +kernel

private def box27141_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram16_run0 0 0 4 6 (-68066153126450) true).map Grid.toRows)
private def box27141_13_gram16_right : Option (Grid 12) := box27141_13_gram16_rightRows.map Grid.ofRows
private theorem box27141_13_gram16_right_eq : splitChild? row27141Orientation.signs box27141_13_gram16_run0 0 0 4 6 (-68066153126450) true = box27141_13_gram16_right := by decide +kernel

private def box27141_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram16_left.bind (run row27141Orientation.signs 6 0x8493904393a460a46394a964))).map Grid.toRows)
private def box27141_13_gram17_run0 : Option (Grid 12) := box27141_13_gram17_run0Rows.map Grid.ofRows
private theorem box27141_13_gram17_run0_eq : (box27141_13_gram16_left.bind (run row27141Orientation.signs 6 0x8493904393a460a46394a964)) = box27141_13_gram17_run0 := by decide +kernel

private theorem box27141_13_gram17_run : box27141_13_gram16_left.bind (run row27141Orientation.signs 6 0x8493904393a460a46394a964) = box27141_13_gram17_run0 :=
  box27141_13_gram17_run0_eq

private def box27141_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram17_run0 0 0 1 6 (109242110007976) false).map Grid.toRows)
private def box27141_13_gram17_left : Option (Grid 12) := box27141_13_gram17_leftRows.map Grid.ofRows
private theorem box27141_13_gram17_left_eq : splitChild? row27141Orientation.signs box27141_13_gram17_run0 0 0 1 6 (109242110007976) false = box27141_13_gram17_left := by decide +kernel

private def box27141_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram17_run0 0 0 1 6 (109242110007976) true).map Grid.toRows)
private def box27141_13_gram17_right : Option (Grid 12) := box27141_13_gram17_rightRows.map Grid.ofRows
private theorem box27141_13_gram17_right_eq : splitChild? row27141Orientation.signs box27141_13_gram17_run0 0 0 1 6 (109242110007976) true = box27141_13_gram17_right := by decide +kernel

private def box27141_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram17_left.bind (run row27141Orientation.signs 8 0x64316490619063106094906460416031))).map Grid.toRows)
private def box27141_13_gram18_run0 : Option (Grid 12) := box27141_13_gram18_run0Rows.map Grid.ofRows
private theorem box27141_13_gram18_run0_eq : (box27141_13_gram17_left.bind (run row27141Orientation.signs 8 0x64316490619063106094906460416031)) = box27141_13_gram18_run0 := by decide +kernel

private theorem box27141_13_gram18_run : box27141_13_gram17_left.bind (run row27141Orientation.signs 8 0x64316490619063106094906460416031) = box27141_13_gram18_run0 :=
  box27141_13_gram18_run0_eq

def box27141_13_gram18 : Tree 12 := .close 8 0x64316490619063106094906460416031
private theorem box27141_13_gram18_checked : box27141_13_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram18_run (by decide +kernel)

private def box27141_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram17_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27141_13_gram19_run0 : Option (Grid 12) := box27141_13_gram19_run0Rows.map Grid.ofRows
private theorem box27141_13_gram19_run0_eq : (box27141_13_gram17_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_13_gram19_run0 := by decide +kernel

private theorem box27141_13_gram19_run : box27141_13_gram17_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_13_gram19_run0 :=
  box27141_13_gram19_run0_eq

private def box27141_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram19_run0 0 0 4 6 (-74796796630470) false).map Grid.toRows)
private def box27141_13_gram19_left : Option (Grid 12) := box27141_13_gram19_leftRows.map Grid.ofRows
private theorem box27141_13_gram19_left_eq : splitChild? row27141Orientation.signs box27141_13_gram19_run0 0 0 4 6 (-74796796630470) false = box27141_13_gram19_left := by decide +kernel

private def box27141_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram19_run0 0 0 4 6 (-74796796630470) true).map Grid.toRows)
private def box27141_13_gram19_right : Option (Grid 12) := box27141_13_gram19_rightRows.map Grid.ofRows
private theorem box27141_13_gram19_right_eq : splitChild? row27141Orientation.signs box27141_13_gram19_run0 0 0 4 6 (-74796796630470) true = box27141_13_gram19_right := by decide +kernel

private def box27141_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram19_left.bind (run row27141Orientation.signs 16 0x809154a398439143a364936490645361b0616031b06563a460a4639450616041))).map Grid.toRows)
private def box27141_13_gram20_run0 : Option (Grid 12) := box27141_13_gram20_run0Rows.map Grid.ofRows
private theorem box27141_13_gram20_run0_eq : (box27141_13_gram19_left.bind (run row27141Orientation.signs 16 0x809154a398439143a364936490645361b0616031b06563a460a4639450616041)) = box27141_13_gram20_run0 := by decide +kernel

private theorem box27141_13_gram20_run : box27141_13_gram19_left.bind (run row27141Orientation.signs 16 0x809154a398439143a364936490645361b0616031b06563a460a4639450616041) = box27141_13_gram20_run0 :=
  box27141_13_gram20_run0_eq

private def box27141_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram20_run0 0 0 1 6 (114781991998398) false).map Grid.toRows)
private def box27141_13_gram20_left : Option (Grid 12) := box27141_13_gram20_leftRows.map Grid.ofRows
private theorem box27141_13_gram20_left_eq : splitChild? row27141Orientation.signs box27141_13_gram20_run0 0 0 1 6 (114781991998398) false = box27141_13_gram20_left := by decide +kernel

private def box27141_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram20_run0 0 0 1 6 (114781991998398) true).map Grid.toRows)
private def box27141_13_gram20_right : Option (Grid 12) := box27141_13_gram20_rightRows.map Grid.ofRows
private theorem box27141_13_gram20_right_eq : splitChild? row27141Orientation.signs box27141_13_gram20_run0 0 0 1 6 (114781991998398) true = box27141_13_gram20_right := by decide +kernel

private def box27141_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram20_left.bind (run row27141Orientation.signs 28 0xa8768694a8638463a653763298b186b1b69153413250864073a6b1658694b65484635263a653865354615361526150616341604160312160))).map Grid.toRows)
private def box27141_13_gram21_run0 : Option (Grid 12) := box27141_13_gram21_run0Rows.map Grid.ofRows
private theorem box27141_13_gram21_run0_eq : (box27141_13_gram20_left.bind (run row27141Orientation.signs 28 0xa8768694a8638463a653763298b186b1b69153413250864073a6b1658694b65484635263a653865354615361526150616341604160312160)) = box27141_13_gram21_run0 := by decide +kernel

private theorem box27141_13_gram21_run : box27141_13_gram20_left.bind (run row27141Orientation.signs 28 0xa8768694a8638463a653763298b186b1b69153413250864073a6b1658694b65484635263a653865354615361526150616341604160312160) = box27141_13_gram21_run0 :=
  box27141_13_gram21_run0_eq

def box27141_13_gram21 : Tree 12 := .close 28 0xa8768694a8638463a653763298b186b1b69153413250864073a6b1658694b65484635263a653865354615361526150616341604160312160
private theorem box27141_13_gram21_checked : box27141_13_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram21_run (by decide +kernel)

private def box27141_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram20_right.bind (run row27141Orientation.signs 32 0xb084a25332a0b490a287a8618261869484638640869484638694846386948463b296869498b1b0915261a651a04150412160325092a6b165a164b691546153615261506160418631))).map Grid.toRows)
private def box27141_13_gram22_run0 : Option (Grid 12) := box27141_13_gram22_run0Rows.map Grid.ofRows
private theorem box27141_13_gram22_run0_eq : (box27141_13_gram20_right.bind (run row27141Orientation.signs 32 0xb084a25332a0b490a287a8618261869484638640869484638694846386948463b296869498b1b0915261a651a04150412160325092a6b165a164b691546153615261506160418631)) = box27141_13_gram22_run0 := by decide +kernel

private def box27141_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram22_run0.bind (run row27141Orientation.signs 4 0xb084a25332a0b490))).map Grid.toRows)
private def box27141_13_gram22_run32 : Option (Grid 12) := box27141_13_gram22_run32Rows.map Grid.ofRows
private theorem box27141_13_gram22_run32_eq : (box27141_13_gram22_run0.bind (run row27141Orientation.signs 4 0xb084a25332a0b490)) = box27141_13_gram22_run32 := by decide +kernel

private theorem box27141_13_gram22_run : box27141_13_gram20_right.bind (run row27141Orientation.signs 36 0xb084a25332a0b490a287a8618261869484638640869484638694846386948463b296869498b1b0915261a651a04150412160325092a6b165a164b691546153615261506160418631) = box27141_13_gram22_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0xb084a25332a0b490a287a8618261869484638640869484638694846386948463b296869498b1b0915261a651a04150412160325092a6b165a164b691546153615261506160418631 box27141_13_gram22_run0_eq (box27141_13_gram22_run32_eq)

private def box27141_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram22_run32 0 0 4 6 (-78162118382480) false).map Grid.toRows)
private def box27141_13_gram22_left : Option (Grid 12) := box27141_13_gram22_leftRows.map Grid.ofRows
private theorem box27141_13_gram22_left_eq : splitChild? row27141Orientation.signs box27141_13_gram22_run32 0 0 4 6 (-78162118382480) false = box27141_13_gram22_left := by decide +kernel

private def box27141_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_13_gram22_run32 0 0 4 6 (-78162118382480) true).map Grid.toRows)
private def box27141_13_gram22_right : Option (Grid 12) := box27141_13_gram22_rightRows.map Grid.ofRows
private theorem box27141_13_gram22_right_eq : splitChild? row27141Orientation.signs box27141_13_gram22_run32 0 0 4 6 (-78162118382480) true = box27141_13_gram22_right := by decide +kernel

private def box27141_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram22_left.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a263763298b18261862132a0ba9082a7a2877386b1a58694b084a9649064a8638463a2537632536182615261a65132a0ba90b4902160864073a663a460a4869463948094a964a364a164a06490646041))).map Grid.toRows)
private def box27141_13_gram23_run0 : Option (Grid 12) := box27141_13_gram23_run0Rows.map Grid.ofRows
private theorem box27141_13_gram23_run0_eq : (box27141_13_gram22_left.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a263763298b18261862132a0ba9082a7a2877386b1a58694b084a9649064a8638463a2537632536182615261a65132a0ba90b4902160864073a663a460a4869463948094a964a364a164a06490646041)) = box27141_13_gram23_run0 := by decide +kernel

private def box27141_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram23_run0.bind (run row27141Orientation.signs 29 0x32a882a732a7a2877386a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a263763298b18261862132a0ba9082a7))).map Grid.toRows)
private def box27141_13_gram23_run32 : Option (Grid 12) := box27141_13_gram23_run32Rows.map Grid.ofRows
private theorem box27141_13_gram23_run32_eq : (box27141_13_gram23_run0.bind (run row27141Orientation.signs 29 0x32a882a732a7a2877386a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a263763298b18261862132a0ba9082a7)) = box27141_13_gram23_run32 := by decide +kernel

private theorem box27141_13_gram23_run : box27141_13_gram22_left.bind (run row27141Orientation.signs 61 0x32a882a732a7a2877386a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a263763298b18261862132a0ba9082a7a2877386b1a58694b084a9649064a8638463a2537632536182615261a65132a0ba90b4902160864073a663a460a4869463948094a964a364a164a06490646041) = box27141_13_gram23_run32 :=
  run_from_eq row27141Orientation.signs 32 29 0x32a882a732a7a2877386a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a263763298b18261862132a0ba9082a7a2877386b1a58694b084a9649064a8638463a2537632536182615261a65132a0ba90b4902160864073a663a460a4869463948094a964a364a164a06490646041 box27141_13_gram23_run0_eq (box27141_13_gram23_run32_eq)

def box27141_13_gram23 : Tree 12 := .close 61 0x32a882a732a7a2877386a8768694a8638463a263763298b1862132a082a7a2877386b1a58694a8638463a263763298b18261862132a0ba9082a7a2877386b1a58694b084a9649064a8638463a2537632536182615261a65132a0ba90b4902160864073a663a460a4869463948094a964a364a164a06490646041
private theorem box27141_13_gram23_checked : box27141_13_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27141_13_gram23_run (by decide +kernel)

private def box27141_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram22_right.bind (run row27141Orientation.signs 32 0x32b882a7b3a5a863a263a6535361b261ba9021603250b6408640b165b0658694639480946094b084a964a36490648064b654846354635263a6535361506163416041b4908640))).map Grid.toRows)
private def box27141_13_gram24_run0 : Option (Grid 12) := box27141_13_gram24_run0Rows.map Grid.ofRows
private theorem box27141_13_gram24_run0_eq : (box27141_13_gram22_right.bind (run row27141Orientation.signs 32 0x32b882a7b3a5a863a263a6535361b261ba9021603250b6408640b165b0658694639480946094b084a964a36490648064b654846354635263a6535361506163416041b4908640)) = box27141_13_gram24_run0 := by decide +kernel

private def box27141_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram24_run0.bind (run row27141Orientation.signs 3 0x32b882a7b3a5))).map Grid.toRows)
private def box27141_13_gram24_run32 : Option (Grid 12) := box27141_13_gram24_run32Rows.map Grid.ofRows
private theorem box27141_13_gram24_run32_eq : (box27141_13_gram24_run0.bind (run row27141Orientation.signs 3 0x32b882a7b3a5)) = box27141_13_gram24_run32 := by decide +kernel

private theorem box27141_13_gram24_run : box27141_13_gram22_right.bind (run row27141Orientation.signs 35 0x32b882a7b3a5a863a263a6535361b261ba9021603250b6408640b165b0658694639480946094b084a964a36490648064b654846354635263a6535361506163416041b4908640) = box27141_13_gram24_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0x32b882a7b3a5a863a263a6535361b261ba9021603250b6408640b165b0658694639480946094b084a964a36490648064b654846354635263a6535361506163416041b4908640 box27141_13_gram24_run0_eq (box27141_13_gram24_run32_eq)

def box27141_13_gram24 : Tree 12 := .close 35 0x32b882a7b3a5a863a263a6535361b261ba9021603250b6408640b165b0658694639480946094b084a964a36490648064b654846354635263a6535361506163416041b4908640
private theorem box27141_13_gram24_checked : box27141_13_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram24_run (by decide +kernel)

def box27141_13_gram22 : Tree 12 := .split 36 0xb084a25332a0b490a287a8618261869484638640869484638694846386948463b296869498b1b0915261a651a04150412160325092a6b165a164b691546153615261506160418631 4 6 (-78162118382480) box27141_13_gram23 box27141_13_gram24
private theorem box27141_13_gram22_checked : box27141_13_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram22_run box27141_13_gram22_left_eq box27141_13_gram22_right_eq box27141_13_gram23_checked box27141_13_gram24_checked

def box27141_13_gram20 : Tree 12 := .split 16 0x809154a398439143a364936490645361b0616031b06563a460a4639450616041 1 6 (114781991998398) box27141_13_gram21 box27141_13_gram22
private theorem box27141_13_gram20_checked : box27141_13_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram20_run box27141_13_gram20_left_eq box27141_13_gram20_right_eq box27141_13_gram21_checked box27141_13_gram22_checked

private def box27141_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram19_right.bind (run row27141Orientation.signs 30 0x61b5b165b684b18486b184b1b691b481b4908640b165b684b084846386b1b691b49086409140b065869480949064b654846354638653506163416041))).map Grid.toRows)
private def box27141_13_gram25_run0 : Option (Grid 12) := box27141_13_gram25_run0Rows.map Grid.ofRows
private theorem box27141_13_gram25_run0_eq : (box27141_13_gram19_right.bind (run row27141Orientation.signs 30 0x61b5b165b684b18486b184b1b691b481b4908640b165b684b084846386b1b691b49086409140b065869480949064b654846354638653506163416041)) = box27141_13_gram25_run0 := by decide +kernel

private theorem box27141_13_gram25_run : box27141_13_gram19_right.bind (run row27141Orientation.signs 30 0x61b5b165b684b18486b184b1b691b481b4908640b165b684b084846386b1b691b49086409140b065869480949064b654846354638653506163416041) = box27141_13_gram25_run0 :=
  box27141_13_gram25_run0_eq

def box27141_13_gram25 : Tree 12 := .close 30 0x61b5b165b684b18486b184b1b691b481b4908640b165b684b084846386b1b691b49086409140b065869480949064b654846354638653506163416041
private theorem box27141_13_gram25_checked : box27141_13_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram25_run (by decide +kernel)

def box27141_13_gram19 : Tree 12 := .split 1 0xb691 4 6 (-74796796630470) box27141_13_gram20 box27141_13_gram25
private theorem box27141_13_gram19_checked : box27141_13_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram19_run box27141_13_gram19_left_eq box27141_13_gram19_right_eq box27141_13_gram20_checked box27141_13_gram25_checked

def box27141_13_gram17 : Tree 12 := .split 6 0x8493904393a460a46394a964 1 6 (109242110007976) box27141_13_gram18 box27141_13_gram19
private theorem box27141_13_gram17_checked : box27141_13_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram17_run box27141_13_gram17_left_eq box27141_13_gram17_right_eq box27141_13_gram18_checked box27141_13_gram19_checked

private def box27141_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram16_right.bind (run row27141Orientation.signs 32 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a364906484635263a6536143546153615261506163412160b6408640b41090a6b0658694a964a064b65484635463614390436043536150616041869463948463865360436341))).map Grid.toRows)
private def box27141_13_gram26_run0 : Option (Grid 12) := box27141_13_gram26_run0Rows.map Grid.ofRows
private theorem box27141_13_gram26_run0_eq : (box27141_13_gram16_right.bind (run row27141Orientation.signs 32 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a364906484635263a6536143546153615261506163412160b6408640b41090a6b0658694a964a064b65484635463614390436043536150616041869463948463865360436341)) = box27141_13_gram26_run0 := by decide +kernel

private def box27141_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram26_run0.bind (run row27141Orientation.signs 32 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a36490648463))).map Grid.toRows)
private def box27141_13_gram26_run32 : Option (Grid 12) := box27141_13_gram26_run32Rows.map Grid.ofRows
private theorem box27141_13_gram26_run32_eq : (box27141_13_gram26_run0.bind (run row27141Orientation.signs 32 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a36490648463)) = box27141_13_gram26_run32 := by decide +kernel

private def box27141_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram26_run32.bind (run row27141Orientation.signs 11 0x638286b1b691b6818261864121606140631086b981b9))).map Grid.toRows)
private def box27141_13_gram26_run64 : Option (Grid 12) := box27141_13_gram26_run64Rows.map Grid.ofRows
private theorem box27141_13_gram26_run64_eq : (box27141_13_gram26_run32.bind (run row27141Orientation.signs 11 0x638286b1b691b6818261864121606140631086b981b9)) = box27141_13_gram26_run64 := by decide +kernel

private theorem box27141_13_gram26_run : box27141_13_gram16_right.bind (run row27141Orientation.signs 75 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a364906484635263a6536143546153615261506163412160b6408640b41090a6b0658694a964a064b65484635463614390436043536150616041869463948463865360436341) = box27141_13_gram26_run64 :=
  run_from_eq row27141Orientation.signs 32 43 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a364906484635263a6536143546153615261506163412160b6408640b41090a6b0658694a964a064b65484635463614390436043536150616041869463948463865360436341 box27141_13_gram26_run0_eq (run_from_eq row27141Orientation.signs 32 11 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a36490648463 box27141_13_gram26_run32_eq (box27141_13_gram26_run64_eq))

def box27141_13_gram26 : Tree 12 := .close 75 0x638286b1b691b6818261864121606140631086b981b960b982a7b165b6846184b084a26491648064a86384634263a65398b186b1b691864163415341b690b4904260325098409140b096b16580946094a364906484635263a6536143546153615261506163412160b6408640b41090a6b0658694a964a064b65484635463614390436043536150616041869463948463865360436341
private theorem box27141_13_gram26_checked : box27141_13_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram26_run (by decide +kernel)

def box27141_13_gram16 : Tree 12 := .split 1 0x86b9 4 6 (-68066153126450) box27141_13_gram17 box27141_13_gram26
private theorem box27141_13_gram16_checked : box27141_13_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram16_run box27141_13_gram16_left_eq box27141_13_gram16_right_eq box27141_13_gram17_checked box27141_13_gram26_checked

def box27141_13_gram14 : Tree 12 := .split 6 0x6394a04193a463a4a194a964 1 6 (98162346027132) box27141_13_gram15 box27141_13_gram16
private theorem box27141_13_gram14_checked : box27141_13_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram14_run box27141_13_gram14_left_eq box27141_13_gram14_right_eq box27141_13_gram15_checked box27141_13_gram16_checked

private def box27141_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram13_right.bind (run row27141Orientation.signs 29 0xb064b041b4808430b410b0648064846386b1b6406340b41060b4b06484a3a861b640b41086b9b061b640b0655061604186316043634163a1a164))).map Grid.toRows)
private def box27141_13_gram27_run0 : Option (Grid 12) := box27141_13_gram27_run0Rows.map Grid.ofRows
private theorem box27141_13_gram27_run0_eq : (box27141_13_gram13_right.bind (run row27141Orientation.signs 29 0xb064b041b4808430b410b0648064846386b1b6406340b41060b4b06484a3a861b640b41086b9b061b640b0655061604186316043634163a1a164)) = box27141_13_gram27_run0 := by decide +kernel

private theorem box27141_13_gram27_run : box27141_13_gram13_right.bind (run row27141Orientation.signs 29 0xb064b041b4808430b410b0648064846386b1b6406340b41060b4b06484a3a861b640b41086b9b061b640b0655061604186316043634163a1a164) = box27141_13_gram27_run0 :=
  box27141_13_gram27_run0_eq

def box27141_13_gram27 : Tree 12 := .close 29 0xb064b041b4808430b410b0648064846386b1b6406340b41060b4b06484a3a861b640b41086b9b061b640b0655061604186316043634163a1a164
private theorem box27141_13_gram27_checked : box27141_13_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram27_run (by decide +kernel)

def box27141_13_gram13 : Tree 12 := .split 1 0xb691 4 6 (-54604866118409) box27141_13_gram14 box27141_13_gram27
private theorem box27141_13_gram13_checked : box27141_13_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram13_run box27141_13_gram13_left_eq box27141_13_gram13_right_eq box27141_13_gram14_checked box27141_13_gram27_checked

def box27141_13_gram11 : Tree 12 := .split 0 0x0 1 6 (76002818065444) box27141_13_gram12 box27141_13_gram13
private theorem box27141_13_gram11_checked : box27141_13_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_13_gram11_run box27141_13_gram11_left_eq box27141_13_gram11_right_eq box27141_13_gram12_checked box27141_13_gram13_checked

def box27141_13_gram1 : Tree 12 := .split 0 0x0 4 6 (-81527440134490) box27141_13_gram2 box27141_13_gram11
theorem box27141_13_gram1_checked : box27141_13_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_13_gram1_run box27141_13_gram1_left_eq box27141_13_gram1_right_eq box27141_13_gram2_checked box27141_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

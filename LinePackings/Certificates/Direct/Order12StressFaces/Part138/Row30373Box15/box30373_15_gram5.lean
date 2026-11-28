module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

/-! # Gram checks for row 30373 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram3_right.bind (run row30373Orientation.signs 2 0x91809210))).map Grid.toRows)
private def box30373_15_gram5_run0 : Option (Grid 12) := box30373_15_gram5_run0Rows.map Grid.ofRows
private theorem box30373_15_gram5_run0_eq : (box30373_15_gram3_right.bind (run row30373Orientation.signs 2 0x91809210)) = box30373_15_gram5_run0 := by decide +kernel

private theorem box30373_15_gram5_run : box30373_15_gram3_right.bind (run row30373Orientation.signs 2 0x91809210) = box30373_15_gram5_run0 :=
  box30373_15_gram5_run0_eq

private def box30373_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram5_run0 0 0 0 5 (95451128739843) false).map Grid.toRows)
private def box30373_15_gram5_left : Option (Grid 12) := box30373_15_gram5_leftRows.map Grid.ofRows
private theorem box30373_15_gram5_left_eq : splitChild? row30373Orientation.signs box30373_15_gram5_run0 0 0 0 5 (95451128739843) false = box30373_15_gram5_left := by decide +kernel

private def box30373_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram5_run0 0 0 0 5 (95451128739843) true).map Grid.toRows)
private def box30373_15_gram5_right : Option (Grid 12) := box30373_15_gram5_rightRows.map Grid.ofRows
private theorem box30373_15_gram5_right_eq : splitChild? row30373Orientation.signs box30373_15_gram5_run0 0 0 0 5 (95451128739843) true = box30373_15_gram5_right := by decide +kernel

private def box30373_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram5_left.bind (run row30373Orientation.signs 27 0x80736072b062703272858253405154904091913031203210b29731509230312031523250841082103210705331909150315021509530))).map Grid.toRows)
private def box30373_15_gram6_run0 : Option (Grid 12) := box30373_15_gram6_run0Rows.map Grid.ofRows
private theorem box30373_15_gram6_run0_eq : (box30373_15_gram5_left.bind (run row30373Orientation.signs 27 0x80736072b062703272858253405154904091913031203210b29731509230312031523250841082103210705331909150315021509530)) = box30373_15_gram6_run0 := by decide +kernel

private theorem box30373_15_gram6_run : box30373_15_gram5_left.bind (run row30373Orientation.signs 27 0x80736072b062703272858253405154904091913031203210b29731509230312031523250841082103210705331909150315021509530) = box30373_15_gram6_run0 :=
  box30373_15_gram6_run0_eq

private def box30373_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram6_run0 0 0 0 9 (117445757120651) false).map Grid.toRows)
private def box30373_15_gram6_left : Option (Grid 12) := box30373_15_gram6_leftRows.map Grid.ofRows
private theorem box30373_15_gram6_left_eq : splitChild? row30373Orientation.signs box30373_15_gram6_run0 0 0 0 9 (117445757120651) false = box30373_15_gram6_left := by decide +kernel

private def box30373_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram6_run0 0 0 0 9 (117445757120651) true).map Grid.toRows)
private def box30373_15_gram6_right : Option (Grid 12) := box30373_15_gram6_rightRows.map Grid.ofRows
private theorem box30373_15_gram6_right_eq : splitChild? row30373Orientation.signs box30373_15_gram6_run0 0 0 0 9 (117445757120651) true = box30373_15_gram6_right := by decide +kernel

private def box30373_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram6_left.bind (run row30373Orientation.signs 32 0xb297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b09760b5b062b780b58060b5b062b58060b5b062b58060b56582b062b580b29786b2b062849092b7b297b097978398539532405154909230))).map Grid.toRows)
private def box30373_15_gram7_run0 : Option (Grid 12) := box30373_15_gram7_run0Rows.map Grid.ofRows
private theorem box30373_15_gram7_run0_eq : (box30373_15_gram6_left.bind (run row30373Orientation.signs 32 0xb297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b09760b5b062b780b58060b5b062b58060b5b062b58060b56582b062b580b29786b2b062849092b7b297b097978398539532405154909230)) = box30373_15_gram7_run0 := by decide +kernel

private def box30373_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram7_run0.bind (run row30373Orientation.signs 17 0xb297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b097))).map Grid.toRows)
private def box30373_15_gram7_run32 : Option (Grid 12) := box30373_15_gram7_run32Rows.map Grid.ofRows
private theorem box30373_15_gram7_run32_eq : (box30373_15_gram7_run0.bind (run row30373Orientation.signs 17 0xb297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b097)) = box30373_15_gram7_run32 := by decide +kernel

private theorem box30373_15_gram7_run : box30373_15_gram6_left.bind (run row30373Orientation.signs 49 0xb297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b09760b5b062b780b58060b5b062b58060b5b062b58060b56582b062b580b29786b2b062849092b7b297b097978398539532405154909230) = box30373_15_gram7_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0xb297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b09760b5b062b780b58060b5b062b58060b5b062b58060b56582b062b580b29786b2b062849092b7b297b097978398539532405154909230 box30373_15_gram7_run0_eq (box30373_15_gram7_run32_eq)

private def box30373_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram7_run32 0 0 0 5 (84558548035263) false).map Grid.toRows)
private def box30373_15_gram7_left : Option (Grid 12) := box30373_15_gram7_leftRows.map Grid.ofRows
private theorem box30373_15_gram7_left_eq : splitChild? row30373Orientation.signs box30373_15_gram7_run32 0 0 0 5 (84558548035263) false = box30373_15_gram7_left := by decide +kernel

private def box30373_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram7_run32 0 0 0 5 (84558548035263) true).map Grid.toRows)
private def box30373_15_gram7_right : Option (Grid 12) := box30373_15_gram7_rightRows.map Grid.ofRows
private theorem box30373_15_gram7_right_eq : splitChild? row30373Orientation.signs box30373_15_gram7_run32 0 0 0 5 (84558548035263) true = box30373_15_gram7_right := by decide +kernel

private def box30373_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram7_left.bind (run row30373Orientation.signs 5 0x31203275723070533150))).map Grid.toRows)
private def box30373_15_gram8_run0 : Option (Grid 12) := box30373_15_gram8_run0Rows.map Grid.ofRows
private theorem box30373_15_gram8_run0_eq : (box30373_15_gram7_left.bind (run row30373Orientation.signs 5 0x31203275723070533150)) = box30373_15_gram8_run0 := by decide +kernel

private theorem box30373_15_gram8_run : box30373_15_gram7_left.bind (run row30373Orientation.signs 5 0x31203275723070533150) = box30373_15_gram8_run0 :=
  box30373_15_gram8_run0_eq

def box30373_15_gram8 : Tree 12 := .close 5 0x31203275723070533150
private theorem box30373_15_gram8_checked : box30373_15_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram8_run (by decide +kernel)

private def box30373_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram7_right.bind (run row30373Orientation.signs 32 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184b172b062ba818490b780b180718081509230913092b7b297b0977285a184978398538253715380537053b172b06240515490b780325081507150315021509530))).map Grid.toRows)
private def box30373_15_gram9_run0 : Option (Grid 12) := box30373_15_gram9_run0Rows.map Grid.ofRows
private theorem box30373_15_gram9_run0_eq : (box30373_15_gram7_right.bind (run row30373Orientation.signs 32 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184b172b062ba818490b780b180718081509230913092b7b297b0977285a184978398538253715380537053b172b06240515490b780325081507150315021509530)) = box30373_15_gram9_run0 := by decide +kernel

private def box30373_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram9_run0.bind (run row30373Orientation.signs 32 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184))).map Grid.toRows)
private def box30373_15_gram9_run32 : Option (Grid 12) := box30373_15_gram9_run32Rows.map Grid.ofRows
private theorem box30373_15_gram9_run32_eq : (box30373_15_gram9_run0.bind (run row30373Orientation.signs 32 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184)) = box30373_15_gram9_run32 := by decide +kernel

private def box30373_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram9_run32.bind (run row30373Orientation.signs 14 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871))).map Grid.toRows)
private def box30373_15_gram9_run64 : Option (Grid 12) := box30373_15_gram9_run64Rows.map Grid.ofRows
private theorem box30373_15_gram9_run64_eq : (box30373_15_gram9_run32.bind (run row30373Orientation.signs 14 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871)) = box30373_15_gram9_run64 := by decide +kernel

private theorem box30373_15_gram9_run : box30373_15_gram7_right.bind (run row30373Orientation.signs 78 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184b172b062ba818490b780b180718081509230913092b7b297b0977285a184978398538253715380537053b172b06240515490b780325081507150315021509530) = box30373_15_gram9_run64 :=
  run_from_eq row30373Orientation.signs 32 46 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184b172b062ba818490b780b180718081509230913092b7b297b0977285a184978398538253715380537053b172b06240515490b780325081507150315021509530 box30373_15_gram9_run0_eq (run_from_eq row30373Orientation.signs 32 14 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184 box30373_15_gram9_run32_eq (box30373_15_gram9_run64_eq))

def box30373_15_gram9 : Tree 12 := .close 78 0xb2a6ba81a271b180a180a870b297b097a194a972b172a072a081a871b78092b7b097a2b6a194ba72a972ba62b062b78092b7b297b097a2b6ba72ba62b062b78092b7b297b097a2b6ba62b062ba81b780b18092b7b297b097a2b6a184b172b062ba818490b780b180718081509230913092b7b297b0977285a184978398538253715380537053b172b06240515490b780325081507150315021509530
private theorem box30373_15_gram9_checked : box30373_15_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram9_run (by decide +kernel)

def box30373_15_gram7 : Tree 12 := .split 49 0xb297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b097b062b78092b7b297b09760b5b062b780b58060b5b062b58060b5b062b58060b56582b062b580b29786b2b062849092b7b297b097978398539532405154909230 0 5 (84558548035263) box30373_15_gram8 box30373_15_gram9
private theorem box30373_15_gram7_checked : box30373_15_gram7.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram7_run box30373_15_gram7_left_eq box30373_15_gram7_right_eq box30373_15_gram8_checked box30373_15_gram9_checked

private def box30373_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram6_right.bind (run row30373Orientation.signs 1 0x4390))).map Grid.toRows)
private def box30373_15_gram10_run0 : Option (Grid 12) := box30373_15_gram10_run0Rows.map Grid.ofRows
private theorem box30373_15_gram10_run0_eq : (box30373_15_gram6_right.bind (run row30373Orientation.signs 1 0x4390)) = box30373_15_gram10_run0 := by decide +kernel

private theorem box30373_15_gram10_run : box30373_15_gram6_right.bind (run row30373Orientation.signs 1 0x4390) = box30373_15_gram10_run0 :=
  box30373_15_gram10_run0_eq

private def box30373_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram10_run0 0 0 0 5 (84558548035263) false).map Grid.toRows)
private def box30373_15_gram10_left : Option (Grid 12) := box30373_15_gram10_leftRows.map Grid.ofRows
private theorem box30373_15_gram10_left_eq : splitChild? row30373Orientation.signs box30373_15_gram10_run0 0 0 0 5 (84558548035263) false = box30373_15_gram10_left := by decide +kernel

private def box30373_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram10_run0 0 0 0 5 (84558548035263) true).map Grid.toRows)
private def box30373_15_gram10_right : Option (Grid 12) := box30373_15_gram10_rightRows.map Grid.ofRows
private theorem box30373_15_gram10_right_eq : splitChild? row30373Orientation.signs box30373_15_gram10_run0 0 0 0 5 (84558548035263) true = box30373_15_gram10_right := by decide +kernel

private def box30373_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram10_left.bind (run row30373Orientation.signs 5 0x31203275723070533150))).map Grid.toRows)
private def box30373_15_gram11_run0 : Option (Grid 12) := box30373_15_gram11_run0Rows.map Grid.ofRows
private theorem box30373_15_gram11_run0_eq : (box30373_15_gram10_left.bind (run row30373Orientation.signs 5 0x31203275723070533150)) = box30373_15_gram11_run0 := by decide +kernel

private theorem box30373_15_gram11_run : box30373_15_gram10_left.bind (run row30373Orientation.signs 5 0x31203275723070533150) = box30373_15_gram11_run0 :=
  box30373_15_gram11_run0_eq

def box30373_15_gram11 : Tree 12 := .close 5 0x31203275723070533150
private theorem box30373_15_gram11_checked : box30373_15_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram11_run (by decide +kernel)

private def box30373_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram10_right.bind (run row30373Orientation.signs 32 0xb097b062b780b297b097b062b78060b5b062b297b09760b5978398536582b0729532a0814051b780b580718081509230b097728597839853925382537153805370535432423154903250315021509530))).map Grid.toRows)
private def box30373_15_gram12_run0 : Option (Grid 12) := box30373_15_gram12_run0Rows.map Grid.ofRows
private theorem box30373_15_gram12_run0_eq : (box30373_15_gram10_right.bind (run row30373Orientation.signs 32 0xb097b062b780b297b097b062b78060b5b062b297b09760b5978398536582b0729532a0814051b780b580718081509230b097728597839853925382537153805370535432423154903250315021509530)) = box30373_15_gram12_run0 := by decide +kernel

private def box30373_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram12_run0.bind (run row30373Orientation.signs 8 0xb097b062b780b297b097b062b78060b5))).map Grid.toRows)
private def box30373_15_gram12_run32 : Option (Grid 12) := box30373_15_gram12_run32Rows.map Grid.ofRows
private theorem box30373_15_gram12_run32_eq : (box30373_15_gram12_run0.bind (run row30373Orientation.signs 8 0xb097b062b780b297b097b062b78060b5)) = box30373_15_gram12_run32 := by decide +kernel

private theorem box30373_15_gram12_run : box30373_15_gram10_right.bind (run row30373Orientation.signs 40 0xb097b062b780b297b097b062b78060b5b062b297b09760b5978398536582b0729532a0814051b780b580718081509230b097728597839853925382537153805370535432423154903250315021509530) = box30373_15_gram12_run32 :=
  run_from_eq row30373Orientation.signs 32 8 0xb097b062b780b297b097b062b78060b5b062b297b09760b5978398536582b0729532a0814051b780b580718081509230b097728597839853925382537153805370535432423154903250315021509530 box30373_15_gram12_run0_eq (box30373_15_gram12_run32_eq)

private def box30373_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram12_run32 0 0 0 9 (124028109548844) false).map Grid.toRows)
private def box30373_15_gram12_left : Option (Grid 12) := box30373_15_gram12_leftRows.map Grid.ofRows
private theorem box30373_15_gram12_left_eq : splitChild? row30373Orientation.signs box30373_15_gram12_run32 0 0 0 9 (124028109548844) false = box30373_15_gram12_left := by decide +kernel

private def box30373_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram12_run32 0 0 0 9 (124028109548844) true).map Grid.toRows)
private def box30373_15_gram12_right : Option (Grid 12) := box30373_15_gram12_rightRows.map Grid.ofRows
private theorem box30373_15_gram12_right_eq : splitChild? row30373Orientation.signs box30373_15_gram12_run32 0 0 0 9 (124028109548844) true = box30373_15_gram12_right := by decide +kernel

private def box30373_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram12_left.bind (run row30373Orientation.signs 32 0xa3213120321021a7a2b6b2a6a194a972a372a172ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b18092b7b297b097a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b062ba81b780b18092b7b297b09760b5a18497839853b1728490b780953092309130))).map Grid.toRows)
private def box30373_15_gram13_run0 : Option (Grid 12) := box30373_15_gram13_run0Rows.map Grid.ofRows
private theorem box30373_15_gram13_run0_eq : (box30373_15_gram12_left.bind (run row30373Orientation.signs 32 0xa3213120321021a7a2b6b2a6a194a972a372a172ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b18092b7b297b097a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b062ba81b780b18092b7b297b09760b5a18497839853b1728490b780953092309130)) = box30373_15_gram13_run0 := by decide +kernel

private def box30373_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram13_run0.bind (run row30373Orientation.signs 24 0xa3213120321021a7a2b6b2a6a194a972a372a172ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780))).map Grid.toRows)
private def box30373_15_gram13_run32 : Option (Grid 12) := box30373_15_gram13_run32Rows.map Grid.ofRows
private theorem box30373_15_gram13_run32_eq : (box30373_15_gram13_run0.bind (run row30373Orientation.signs 24 0xa3213120321021a7a2b6b2a6a194a972a372a172ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780)) = box30373_15_gram13_run32 := by decide +kernel

private theorem box30373_15_gram13_run : box30373_15_gram12_left.bind (run row30373Orientation.signs 56 0xa3213120321021a7a2b6b2a6a194a972a372a172ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b18092b7b297b097a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b062ba81b780b18092b7b297b09760b5a18497839853b1728490b780953092309130) = box30373_15_gram13_run32 :=
  run_from_eq row30373Orientation.signs 32 24 0xa3213120321021a7a2b6b2a6a194a972a372a172ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b18092b7b297b097a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b062ba81b780b18092b7b297b09760b5a18497839853b1728490b780953092309130 box30373_15_gram13_run0_eq (box30373_15_gram13_run32_eq)

def box30373_15_gram13 : Tree 12 := .close 56 0xa3213120321021a7a2b6b2a6a194a972a372a172ba62ba81a871a271b180b297b097a2b6a194a972b172ba62ba71b780b18092b7b297b097a2b6a194ba72a972b172ba62b78092b7b297b097a2b6b062ba81b780b18092b7b297b09760b5a18497839853b1728490b780953092309130
private theorem box30373_15_gram13_checked : box30373_15_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram13_run (by decide +kernel)

private def box30373_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram12_right.bind (run row30373Orientation.signs 32 0xa13232a1a2313120321021a7a2b6b2a6a194a972a372ba62a942ba81a871a271b180b297b097a2b6a194a972ba62ba71b780b180b297b097a2b6a194a972ba81ba71b780b180a970b097a2b6a184a0848490ba80b780b097a084978398539253b172405184905490b78095309130))).map Grid.toRows)
private def box30373_15_gram14_run0 : Option (Grid 12) := box30373_15_gram14_run0Rows.map Grid.ofRows
private theorem box30373_15_gram14_run0_eq : (box30373_15_gram12_right.bind (run row30373Orientation.signs 32 0xa13232a1a2313120321021a7a2b6b2a6a194a972a372ba62a942ba81a871a271b180b297b097a2b6a194a972ba62ba71b780b180b297b097a2b6a194a972ba81ba71b780b180a970b097a2b6a184a0848490ba80b780b097a084978398539253b172405184905490b78095309130)) = box30373_15_gram14_run0 := by decide +kernel

private def box30373_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram14_run0.bind (run row30373Orientation.signs 23 0xa13232a1a2313120321021a7a2b6b2a6a194a972a372ba62a942ba81a871a271b180b297b097a2b6a194a972ba62))).map Grid.toRows)
private def box30373_15_gram14_run32 : Option (Grid 12) := box30373_15_gram14_run32Rows.map Grid.ofRows
private theorem box30373_15_gram14_run32_eq : (box30373_15_gram14_run0.bind (run row30373Orientation.signs 23 0xa13232a1a2313120321021a7a2b6b2a6a194a972a372ba62a942ba81a871a271b180b297b097a2b6a194a972ba62)) = box30373_15_gram14_run32 := by decide +kernel

private theorem box30373_15_gram14_run : box30373_15_gram12_right.bind (run row30373Orientation.signs 55 0xa13232a1a2313120321021a7a2b6b2a6a194a972a372ba62a942ba81a871a271b180b297b097a2b6a194a972ba62ba71b780b180b297b097a2b6a194a972ba81ba71b780b180a970b097a2b6a184a0848490ba80b780b097a084978398539253b172405184905490b78095309130) = box30373_15_gram14_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0xa13232a1a2313120321021a7a2b6b2a6a194a972a372ba62a942ba81a871a271b180b297b097a2b6a194a972ba62ba71b780b180b297b097a2b6a194a972ba81ba71b780b180a970b097a2b6a184a0848490ba80b780b097a084978398539253b172405184905490b78095309130 box30373_15_gram14_run0_eq (box30373_15_gram14_run32_eq)

def box30373_15_gram14 : Tree 12 := .close 55 0xa13232a1a2313120321021a7a2b6b2a6a194a972a372ba62a942ba81a871a271b180b297b097a2b6a194a972ba62ba71b780b180b297b097a2b6a194a972ba81ba71b780b180a970b097a2b6a184a0848490ba80b780b097a084978398539253b172405184905490b78095309130
private theorem box30373_15_gram14_checked : box30373_15_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram14_run (by decide +kernel)

def box30373_15_gram12 : Tree 12 := .split 40 0xb097b062b780b297b097b062b78060b5b062b297b09760b5978398536582b0729532a0814051b780b580718081509230b097728597839853925382537153805370535432423154903250315021509530 0 9 (124028109548844) box30373_15_gram13 box30373_15_gram14
private theorem box30373_15_gram12_checked : box30373_15_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram12_run box30373_15_gram12_left_eq box30373_15_gram12_right_eq box30373_15_gram13_checked box30373_15_gram14_checked

def box30373_15_gram10 : Tree 12 := .split 1 0x4390 0 5 (84558548035263) box30373_15_gram11 box30373_15_gram12
private theorem box30373_15_gram10_checked : box30373_15_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram10_run box30373_15_gram10_left_eq box30373_15_gram10_right_eq box30373_15_gram11_checked box30373_15_gram12_checked

def box30373_15_gram6 : Tree 12 := .split 27 0x80736072b062703272858253405154904091913031203210b29731509230312031523250841082103210705331909150315021509530 0 9 (117445757120651) box30373_15_gram7 box30373_15_gram10
private theorem box30373_15_gram6_checked : box30373_15_gram6.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram6_run box30373_15_gram6_left_eq box30373_15_gram6_right_eq box30373_15_gram7_checked box30373_15_gram10_checked

private def box30373_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram5_right.bind (run row30373Orientation.signs 28 0xb0724051549092b7b29772858253405154909270327084107285825340913270825091308210b09797838073985370539150315021509530))).map Grid.toRows)
private def box30373_15_gram15_run0 : Option (Grid 12) := box30373_15_gram15_run0Rows.map Grid.ofRows
private theorem box30373_15_gram15_run0_eq : (box30373_15_gram5_right.bind (run row30373Orientation.signs 28 0xb0724051549092b7b29772858253405154909270327084107285825340913270825091308210b09797838073985370539150315021509530)) = box30373_15_gram15_run0 := by decide +kernel

private theorem box30373_15_gram15_run : box30373_15_gram5_right.bind (run row30373Orientation.signs 28 0xb0724051549092b7b29772858253405154909270327084107285825340913270825091308210b09797838073985370539150315021509530) = box30373_15_gram15_run0 :=
  box30373_15_gram15_run0_eq

private def box30373_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram15_run0 0 0 0 9 (117445757120651) false).map Grid.toRows)
private def box30373_15_gram15_left : Option (Grid 12) := box30373_15_gram15_leftRows.map Grid.ofRows
private theorem box30373_15_gram15_left_eq : splitChild? row30373Orientation.signs box30373_15_gram15_run0 0 0 0 9 (117445757120651) false = box30373_15_gram15_left := by decide +kernel

private def box30373_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram15_run0 0 0 0 9 (117445757120651) true).map Grid.toRows)
private def box30373_15_gram15_right : Option (Grid 12) := box30373_15_gram15_rightRows.map Grid.ofRows
private theorem box30373_15_gram15_right_eq : splitChild? row30373Orientation.signs box30373_15_gram15_run0 0 0 0 9 (117445757120651) true = box30373_15_gram15_right := by decide +kernel

private def box30373_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram15_left.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a18497838073985382537153b172b152b0524051849054907190b780b5809250325091508150315021509530b297b0977285809370935093978398538253405154903290319092509530))).map Grid.toRows)
private def box30373_15_gram16_run0 : Option (Grid 12) := box30373_15_gram16_run0Rows.map Grid.ofRows
private theorem box30373_15_gram16_run0_eq : (box30373_15_gram15_left.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a18497838073985382537153b172b152b0524051849054907190b780b5809250325091508150315021509530b297b0977285809370935093978398538253405154903290319092509530)) = box30373_15_gram16_run0 := by decide +kernel

private def box30373_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram16_run0.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a1849783807398538253))).map Grid.toRows)
private def box30373_15_gram16_run32 : Option (Grid 12) := box30373_15_gram16_run32Rows.map Grid.ofRows
private theorem box30373_15_gram16_run32_eq : (box30373_15_gram16_run0.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a1849783807398538253)) = box30373_15_gram16_run32 := by decide +kernel

private def box30373_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram16_run32.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780))).map Grid.toRows)
private def box30373_15_gram16_run64 : Option (Grid 12) := box30373_15_gram16_run64Rows.map Grid.ofRows
private theorem box30373_15_gram16_run64_eq : (box30373_15_gram16_run32.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780)) = box30373_15_gram16_run64 := by decide +kernel

private def box30373_15_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram16_run64.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084))).map Grid.toRows)
private def box30373_15_gram16_run96 : Option (Grid 12) := box30373_15_gram16_run96Rows.map Grid.ofRows
private theorem box30373_15_gram16_run96_eq : (box30373_15_gram16_run64.bind (run row30373Orientation.signs 32 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084)) = box30373_15_gram16_run96 := by decide +kernel

private def box30373_15_gram16_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram16_run96.bind (run row30373Orientation.signs 18 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a186))).map Grid.toRows)
private def box30373_15_gram16_run128 : Option (Grid 12) := box30373_15_gram16_run128Rows.map Grid.ofRows
private theorem box30373_15_gram16_run128_eq : (box30373_15_gram16_run96.bind (run row30373Orientation.signs 18 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a186)) = box30373_15_gram16_run128 := by decide +kernel

private theorem box30373_15_gram16_run : box30373_15_gram15_left.bind (run row30373Orientation.signs 146 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a18497838073985382537153b172b152b0524051849054907190b780b5809250325091508150315021509530b297b0977285809370935093978398538253405154903290319092509530) = box30373_15_gram16_run128 :=
  run_from_eq row30373Orientation.signs 32 114 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a18497838073985382537153b172b152b0524051849054907190b780b5809250325091508150315021509530b297b0977285809370935093978398538253405154903290319092509530 box30373_15_gram16_run0_eq (run_from_eq row30373Orientation.signs 32 82 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a1849783807398538253 box30373_15_gram16_run32_eq (run_from_eq row30373Orientation.signs 32 50 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780 box30373_15_gram16_run64_eq (run_from_eq row30373Orientation.signs 32 18 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084 box30373_15_gram16_run96_eq (box30373_15_gram16_run128_eq))))

def box30373_15_gram16 : Tree 12 := .close 146 0x219591a4a972a172716276a1a271718092508150215095309520612061a892b7a2b6a1867285a19450939783985382537153805360b276a2a972ba6286b1b780b180ba70925032508150315021509530913095209120612092b7b297b097a2b67285a084509397839853825360b2ba72b172b072a072ba62405184905490b7803250315021509530952092b7b297b097a2b65093b072ba62ba814081405184905490b780b1809270952092b7b297b097a2b660b57285a184825365b2b172b072ba8140818490b780b580b18092708150321092b7b297b0977285a18497838073985382537153b172b152b0524051849054907190b780b5809250325091508150315021509530b297b0977285809370935093978398538253405154903290319092509530
private theorem box30373_15_gram16_checked : box30373_15_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram16_run (by decide +kernel)

private def box30373_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram15_right.bind (run row30373Orientation.signs 15 0x92b7b072b780b0727285825332503210b297b097a1948093439031909150))).map Grid.toRows)
private def box30373_15_gram17_run0 : Option (Grid 12) := box30373_15_gram17_run0Rows.map Grid.ofRows
private theorem box30373_15_gram17_run0_eq : (box30373_15_gram15_right.bind (run row30373Orientation.signs 15 0x92b7b072b780b0727285825332503210b297b097a1948093439031909150)) = box30373_15_gram17_run0 := by decide +kernel

private theorem box30373_15_gram17_run : box30373_15_gram15_right.bind (run row30373Orientation.signs 15 0x92b7b072b780b0727285825332503210b297b097a1948093439031909150) = box30373_15_gram17_run0 :=
  box30373_15_gram17_run0_eq

private def box30373_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram17_run0 0 0 0 5 (106343709444423) false).map Grid.toRows)
private def box30373_15_gram17_left : Option (Grid 12) := box30373_15_gram17_leftRows.map Grid.ofRows
private theorem box30373_15_gram17_left_eq : splitChild? row30373Orientation.signs box30373_15_gram17_run0 0 0 0 5 (106343709444423) false = box30373_15_gram17_left := by decide +kernel

private def box30373_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram17_run0 0 0 0 5 (106343709444423) true).map Grid.toRows)
private def box30373_15_gram17_right : Option (Grid 12) := box30373_15_gram17_rightRows.map Grid.ofRows
private theorem box30373_15_gram17_right_eq : splitChild? row30373Orientation.signs box30373_15_gram17_run0 0 0 0 5 (106343709444423) true = box30373_15_gram17_right := by decide +kernel

private def box30373_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram17_left.bind (run row30373Orientation.signs 32 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490ba80b78092b7b297b0974392b072a072a0814031b780718092708150913092b7b297b09772859783985382537153805370534392423192503250315021509530))).map Grid.toRows)
private def box30373_15_gram18_run0 : Option (Grid 12) := box30373_15_gram18_run0Rows.map Grid.ofRows
private theorem box30373_15_gram18_run0_eq : (box30373_15_gram17_left.bind (run row30373Orientation.signs 32 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490ba80b78092b7b297b0974392b072a072a0814031b780718092708150913092b7b297b09772859783985382537153805370534392423192503250315021509530)) = box30373_15_gram18_run0 := by decide +kernel

private def box30373_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram18_run0.bind (run row30373Orientation.signs 32 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490))).map Grid.toRows)
private def box30373_15_gram18_run32 : Option (Grid 12) := box30373_15_gram18_run32Rows.map Grid.ofRows
private theorem box30373_15_gram18_run32_eq : (box30373_15_gram18_run0.bind (run row30373Orientation.signs 32 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490)) = box30373_15_gram18_run32 := by decide +kernel

private def box30373_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram18_run32.bind (run row30373Orientation.signs 32 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097))).map Grid.toRows)
private def box30373_15_gram18_run64 : Option (Grid 12) := box30373_15_gram18_run64Rows.map Grid.ofRows
private theorem box30373_15_gram18_run64_eq : (box30373_15_gram18_run32.bind (run row30373Orientation.signs 32 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097)) = box30373_15_gram18_run64 := by decide +kernel

private def box30373_15_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram18_run64.bind (run row30373Orientation.signs 18 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6))).map Grid.toRows)
private def box30373_15_gram18_run96 : Option (Grid 12) := box30373_15_gram18_run96Rows.map Grid.ofRows
private theorem box30373_15_gram18_run96_eq : (box30373_15_gram18_run64.bind (run row30373Orientation.signs 18 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6)) = box30373_15_gram18_run96 := by decide +kernel

private theorem box30373_15_gram18_run : box30373_15_gram17_left.bind (run row30373Orientation.signs 114 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490ba80b78092b7b297b0974392b072a072a0814031b780718092708150913092b7b297b09772859783985382537153805370534392423192503250315021509530) = box30373_15_gram18_run96 :=
  run_from_eq row30373Orientation.signs 32 82 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490ba80b78092b7b297b0974392b072a072a0814031b780718092708150913092b7b297b09772859783985382537153805370534392423192503250315021509530 box30373_15_gram18_run0_eq (run_from_eq row30373Orientation.signs 32 50 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490 box30373_15_gram18_run32_eq (run_from_eq row30373Orientation.signs 32 18 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097 box30373_15_gram18_run64_eq (box30373_15_gram18_run96_eq)))

def box30373_15_gram18 : Tree 12 := .close 114 0x7421712042a721a7a2b6b2a6a19474a27492a972ba62ba81a271b180a180a87042a7a2b6a1947492a972b172a072ba62a0814231b780ba7092b7b097a2b6a1944392a972b072a072ba62ba81a081b780b180b297a2b6a194a972ba62ba7092b7b297b097a2b6a084b172b072a07240318490b780ba7092b7b297b097a2b6a0844392b072a072ba8140318490b780b18092b7b297b097a2b6a1844392b172b07240318490ba80b78092b7b297b0974392b072a072a0814031b780718092708150913092b7b297b09772859783985382537153805370534392423192503250315021509530
private theorem box30373_15_gram18_checked : box30373_15_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram18_run (by decide +kernel)

private def box30373_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram17_right.bind (run row30373Orientation.signs 32 0x927474a2749292b742a7a2b67492ba62ba81b780b18042a7b297b097a2b6a186a1747492b17286b1ba81b780b180612074b992b7b297b09760b5a17465b27492b472b172b0724231b780b58071809270815092b7b297b097728580939783985382537153705374924392b05260524231b780b58092503250315021509530))).map Grid.toRows)
private def box30373_15_gram19_run0 : Option (Grid 12) := box30373_15_gram19_run0Rows.map Grid.ofRows
private theorem box30373_15_gram19_run0_eq : (box30373_15_gram17_right.bind (run row30373Orientation.signs 32 0x927474a2749292b742a7a2b67492ba62ba81b780b18042a7b297b097a2b6a186a1747492b17286b1ba81b780b180612074b992b7b297b09760b5a17465b27492b472b172b0724231b780b58071809270815092b7b297b097728580939783985382537153705374924392b05260524231b780b58092503250315021509530)) = box30373_15_gram19_run0 := by decide +kernel

private def box30373_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram19_run0.bind (run row30373Orientation.signs 31 0x927474a2749292b742a7a2b67492ba62ba81b780b18042a7b297b097a2b6a186a1747492b17286b1ba81b780b180612074b992b7b297b09760b5a17465b2))).map Grid.toRows)
private def box30373_15_gram19_run32 : Option (Grid 12) := box30373_15_gram19_run32Rows.map Grid.ofRows
private theorem box30373_15_gram19_run32_eq : (box30373_15_gram19_run0.bind (run row30373Orientation.signs 31 0x927474a2749292b742a7a2b67492ba62ba81b780b18042a7b297b097a2b6a186a1747492b17286b1ba81b780b180612074b992b7b297b09760b5a17465b2)) = box30373_15_gram19_run32 := by decide +kernel

private theorem box30373_15_gram19_run : box30373_15_gram17_right.bind (run row30373Orientation.signs 63 0x927474a2749292b742a7a2b67492ba62ba81b780b18042a7b297b097a2b6a186a1747492b17286b1ba81b780b180612074b992b7b297b09760b5a17465b27492b472b172b0724231b780b58071809270815092b7b297b097728580939783985382537153705374924392b05260524231b780b58092503250315021509530) = box30373_15_gram19_run32 :=
  run_from_eq row30373Orientation.signs 32 31 0x927474a2749292b742a7a2b67492ba62ba81b780b18042a7b297b097a2b6a186a1747492b17286b1ba81b780b180612074b992b7b297b09760b5a17465b27492b472b172b0724231b780b58071809270815092b7b297b097728580939783985382537153705374924392b05260524231b780b58092503250315021509530 box30373_15_gram19_run0_eq (box30373_15_gram19_run32_eq)

def box30373_15_gram19 : Tree 12 := .close 63 0x927474a2749292b742a7a2b67492ba62ba81b780b18042a7b297b097a2b6a186a1747492b17286b1ba81b780b180612074b992b7b297b09760b5a17465b27492b472b172b0724231b780b58071809270815092b7b297b097728580939783985382537153705374924392b05260524231b780b58092503250315021509530
private theorem box30373_15_gram19_checked : box30373_15_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram19_run (by decide +kernel)

def box30373_15_gram17 : Tree 12 := .split 15 0x92b7b072b780b0727285825332503210b297b097a1948093439031909150 0 5 (106343709444423) box30373_15_gram18 box30373_15_gram19
private theorem box30373_15_gram17_checked : box30373_15_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram17_run box30373_15_gram17_left_eq box30373_15_gram17_right_eq box30373_15_gram18_checked box30373_15_gram19_checked

def box30373_15_gram15 : Tree 12 := .split 28 0xb0724051549092b7b29772858253405154909270327084107285825340913270825091308210b09797838073985370539150315021509530 0 9 (117445757120651) box30373_15_gram16 box30373_15_gram17
private theorem box30373_15_gram15_checked : box30373_15_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram15_run box30373_15_gram15_left_eq box30373_15_gram15_right_eq box30373_15_gram16_checked box30373_15_gram17_checked

def box30373_15_gram5 : Tree 12 := .split 2 0x91809210 0 5 (95451128739843) box30373_15_gram6 box30373_15_gram15
theorem box30373_15_gram5_checked : box30373_15_gram5.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram5_run box30373_15_gram5_left_eq box30373_15_gram5_right_eq box30373_15_gram6_checked box30373_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

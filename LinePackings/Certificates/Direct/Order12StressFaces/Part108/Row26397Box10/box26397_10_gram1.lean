module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.Bounds

/-! # Gram checks for row 26397 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_10_gram1_run0 : Option (Grid 12) := box26397_10_gram1_run0Rows.map Grid.ofRows
private theorem box26397_10_gram1_run0_eq : (box26397_10_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_10_gram1_run0 := by decide +kernel

private theorem box26397_10_gram1_run : box26397_10_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_10_gram1_run0 :=
  box26397_10_gram1_run0_eq

private def box26397_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram1_run0 0 0 2 4 (-106571260688229) false).map Grid.toRows)
private def box26397_10_gram1_left : Option (Grid 12) := box26397_10_gram1_leftRows.map Grid.ofRows
private theorem box26397_10_gram1_left_eq : splitChild? row26397Orientation.signs box26397_10_gram1_run0 0 0 2 4 (-106571260688229) false = box26397_10_gram1_left := by decide +kernel

private def box26397_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram1_run0 0 0 2 4 (-106571260688229) true).map Grid.toRows)
private def box26397_10_gram1_right : Option (Grid 12) := box26397_10_gram1_rightRows.map Grid.ofRows
private theorem box26397_10_gram1_right_eq : splitChild? row26397Orientation.signs box26397_10_gram1_run0 0 0 2 4 (-106571260688229) true = box26397_10_gram1_right := by decide +kernel

private def box26397_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140))).map Grid.toRows)
private def box26397_10_gram2_run0 : Option (Grid 12) := box26397_10_gram2_run0Rows.map Grid.ofRows
private theorem box26397_10_gram2_run0_eq : (box26397_10_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140)) = box26397_10_gram2_run0 := by decide +kernel

private theorem box26397_10_gram2_run : box26397_10_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140) = box26397_10_gram2_run0 :=
  box26397_10_gram2_run0_eq

private def box26397_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram2_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box26397_10_gram2_left : Option (Grid 12) := box26397_10_gram2_leftRows.map Grid.ofRows
private theorem box26397_10_gram2_left_eq : splitChild? row26397Orientation.signs box26397_10_gram2_run0 0 0 4 7 (-161990188302143) false = box26397_10_gram2_left := by decide +kernel

private def box26397_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram2_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box26397_10_gram2_right : Option (Grid 12) := box26397_10_gram2_rightRows.map Grid.ofRows
private theorem box26397_10_gram2_right_eq : splitChild? row26397Orientation.signs box26397_10_gram2_run0 0 0 4 7 (-161990188302143) true = box26397_10_gram2_right := by decide +kernel

private def box26397_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784))).map Grid.toRows)
private def box26397_10_gram3_run0 : Option (Grid 12) := box26397_10_gram3_run0Rows.map Grid.ofRows
private theorem box26397_10_gram3_run0_eq : (box26397_10_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784)) = box26397_10_gram3_run0 := by decide +kernel

private theorem box26397_10_gram3_run : box26397_10_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784) = box26397_10_gram3_run0 :=
  box26397_10_gram3_run0_eq

def box26397_10_gram3 : Tree 12 := .close 3 0x74a9a497a784
private theorem box26397_10_gram3_checked : box26397_10_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram3_run (by decide +kernel)

private theorem box26397_10_gram4_run : box26397_10_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram2_right

private def box26397_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram2_right 0 0 2 4 (-140595359942025) false).map Grid.toRows)
private def box26397_10_gram4_left : Option (Grid 12) := box26397_10_gram4_leftRows.map Grid.ofRows
private theorem box26397_10_gram4_left_eq : splitChild? row26397Orientation.signs box26397_10_gram2_right 0 0 2 4 (-140595359942025) false = box26397_10_gram4_left := by decide +kernel

private def box26397_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram2_right 0 0 2 4 (-140595359942025) true).map Grid.toRows)
private def box26397_10_gram4_right : Option (Grid 12) := box26397_10_gram4_rightRows.map Grid.ofRows
private theorem box26397_10_gram4_right_eq : splitChild? row26397Orientation.signs box26397_10_gram2_right 0 0 2 4 (-140595359942025) true = box26397_10_gram4_right := by decide +kernel

private def box26397_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_10_gram5_run0 : Option (Grid 12) := box26397_10_gram5_run0Rows.map Grid.ofRows
private theorem box26397_10_gram5_run0_eq : (box26397_10_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_10_gram5_run0 := by decide +kernel

private theorem box26397_10_gram5_run : box26397_10_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_10_gram5_run0 :=
  box26397_10_gram5_run0_eq

def box26397_10_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_10_gram5_checked : box26397_10_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram5_run (by decide +kernel)

private def box26397_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram4_right.bind (run row26397Orientation.signs 11 0x7194529391326340a297639475849674927484727642))).map Grid.toRows)
private def box26397_10_gram6_run0 : Option (Grid 12) := box26397_10_gram6_run0Rows.map Grid.ofRows
private theorem box26397_10_gram6_run0_eq : (box26397_10_gram4_right.bind (run row26397Orientation.signs 11 0x7194529391326340a297639475849674927484727642)) = box26397_10_gram6_run0 := by decide +kernel

private theorem box26397_10_gram6_run : box26397_10_gram4_right.bind (run row26397Orientation.signs 11 0x7194529391326340a297639475849674927484727642) = box26397_10_gram6_run0 :=
  box26397_10_gram6_run0_eq

private def box26397_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram6_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box26397_10_gram6_left : Option (Grid 12) := box26397_10_gram6_leftRows.map Grid.ofRows
private theorem box26397_10_gram6_left_eq : splitChild? row26397Orientation.signs box26397_10_gram6_run0 0 0 4 7 (-139059443395828) false = box26397_10_gram6_left := by decide +kernel

private def box26397_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram6_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box26397_10_gram6_right : Option (Grid 12) := box26397_10_gram6_rightRows.map Grid.ofRows
private theorem box26397_10_gram6_right_eq : splitChild? row26397Orientation.signs box26397_10_gram6_run0 0 0 4 7 (-139059443395828) true = box26397_10_gram6_right := by decide +kernel

private def box26397_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram6_left.bind (run row26397Orientation.signs 32 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba858475b175b16571948574736475a3a79352935093a27360929042953275325432913284719640634073a96394329471946094a784718496749274736476428471))).map Grid.toRows)
private def box26397_10_gram7_run0 : Option (Grid 12) := box26397_10_gram7_run0Rows.map Grid.ofRows
private theorem box26397_10_gram7_run0_eq : (box26397_10_gram6_left.bind (run row26397Orientation.signs 32 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba858475b175b16571948574736475a3a79352935093a27360929042953275325432913284719640634073a96394329471946094a784718496749274736476428471)) = box26397_10_gram7_run0 := by decide +kernel

private def box26397_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram7_run0.bind (run row26397Orientation.signs 32 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba85))).map Grid.toRows)
private def box26397_10_gram7_run32 : Option (Grid 12) := box26397_10_gram7_run32Rows.map Grid.ofRows
private theorem box26397_10_gram7_run32_eq : (box26397_10_gram7_run0.bind (run row26397Orientation.signs 32 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba85)) = box26397_10_gram7_run32 := by decide +kernel

private def box26397_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram7_run32.bind (run row26397Orientation.signs 23 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a58475))).map Grid.toRows)
private def box26397_10_gram7_run64 : Option (Grid 12) := box26397_10_gram7_run64Rows.map Grid.ofRows
private theorem box26397_10_gram7_run64_eq : (box26397_10_gram7_run32.bind (run row26397Orientation.signs 23 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a58475)) = box26397_10_gram7_run64 := by decide +kernel

private theorem box26397_10_gram7_run : box26397_10_gram6_left.bind (run row26397Orientation.signs 87 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba858475b175b16571948574736475a3a79352935093a27360929042953275325432913284719640634073a96394329471946094a784718496749274736476428471) = box26397_10_gram7_run64 :=
  run_from_eq row26397Orientation.signs 32 55 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba858475b175b16571948574736475a3a79352935093a27360929042953275325432913284719640634073a96394329471946094a784718496749274736476428471 box26397_10_gram7_run0_eq (run_from_eq row26397Orientation.signs 32 23 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba85 box26397_10_gram7_run32_eq (box26397_10_gram7_run64_eq))

def box26397_10_gram7 : Tree 12 := .close 87 0x73a2a372a2b1b271ba21b290b140321071bab7a8b4a873a8a1b7b1a7a497a387b296b096a1b521b5b9a5b1a5847585a4ba847364b264b064a7937593a2935293ba7395739273a253a143b043609275327132b471b0419041329096406340541054a9b4a873a8b4a7b3a7a497ba858475b175b16571948574736475a3a79352935093a27360929042953275325432913284719640634073a96394329471946094a784718496749274736476428471
private theorem box26397_10_gram7_checked : box26397_10_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram7_run (by decide +kernel)

private def box26397_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram6_right.bind (run row26397Orientation.signs 16 0x6340b16571947094b9647364529390429132b471639471946094967492747642))).map Grid.toRows)
private def box26397_10_gram8_run0 : Option (Grid 12) := box26397_10_gram8_run0Rows.map Grid.ofRows
private theorem box26397_10_gram8_run0_eq : (box26397_10_gram6_right.bind (run row26397Orientation.signs 16 0x6340b16571947094b9647364529390429132b471639471946094967492747642)) = box26397_10_gram8_run0 := by decide +kernel

private theorem box26397_10_gram8_run : box26397_10_gram6_right.bind (run row26397Orientation.signs 16 0x6340b16571947094b9647364529390429132b471639471946094967492747642) = box26397_10_gram8_run0 :=
  box26397_10_gram8_run0_eq

private def box26397_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram8_run0 0 0 2 4 (-123583310315127) false).map Grid.toRows)
private def box26397_10_gram8_left : Option (Grid 12) := box26397_10_gram8_leftRows.map Grid.ofRows
private theorem box26397_10_gram8_left_eq : splitChild? row26397Orientation.signs box26397_10_gram8_run0 0 0 2 4 (-123583310315127) false = box26397_10_gram8_left := by decide +kernel

private def box26397_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram8_run0 0 0 2 4 (-123583310315127) true).map Grid.toRows)
private def box26397_10_gram8_right : Option (Grid 12) := box26397_10_gram8_rightRows.map Grid.ofRows
private theorem box26397_10_gram8_right_eq : splitChild? row26397Orientation.signs box26397_10_gram8_run0 0 0 2 4 (-123583310315127) true = box26397_10_gram8_right := by decide +kernel

private def box26397_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram8_left.bind (run row26397Orientation.signs 32 0xb096b9a5b0a4b094ba749674a054a093b04360727642a4909540541074b9a4b884b7ba97b497b387b476b9a5709450947364ba73b962b462a0429042b271b32173219640954063405410b387b17575943294219460949674927491747364a2935093764290427042753254327132b251924032402140))).map Grid.toRows)
private def box26397_10_gram9_run0 : Option (Grid 12) := box26397_10_gram9_run0Rows.map Grid.ofRows
private theorem box26397_10_gram9_run0_eq : (box26397_10_gram8_left.bind (run row26397Orientation.signs 32 0xb096b9a5b0a4b094ba749674a054a093b04360727642a4909540541074b9a4b884b7ba97b497b387b476b9a5709450947364ba73b962b462a0429042b271b32173219640954063405410b387b17575943294219460949674927491747364a2935093764290427042753254327132b251924032402140)) = box26397_10_gram9_run0 := by decide +kernel

private def box26397_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram9_run0.bind (run row26397Orientation.signs 27 0xb096b9a5b0a4b094ba749674a054a093b04360727642a4909540541074b9a4b884b7ba97b497b387b476b9a5709450947364ba73b962))).map Grid.toRows)
private def box26397_10_gram9_run32 : Option (Grid 12) := box26397_10_gram9_run32Rows.map Grid.ofRows
private theorem box26397_10_gram9_run32_eq : (box26397_10_gram9_run0.bind (run row26397Orientation.signs 27 0xb096b9a5b0a4b094ba749674a054a093b04360727642a4909540541074b9a4b884b7ba97b497b387b476b9a5709450947364ba73b962)) = box26397_10_gram9_run32 := by decide +kernel

private theorem box26397_10_gram9_run : box26397_10_gram8_left.bind (run row26397Orientation.signs 59 0xb096b9a5b0a4b094ba749674a054a093b04360727642a4909540541074b9a4b884b7ba97b497b387b476b9a5709450947364ba73b962b462a0429042b271b32173219640954063405410b387b17575943294219460949674927491747364a2935093764290427042753254327132b251924032402140) = box26397_10_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 27 0xb096b9a5b0a4b094ba749674a054a093b04360727642a4909540541074b9a4b884b7ba97b497b387b476b9a5709450947364ba73b962b462a0429042b271b32173219640954063405410b387b17575943294219460949674927491747364a2935093764290427042753254327132b251924032402140 box26397_10_gram9_run0_eq (box26397_10_gram9_run32_eq)

def box26397_10_gram9 : Tree 12 := .close 59 0xb096b9a5b0a4b094ba749674a054a093b04360727642a4909540541074b9a4b884b7ba97b497b387b476b9a5709450947364ba73b962b462a0429042b271b32173219640954063405410b387b17575943294219460949674927491747364a2935093764290427042753254327132b251924032402140
private theorem box26397_10_gram9_checked : box26397_10_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram9_run (by decide +kernel)

private def box26397_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram8_right.bind (run row26397Orientation.signs 32 0x40b9b49790b6b096b9a5b064b0439532b0513240b497b387b476b9a5736432645093ba73b960b460964063407364a793b0838073904260429532b4716340b38732949674927473647164607276427042))).map Grid.toRows)
private def box26397_10_gram10_run0 : Option (Grid 12) := box26397_10_gram10_run0Rows.map Grid.ofRows
private theorem box26397_10_gram10_run0_eq : (box26397_10_gram8_right.bind (run row26397Orientation.signs 32 0x40b9b49790b6b096b9a5b064b0439532b0513240b497b387b476b9a5736432645093ba73b960b460964063407364a793b0838073904260429532b4716340b38732949674927473647164607276427042)) = box26397_10_gram10_run0 := by decide +kernel

private def box26397_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram10_run0.bind (run row26397Orientation.signs 8 0x40b9b49790b6b096b9a5b064b0439532))).map Grid.toRows)
private def box26397_10_gram10_run32 : Option (Grid 12) := box26397_10_gram10_run32Rows.map Grid.ofRows
private theorem box26397_10_gram10_run32_eq : (box26397_10_gram10_run0.bind (run row26397Orientation.signs 8 0x40b9b49790b6b096b9a5b064b0439532)) = box26397_10_gram10_run32 := by decide +kernel

private theorem box26397_10_gram10_run : box26397_10_gram8_right.bind (run row26397Orientation.signs 40 0x40b9b49790b6b096b9a5b064b0439532b0513240b497b387b476b9a5736432645093ba73b960b460964063407364a793b0838073904260429532b4716340b38732949674927473647164607276427042) = box26397_10_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 8 0x40b9b49790b6b096b9a5b064b0439532b0513240b497b387b476b9a5736432645093ba73b960b460964063407364a793b0838073904260429532b4716340b38732949674927473647164607276427042 box26397_10_gram10_run0_eq (box26397_10_gram10_run32_eq)

def box26397_10_gram10 : Tree 12 := .close 40 0x40b9b49790b6b096b9a5b064b0439532b0513240b497b387b476b9a5736432645093ba73b960b460964063407364a793b0838073904260429532b4716340b38732949674927473647164607276427042
private theorem box26397_10_gram10_checked : box26397_10_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram10_run (by decide +kernel)

def box26397_10_gram8 : Tree 12 := .split 16 0x6340b16571947094b9647364529390429132b471639471946094967492747642 2 4 (-123583310315127) box26397_10_gram9 box26397_10_gram10
private theorem box26397_10_gram8_checked : box26397_10_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram8_run box26397_10_gram8_left_eq box26397_10_gram8_right_eq box26397_10_gram9_checked box26397_10_gram10_checked

def box26397_10_gram6 : Tree 12 := .split 11 0x7194529391326340a297639475849674927484727642 4 7 (-139059443395828) box26397_10_gram7 box26397_10_gram8
private theorem box26397_10_gram6_checked : box26397_10_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram6_run box26397_10_gram6_left_eq box26397_10_gram6_right_eq box26397_10_gram7_checked box26397_10_gram8_checked

def box26397_10_gram4 : Tree 12 := .split 0 0x0 2 4 (-140595359942025) box26397_10_gram5 box26397_10_gram6
private theorem box26397_10_gram4_checked : box26397_10_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram4_run box26397_10_gram4_left_eq box26397_10_gram4_right_eq box26397_10_gram5_checked box26397_10_gram6_checked

def box26397_10_gram2 : Tree 12 := .split 3 0x924032402140 4 7 (-161990188302143) box26397_10_gram3 box26397_10_gram4
private theorem box26397_10_gram2_checked : box26397_10_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram2_run box26397_10_gram2_left_eq box26397_10_gram2_right_eq box26397_10_gram3_checked box26397_10_gram4_checked

private theorem box26397_10_gram11_run : box26397_10_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram1_right

private def box26397_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram1_right 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box26397_10_gram11_left : Option (Grid 12) := box26397_10_gram11_leftRows.map Grid.ofRows
private theorem box26397_10_gram11_left_eq : splitChild? row26397Orientation.signs box26397_10_gram1_right 0 0 4 7 (-161990188302143) false = box26397_10_gram11_left := by decide +kernel

private def box26397_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram1_right 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box26397_10_gram11_right : Option (Grid 12) := box26397_10_gram11_rightRows.map Grid.ofRows
private theorem box26397_10_gram11_right_eq : splitChild? row26397Orientation.signs box26397_10_gram1_right 0 0 4 7 (-161990188302143) true = box26397_10_gram11_right := by decide +kernel

private def box26397_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784))).map Grid.toRows)
private def box26397_10_gram12_run0 : Option (Grid 12) := box26397_10_gram12_run0Rows.map Grid.ofRows
private theorem box26397_10_gram12_run0_eq : (box26397_10_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784)) = box26397_10_gram12_run0 := by decide +kernel

private theorem box26397_10_gram12_run : box26397_10_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784) = box26397_10_gram12_run0 :=
  box26397_10_gram12_run0_eq

def box26397_10_gram12 : Tree 12 := .close 3 0x74a9a497a784
private theorem box26397_10_gram12_checked : box26397_10_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram12_run (by decide +kernel)

private theorem box26397_10_gram13_run : box26397_10_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram11_right

private def box26397_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram11_right 0 0 2 4 (-65488489776240) false).map Grid.toRows)
private def box26397_10_gram13_left : Option (Grid 12) := box26397_10_gram13_leftRows.map Grid.ofRows
private theorem box26397_10_gram13_left_eq : splitChild? row26397Orientation.signs box26397_10_gram11_right 0 0 2 4 (-65488489776240) false = box26397_10_gram13_left := by decide +kernel

private def box26397_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram11_right 0 0 2 4 (-65488489776240) true).map Grid.toRows)
private def box26397_10_gram13_right : Option (Grid 12) := box26397_10_gram13_rightRows.map Grid.ofRows
private theorem box26397_10_gram13_right_eq : splitChild? row26397Orientation.signs box26397_10_gram11_right 0 0 2 4 (-65488489776240) true = box26397_10_gram13_right := by decide +kernel

private theorem box26397_10_gram14_run : box26397_10_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram13_left

private def box26397_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram13_left 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box26397_10_gram14_left : Option (Grid 12) := box26397_10_gram14_leftRows.map Grid.ofRows
private theorem box26397_10_gram14_left_eq : splitChild? row26397Orientation.signs box26397_10_gram13_left 0 0 4 7 (-139059443395828) false = box26397_10_gram14_left := by decide +kernel

private def box26397_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram13_left 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box26397_10_gram14_right : Option (Grid 12) := box26397_10_gram14_rightRows.map Grid.ofRows
private theorem box26397_10_gram14_right_eq : splitChild? row26397Orientation.signs box26397_10_gram13_left 0 0 4 7 (-139059443395828) true = box26397_10_gram14_right := by decide +kernel

private def box26397_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram14_left.bind (run row26397Orientation.signs 32 0xb0646072706276b1b041b14071ba71b8b7a8b4a8a1b5847585a4ba847584b1847184b0647593ba73b041b4606140b4a873a854b7b4a7a497ba85b4758475857475a3a793b0838073607275327032546175a9b387736432646593529363406140631060727042709475849042a7849674927484727642))).map Grid.toRows)
private def box26397_10_gram15_run0 : Option (Grid 12) := box26397_10_gram15_run0Rows.map Grid.ofRows
private theorem box26397_10_gram15_run0_eq : (box26397_10_gram14_left.bind (run row26397Orientation.signs 32 0xb0646072706276b1b041b14071ba71b8b7a8b4a8a1b5847585a4ba847584b1847184b0647593ba73b041b4606140b4a873a854b7b4a7a497ba85b4758475857475a3a793b0838073607275327032546175a9b387736432646593529363406140631060727042709475849042a7849674927484727642)) = box26397_10_gram15_run0 := by decide +kernel

private def box26397_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram15_run0.bind (run row26397Orientation.signs 27 0xb0646072706276b1b041b14071ba71b8b7a8b4a8a1b5847585a4ba847584b1847184b0647593ba73b041b4606140b4a873a854b7b4a7))).map Grid.toRows)
private def box26397_10_gram15_run32 : Option (Grid 12) := box26397_10_gram15_run32Rows.map Grid.ofRows
private theorem box26397_10_gram15_run32_eq : (box26397_10_gram15_run0.bind (run row26397Orientation.signs 27 0xb0646072706276b1b041b14071ba71b8b7a8b4a8a1b5847585a4ba847584b1847184b0647593ba73b041b4606140b4a873a854b7b4a7)) = box26397_10_gram15_run32 := by decide +kernel

private theorem box26397_10_gram15_run : box26397_10_gram14_left.bind (run row26397Orientation.signs 59 0xb0646072706276b1b041b14071ba71b8b7a8b4a8a1b5847585a4ba847584b1847184b0647593ba73b041b4606140b4a873a854b7b4a7a497ba85b4758475857475a3a793b0838073607275327032546175a9b387736432646593529363406140631060727042709475849042a7849674927484727642) = box26397_10_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 27 0xb0646072706276b1b041b14071ba71b8b7a8b4a8a1b5847585a4ba847584b1847184b0647593ba73b041b4606140b4a873a854b7b4a7a497ba85b4758475857475a3a793b0838073607275327032546175a9b387736432646593529363406140631060727042709475849042a7849674927484727642 box26397_10_gram15_run0_eq (box26397_10_gram15_run32_eq)

def box26397_10_gram15 : Tree 12 := .close 59 0xb0646072706276b1b041b14071ba71b8b7a8b4a8a1b5847585a4ba847584b1847184b0647593ba73b041b4606140b4a873a854b7b4a7a497ba85b4758475857475a3a793b0838073607275327032546175a9b387736432646593529363406140631060727042709475849042a7849674927484727642
private theorem box26397_10_gram15_checked : box26397_10_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram15_run (by decide +kernel)

private def box26397_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642))).map Grid.toRows)
private def box26397_10_gram16_run0 : Option (Grid 12) := box26397_10_gram16_run0Rows.map Grid.ofRows
private theorem box26397_10_gram16_run0_eq : (box26397_10_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642)) = box26397_10_gram16_run0 := by decide +kernel

private theorem box26397_10_gram16_run : box26397_10_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642) = box26397_10_gram16_run0 :=
  box26397_10_gram16_run0_eq

private def box26397_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram16_run0 0 0 2 4 (-86029875232235) false).map Grid.toRows)
private def box26397_10_gram16_left : Option (Grid 12) := box26397_10_gram16_leftRows.map Grid.ofRows
private theorem box26397_10_gram16_left_eq : splitChild? row26397Orientation.signs box26397_10_gram16_run0 0 0 2 4 (-86029875232235) false = box26397_10_gram16_left := by decide +kernel

private def box26397_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram16_run0 0 0 2 4 (-86029875232235) true).map Grid.toRows)
private def box26397_10_gram16_right : Option (Grid 12) := box26397_10_gram16_rightRows.map Grid.ofRows
private theorem box26397_10_gram16_right_eq : splitChild? row26397Orientation.signs box26397_10_gram16_run0 0 0 2 4 (-86029875232235) true = box26397_10_gram16_right := by decide +kernel

private def box26397_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram16_left.bind (run row26397Orientation.signs 32 0x90b6b9a590b4b064ba73b0515021b4602130b497b9a5a7935293b083ba73804395328432b0618231b96032402140b3872194b96473643264916452936042b471847132607160634071406140631096749274b0746072764290427042))).map Grid.toRows)
private def box26397_10_gram17_run0 : Option (Grid 12) := box26397_10_gram17_run0Rows.map Grid.ofRows
private theorem box26397_10_gram17_run0_eq : (box26397_10_gram16_left.bind (run row26397Orientation.signs 32 0x90b6b9a590b4b064ba73b0515021b4602130b497b9a5a7935293b083ba73804395328432b0618231b96032402140b3872194b96473643264916452936042b471847132607160634071406140631096749274b0746072764290427042)) = box26397_10_gram17_run0 := by decide +kernel

private def box26397_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram17_run0.bind (run row26397Orientation.signs 14 0x90b6b9a590b4b064ba73b0515021b4602130b497b9a5a7935293b083))).map Grid.toRows)
private def box26397_10_gram17_run32 : Option (Grid 12) := box26397_10_gram17_run32Rows.map Grid.ofRows
private theorem box26397_10_gram17_run32_eq : (box26397_10_gram17_run0.bind (run row26397Orientation.signs 14 0x90b6b9a590b4b064ba73b0515021b4602130b497b9a5a7935293b083)) = box26397_10_gram17_run32 := by decide +kernel

private theorem box26397_10_gram17_run : box26397_10_gram16_left.bind (run row26397Orientation.signs 46 0x90b6b9a590b4b064ba73b0515021b4602130b497b9a5a7935293b083ba73804395328432b0618231b96032402140b3872194b96473643264916452936042b471847132607160634071406140631096749274b0746072764290427042) = box26397_10_gram17_run32 :=
  run_from_eq row26397Orientation.signs 32 14 0x90b6b9a590b4b064ba73b0515021b4602130b497b9a5a7935293b083ba73804395328432b0618231b96032402140b3872194b96473643264916452936042b471847132607160634071406140631096749274b0746072764290427042 box26397_10_gram17_run0_eq (box26397_10_gram17_run32_eq)

def box26397_10_gram17 : Tree 12 := .close 46 0x90b6b9a590b4b064ba73b0515021b4602130b497b9a5a7935293b083ba73804395328432b0618231b96032402140b3872194b96473643264916452936042b471847132607160634071406140631096749274b0746072764290427042
private theorem box26397_10_gram17_checked : box26397_10_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram17_run (by decide +kernel)

private def box26397_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194))).map Grid.toRows)
private def box26397_10_gram18_run0 : Option (Grid 12) := box26397_10_gram18_run0Rows.map Grid.ofRows
private theorem box26397_10_gram18_run0_eq : (box26397_10_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194)) = box26397_10_gram18_run0 := by decide +kernel

private theorem box26397_10_gram18_run : box26397_10_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194) = box26397_10_gram18_run0 :=
  box26397_10_gram18_run0_eq

def box26397_10_gram18 : Tree 12 := .close 3 0x312021402194
private theorem box26397_10_gram18_checked : box26397_10_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram18_run (by decide +kernel)

def box26397_10_gram16 : Tree 12 := .split 6 0x709491649042967492747642 2 4 (-86029875232235) box26397_10_gram17 box26397_10_gram18
private theorem box26397_10_gram16_checked : box26397_10_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram16_run box26397_10_gram16_left_eq box26397_10_gram16_right_eq box26397_10_gram17_checked box26397_10_gram18_checked

def box26397_10_gram14 : Tree 12 := .split 0 0x0 4 7 (-139059443395828) box26397_10_gram15 box26397_10_gram16
private theorem box26397_10_gram14_checked : box26397_10_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram14_run box26397_10_gram14_left_eq box26397_10_gram14_right_eq box26397_10_gram15_checked box26397_10_gram16_checked

private def box26397_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642))).map Grid.toRows)
private def box26397_10_gram19_run0 : Option (Grid 12) := box26397_10_gram19_run0Rows.map Grid.ofRows
private theorem box26397_10_gram19_run0_eq : (box26397_10_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642)) = box26397_10_gram19_run0 := by decide +kernel

private theorem box26397_10_gram19_run : box26397_10_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642) = box26397_10_gram19_run0 :=
  box26397_10_gram19_run0_eq

private def box26397_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram19_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box26397_10_gram19_left : Option (Grid 12) := box26397_10_gram19_leftRows.map Grid.ofRows
private theorem box26397_10_gram19_left_eq : splitChild? row26397Orientation.signs box26397_10_gram19_run0 0 0 4 7 (-139059443395828) false = box26397_10_gram19_left := by decide +kernel

private def box26397_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram19_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box26397_10_gram19_right : Option (Grid 12) := box26397_10_gram19_rightRows.map Grid.ofRows
private theorem box26397_10_gram19_right_eq : splitChild? row26397Orientation.signs box26397_10_gram19_run0 0 0 4 7 (-139059443395828) true = box26397_10_gram19_right := by decide +kernel

private def box26397_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642))).map Grid.toRows)
private def box26397_10_gram20_run0 : Option (Grid 12) := box26397_10_gram20_run0Rows.map Grid.ofRows
private theorem box26397_10_gram20_run0_eq : (box26397_10_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642)) = box26397_10_gram20_run0 := by decide +kernel

private theorem box26397_10_gram20_run : box26397_10_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642) = box26397_10_gram20_run0 :=
  box26397_10_gram20_run0_eq

def box26397_10_gram20 : Tree 12 := .close 11 0x90749062904270427094609496749274907270627642
private theorem box26397_10_gram20_checked : box26397_10_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram20_run (by decide +kernel)

private def box26397_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274))).map Grid.toRows)
private def box26397_10_gram21_run0 : Option (Grid 12) := box26397_10_gram21_run0Rows.map Grid.ofRows
private theorem box26397_10_gram21_run0_eq : (box26397_10_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274)) = box26397_10_gram21_run0 := by decide +kernel

private theorem box26397_10_gram21_run : box26397_10_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274) = box26397_10_gram21_run0 :=
  box26397_10_gram21_run0_eq

def box26397_10_gram21 : Tree 12 := .close 8 0x72407420709490629042609496749274
private theorem box26397_10_gram21_checked : box26397_10_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram21_run (by decide +kernel)

def box26397_10_gram19 : Tree 12 := .split 5 0x96409042927470627642 4 7 (-139059443395828) box26397_10_gram20 box26397_10_gram21
private theorem box26397_10_gram19_checked : box26397_10_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram19_run box26397_10_gram19_left_eq box26397_10_gram19_right_eq box26397_10_gram20_checked box26397_10_gram21_checked

def box26397_10_gram13 : Tree 12 := .split 0 0x0 2 4 (-65488489776240) box26397_10_gram14 box26397_10_gram19
private theorem box26397_10_gram13_checked : box26397_10_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram13_run box26397_10_gram13_left_eq box26397_10_gram13_right_eq box26397_10_gram14_checked box26397_10_gram19_checked

def box26397_10_gram11 : Tree 12 := .split 0 0x0 4 7 (-161990188302143) box26397_10_gram12 box26397_10_gram13
private theorem box26397_10_gram11_checked : box26397_10_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram11_run box26397_10_gram11_left_eq box26397_10_gram11_right_eq box26397_10_gram12_checked box26397_10_gram13_checked

def box26397_10_gram1 : Tree 12 := .split 1 0xa784 2 4 (-106571260688229) box26397_10_gram2 box26397_10_gram11
theorem box26397_10_gram1_checked : box26397_10_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram1_run box26397_10_gram1_left_eq box26397_10_gram1_right_eq box26397_10_gram2_checked box26397_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.Bounds

/-! # Gram checks for row 28422 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_14_gram7_run0 : Option (Grid 12) := box28422_14_gram7_run0Rows.map Grid.ofRows
private theorem box28422_14_gram7_run0_eq : (box28422_14_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_14_gram7_run0 := by decide +kernel

private theorem box28422_14_gram7_run : box28422_14_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_14_gram7_run0 :=
  box28422_14_gram7_run0_eq

private def box28422_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram7_run0 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box28422_14_gram7_left : Option (Grid 12) := box28422_14_gram7_leftRows.map Grid.ofRows
private theorem box28422_14_gram7_left_eq : splitChild? row28422Orientation.signs box28422_14_gram7_run0 0 0 0 7 (164191656871557) false = box28422_14_gram7_left := by decide +kernel

private def box28422_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram7_run0 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box28422_14_gram7_right : Option (Grid 12) := box28422_14_gram7_rightRows.map Grid.ofRows
private theorem box28422_14_gram7_right_eq : splitChild? row28422Orientation.signs box28422_14_gram7_run0 0 0 0 7 (164191656871557) true = box28422_14_gram7_right := by decide +kernel

private def box28422_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram7_left.bind (run row28422Orientation.signs 3 0x978171909781))).map Grid.toRows)
private def box28422_14_gram8_run0 : Option (Grid 12) := box28422_14_gram8_run0Rows.map Grid.ofRows
private theorem box28422_14_gram8_run0_eq : (box28422_14_gram7_left.bind (run row28422Orientation.signs 3 0x978171909781)) = box28422_14_gram8_run0 := by decide +kernel

private theorem box28422_14_gram8_run : box28422_14_gram7_left.bind (run row28422Orientation.signs 3 0x978171909781) = box28422_14_gram8_run0 :=
  box28422_14_gram8_run0_eq

private def box28422_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram8_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box28422_14_gram8_left : Option (Grid 12) := box28422_14_gram8_leftRows.map Grid.ofRows
private theorem box28422_14_gram8_left_eq : splitChild? row28422Orientation.signs box28422_14_gram8_run0 0 0 4 7 (-164191656871557) false = box28422_14_gram8_left := by decide +kernel

private def box28422_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram8_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box28422_14_gram8_right : Option (Grid 12) := box28422_14_gram8_rightRows.map Grid.ofRows
private theorem box28422_14_gram8_right_eq : splitChild? row28422Orientation.signs box28422_14_gram8_run0 0 0 4 7 (-164191656871557) true = box28422_14_gram8_right := by decide +kernel

private def box28422_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram8_left.bind (run row28422Orientation.signs 1 0x8074))).map Grid.toRows)
private def box28422_14_gram9_run0 : Option (Grid 12) := box28422_14_gram9_run0Rows.map Grid.ofRows
private theorem box28422_14_gram9_run0_eq : (box28422_14_gram8_left.bind (run row28422Orientation.signs 1 0x8074)) = box28422_14_gram9_run0 := by decide +kernel

private theorem box28422_14_gram9_run : box28422_14_gram8_left.bind (run row28422Orientation.signs 1 0x8074) = box28422_14_gram9_run0 :=
  box28422_14_gram9_run0_eq

def box28422_14_gram9 : Tree 12 := .close 1 0x8074
private theorem box28422_14_gram9_checked : box28422_14_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram9_run (by decide +kernel)

private def box28422_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram8_right.bind (run row28422Orientation.signs 16 0x54a350a354a1a34070a9a097a091a190a940a097a940a09797a4a094a9749740))).map Grid.toRows)
private def box28422_14_gram10_run0 : Option (Grid 12) := box28422_14_gram10_run0Rows.map Grid.ofRows
private theorem box28422_14_gram10_run0_eq : (box28422_14_gram8_right.bind (run row28422Orientation.signs 16 0x54a350a354a1a34070a9a097a091a190a940a097a940a09797a4a094a9749740)) = box28422_14_gram10_run0 := by decide +kernel

private theorem box28422_14_gram10_run : box28422_14_gram8_right.bind (run row28422Orientation.signs 16 0x54a350a354a1a34070a9a097a091a190a940a097a940a09797a4a094a9749740) = box28422_14_gram10_run0 :=
  box28422_14_gram10_run0_eq

private def box28422_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram10_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box28422_14_gram10_left : Option (Grid 12) := box28422_14_gram10_leftRows.map Grid.ofRows
private theorem box28422_14_gram10_left_eq : splitChild? row28422Orientation.signs box28422_14_gram10_run0 0 0 4 7 (-141622774436083) false = box28422_14_gram10_left := by decide +kernel

private def box28422_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram10_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box28422_14_gram10_right : Option (Grid 12) := box28422_14_gram10_rightRows.map Grid.ofRows
private theorem box28422_14_gram10_right_eq : splitChild? row28422Orientation.signs box28422_14_gram10_run0 0 0 4 7 (-141622774436083) true = box28422_14_gram10_right := by decide +kernel

private def box28422_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram10_left.bind (run row28422Orientation.signs 32 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481b451b051ba907190a94098a7a097b08450a3a8938493819354a18091b471b451b051a190a9409740a34098a7a097b1a597a471a470a4a89354a1a190a9409740))).map Grid.toRows)
private def box28422_14_gram11_run0 : Option (Grid 12) := box28422_14_gram11_run0Rows.map Grid.ofRows
private theorem box28422_14_gram11_run0_eq : (box28422_14_gram10_left.bind (run row28422Orientation.signs 32 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481b451b051ba907190a94098a7a097b08450a3a8938493819354a18091b471b451b051a190a9409740a34098a7a097b1a597a471a470a4a89354a1a190a9409740)) = box28422_14_gram11_run0 := by decide +kernel

private def box28422_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram11_run0.bind (run row28422Orientation.signs 32 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481))).map Grid.toRows)
private def box28422_14_gram11_run32 : Option (Grid 12) := box28422_14_gram11_run32Rows.map Grid.ofRows
private theorem box28422_14_gram11_run32_eq : (box28422_14_gram11_run0.bind (run row28422Orientation.signs 32 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481)) = box28422_14_gram11_run32 := by decide +kernel

private def box28422_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram11_run32.bind (run row28422Orientation.signs 10 0xba51ba90b190a190a940b910a097a1b5b1a5b084))).map Grid.toRows)
private def box28422_14_gram11_run64 : Option (Grid 12) := box28422_14_gram11_run64Rows.map Grid.ofRows
private theorem box28422_14_gram11_run64_eq : (box28422_14_gram11_run32.bind (run row28422Orientation.signs 10 0xba51ba90b190a190a940b910a097a1b5b1a5b084)) = box28422_14_gram11_run64 := by decide +kernel

private theorem box28422_14_gram11_run : box28422_14_gram10_left.bind (run row28422Orientation.signs 74 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481b451b051ba907190a94098a7a097b08450a3a8938493819354a18091b471b451b051a190a9409740a34098a7a097b1a597a471a470a4a89354a1a190a9409740) = box28422_14_gram11_run64 :=
  run_from_eq row28422Orientation.signs 32 42 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481b451b051ba907190a94098a7a097b08450a3a8938493819354a18091b471b451b051a190a9409740a34098a7a097b1a597a471a470a4a89354a1a190a9409740 box28422_14_gram11_run0_eq (run_from_eq row28422Orientation.signs 32 10 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481 box28422_14_gram11_run32_eq (box28422_14_gram11_run64_eq))

def box28422_14_gram11 : Tree 12 := .close 74 0xba51ba90b190a190a940b910a097a1b5b1a5b0848493809398b1b091b9819781b481ba51ba90b490a190b1a5b084849381938093b091b981b481ba51b451b9a0ba9098a7b1a5b084a8938493819380938091b481b451b051ba907190a94098a7a097b08450a3a8938493819354a18091b471b451b051a190a9409740a34098a7a097b1a597a471a470a4a89354a1a190a9409740
private theorem box28422_14_gram11_checked : box28422_14_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram11_run (by decide +kernel)

private def box28422_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram10_right.bind (run row28422Orientation.signs 32 0x7052509175a995b6529665a352a3a673a273a65376325341b9a092703270a9409740a3407340951063a970a9a6976597a297a097b08795a375a354a350a3763254a1b781b051504154a0a19071903270a9409740a340734063a970a9a697a09775a476925041639052909270a9409740))).map Grid.toRows)
private def box28422_14_gram12_run0 : Option (Grid 12) := box28422_14_gram12_run0Rows.map Grid.ofRows
private theorem box28422_14_gram12_run0_eq : (box28422_14_gram10_right.bind (run row28422Orientation.signs 32 0x7052509175a995b6529665a352a3a673a273a65376325341b9a092703270a9409740a3407340951063a970a9a6976597a297a097b08795a375a354a350a3763254a1b781b051504154a0a19071903270a9409740a340734063a970a9a697a09775a476925041639052909270a9409740)) = box28422_14_gram12_run0 := by decide +kernel

private def box28422_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram12_run0.bind (run row28422Orientation.signs 24 0x7052509175a995b6529665a352a3a673a273a65376325341b9a092703270a9409740a3407340951063a970a9a6976597))).map Grid.toRows)
private def box28422_14_gram12_run32 : Option (Grid 12) := box28422_14_gram12_run32Rows.map Grid.ofRows
private theorem box28422_14_gram12_run32_eq : (box28422_14_gram12_run0.bind (run row28422Orientation.signs 24 0x7052509175a995b6529665a352a3a673a273a65376325341b9a092703270a9409740a3407340951063a970a9a6976597)) = box28422_14_gram12_run32 := by decide +kernel

private theorem box28422_14_gram12_run : box28422_14_gram10_right.bind (run row28422Orientation.signs 56 0x7052509175a995b6529665a352a3a673a273a65376325341b9a092703270a9409740a3407340951063a970a9a6976597a297a097b08795a375a354a350a3763254a1b781b051504154a0a19071903270a9409740a340734063a970a9a697a09775a476925041639052909270a9409740) = box28422_14_gram12_run32 :=
  run_from_eq row28422Orientation.signs 32 24 0x7052509175a995b6529665a352a3a673a273a65376325341b9a092703270a9409740a3407340951063a970a9a6976597a297a097b08795a375a354a350a3763254a1b781b051504154a0a19071903270a9409740a340734063a970a9a697a09775a476925041639052909270a9409740 box28422_14_gram12_run0_eq (box28422_14_gram12_run32_eq)

def box28422_14_gram12 : Tree 12 := .close 56 0x7052509175a995b6529665a352a3a673a273a65376325341b9a092703270a9409740a3407340951063a970a9a6976597a297a097b08795a375a354a350a3763254a1b781b051504154a0a19071903270a9409740a340734063a970a9a697a09775a476925041639052909270a9409740
private theorem box28422_14_gram12_checked : box28422_14_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram12_run (by decide +kernel)

def box28422_14_gram10 : Tree 12 := .split 16 0x54a350a354a1a34070a9a097a091a190a940a097a940a09797a4a094a9749740 4 7 (-141622774436083) box28422_14_gram11 box28422_14_gram12
private theorem box28422_14_gram10_checked : box28422_14_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram10_run box28422_14_gram10_left_eq box28422_14_gram10_right_eq box28422_14_gram11_checked box28422_14_gram12_checked

def box28422_14_gram8 : Tree 12 := .split 3 0x978171909781 4 7 (-164191656871557) box28422_14_gram9 box28422_14_gram10
private theorem box28422_14_gram8_checked : box28422_14_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram8_run box28422_14_gram8_left_eq box28422_14_gram8_right_eq box28422_14_gram9_checked box28422_14_gram10_checked

private def box28422_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram7_right.bind (run row28422Orientation.signs 1 0x7320))).map Grid.toRows)
private def box28422_14_gram13_run0 : Option (Grid 12) := box28422_14_gram13_run0Rows.map Grid.ofRows
private theorem box28422_14_gram13_run0_eq : (box28422_14_gram7_right.bind (run row28422Orientation.signs 1 0x7320)) = box28422_14_gram13_run0 := by decide +kernel

private theorem box28422_14_gram13_run : box28422_14_gram7_right.bind (run row28422Orientation.signs 1 0x7320) = box28422_14_gram13_run0 :=
  box28422_14_gram13_run0_eq

private def box28422_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram13_run0 0 0 4 7 (-155689551692688) false).map Grid.toRows)
private def box28422_14_gram13_left : Option (Grid 12) := box28422_14_gram13_leftRows.map Grid.ofRows
private theorem box28422_14_gram13_left_eq : splitChild? row28422Orientation.signs box28422_14_gram13_run0 0 0 4 7 (-155689551692688) false = box28422_14_gram13_left := by decide +kernel

private def box28422_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram13_run0 0 0 4 7 (-155689551692688) true).map Grid.toRows)
private def box28422_14_gram13_right : Option (Grid 12) := box28422_14_gram13_rightRows.map Grid.ofRows
private theorem box28422_14_gram13_right_eq : splitChild? row28422Orientation.signs box28422_14_gram13_run0 0 0 4 7 (-155689551692688) true = box28422_14_gram13_right := by decide +kernel

private def box28422_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram13_left.bind (run row28422Orientation.signs 1 0x8074))).map Grid.toRows)
private def box28422_14_gram14_run0 : Option (Grid 12) := box28422_14_gram14_run0Rows.map Grid.ofRows
private theorem box28422_14_gram14_run0_eq : (box28422_14_gram13_left.bind (run row28422Orientation.signs 1 0x8074)) = box28422_14_gram14_run0 := by decide +kernel

private theorem box28422_14_gram14_run : box28422_14_gram13_left.bind (run row28422Orientation.signs 1 0x8074) = box28422_14_gram14_run0 :=
  box28422_14_gram14_run0_eq

def box28422_14_gram14 : Tree 12 := .close 1 0x8074
private theorem box28422_14_gram14_checked : box28422_14_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram14_run (by decide +kernel)

private def box28422_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram13_right.bind (run row28422Orientation.signs 1 0x7184))).map Grid.toRows)
private def box28422_14_gram15_run0 : Option (Grid 12) := box28422_14_gram15_run0Rows.map Grid.ofRows
private theorem box28422_14_gram15_run0_eq : (box28422_14_gram13_right.bind (run row28422Orientation.signs 1 0x7184)) = box28422_14_gram15_run0 := by decide +kernel

private theorem box28422_14_gram15_run : box28422_14_gram13_right.bind (run row28422Orientation.signs 1 0x7184) = box28422_14_gram15_run0 :=
  box28422_14_gram15_run0_eq

private def box28422_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram15_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box28422_14_gram15_left : Option (Grid 12) := box28422_14_gram15_leftRows.map Grid.ofRows
private theorem box28422_14_gram15_left_eq : splitChild? row28422Orientation.signs box28422_14_gram15_run0 0 0 0 7 (186760539307031) false = box28422_14_gram15_left := by decide +kernel

private def box28422_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram15_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box28422_14_gram15_right : Option (Grid 12) := box28422_14_gram15_rightRows.map Grid.ofRows
private theorem box28422_14_gram15_right_eq : splitChild? row28422Orientation.signs box28422_14_gram15_run0 0 0 0 7 (186760539307031) true = box28422_14_gram15_right := by decide +kernel

private def box28422_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram15_left.bind (run row28422Orientation.signs 18 0xa097a940a0979781a940a0977190a940a097a094a9749283978171908270327097407340))).map Grid.toRows)
private def box28422_14_gram16_run0 : Option (Grid 12) := box28422_14_gram16_run0Rows.map Grid.ofRows
private theorem box28422_14_gram16_run0_eq : (box28422_14_gram15_left.bind (run row28422Orientation.signs 18 0xa097a940a0979781a940a0977190a940a097a094a9749283978171908270327097407340)) = box28422_14_gram16_run0 := by decide +kernel

private theorem box28422_14_gram16_run : box28422_14_gram15_left.bind (run row28422Orientation.signs 18 0xa097a940a0979781a940a0977190a940a097a094a9749283978171908270327097407340) = box28422_14_gram16_run0 :=
  box28422_14_gram16_run0_eq

private def box28422_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram16_run0 0 0 4 7 (-137371721846648) false).map Grid.toRows)
private def box28422_14_gram16_left : Option (Grid 12) := box28422_14_gram16_leftRows.map Grid.ofRows
private theorem box28422_14_gram16_left_eq : splitChild? row28422Orientation.signs box28422_14_gram16_run0 0 0 4 7 (-137371721846648) false = box28422_14_gram16_left := by decide +kernel

private def box28422_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram16_run0 0 0 4 7 (-137371721846648) true).map Grid.toRows)
private def box28422_14_gram16_right : Option (Grid 12) := box28422_14_gram16_rightRows.map Grid.ofRows
private theorem box28422_14_gram16_right_eq : splitChild? row28422Orientation.signs box28422_14_gram16_run0 0 0 4 7 (-137371721846648) true = box28422_14_gram16_right := by decide +kernel

private def box28422_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram16_left.bind (run row28422Orientation.signs 32 0xb084b471b451b1a5ba90b084a940a097b471b451b051549150919781957171906190a940a097b1a57184a17475a3849397819871a19075a47184a9748074974073407140))).map Grid.toRows)
private def box28422_14_gram17_run0 : Option (Grid 12) := box28422_14_gram17_run0Rows.map Grid.ofRows
private theorem box28422_14_gram17_run0_eq : (box28422_14_gram16_left.bind (run row28422Orientation.signs 32 0xb084b471b451b1a5ba90b084a940a097b471b451b051549150919781957171906190a940a097b1a57184a17475a3849397819871a19075a47184a9748074974073407140)) = box28422_14_gram17_run0 := by decide +kernel

private def box28422_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram17_run0.bind (run row28422Orientation.signs 2 0xb084b471))).map Grid.toRows)
private def box28422_14_gram17_run32 : Option (Grid 12) := box28422_14_gram17_run32Rows.map Grid.ofRows
private theorem box28422_14_gram17_run32_eq : (box28422_14_gram17_run0.bind (run row28422Orientation.signs 2 0xb084b471)) = box28422_14_gram17_run32 := by decide +kernel

private theorem box28422_14_gram17_run : box28422_14_gram16_left.bind (run row28422Orientation.signs 34 0xb084b471b451b1a5ba90b084a940a097b471b451b051549150919781957171906190a940a097b1a57184a17475a3849397819871a19075a47184a9748074974073407140) = box28422_14_gram17_run32 :=
  run_from_eq row28422Orientation.signs 32 2 0xb084b471b451b1a5ba90b084a940a097b471b451b051549150919781957171906190a940a097b1a57184a17475a3849397819871a19075a47184a9748074974073407140 box28422_14_gram17_run0_eq (box28422_14_gram17_run32_eq)

private def box28422_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram17_run32 0 0 0 7 (175476098089294) false).map Grid.toRows)
private def box28422_14_gram17_left : Option (Grid 12) := box28422_14_gram17_leftRows.map Grid.ofRows
private theorem box28422_14_gram17_left_eq : splitChild? row28422Orientation.signs box28422_14_gram17_run32 0 0 0 7 (175476098089294) false = box28422_14_gram17_left := by decide +kernel

private def box28422_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram17_run32 0 0 0 7 (175476098089294) true).map Grid.toRows)
private def box28422_14_gram17_right : Option (Grid 12) := box28422_14_gram17_rightRows.map Grid.ofRows
private theorem box28422_14_gram17_right_eq : splitChild? row28422Orientation.signs box28422_14_gram17_run32 0 0 0 7 (175476098089294) true = box28422_14_gram17_right := by decide +kernel

private def box28422_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram17_left.bind (run row28422Orientation.signs 32 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0ba90a190a94098a7b1a5b084a8935491a0919571b471b451b051ba90a190a940a07475a39283a273827354915091b78198719571719082703270974073407140))).map Grid.toRows)
private def box28422_14_gram18_run0 : Option (Grid 12) := box28422_14_gram18_run0Rows.map Grid.ofRows
private theorem box28422_14_gram18_run0_eq : (box28422_14_gram17_left.bind (run row28422Orientation.signs 32 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0ba90a190a94098a7b1a5b084a8935491a0919571b471b451b051ba90a190a940a07475a39283a273827354915091b78198719571719082703270974073407140)) = box28422_14_gram18_run0 := by decide +kernel

private def box28422_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram18_run0.bind (run row28422Orientation.signs 32 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0))).map Grid.toRows)
private def box28422_14_gram18_run32 : Option (Grid 12) := box28422_14_gram18_run32Rows.map Grid.ofRows
private theorem box28422_14_gram18_run32_eq : (box28422_14_gram18_run0.bind (run row28422Orientation.signs 32 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0)) = box28422_14_gram18_run32 := by decide +kernel

private def box28422_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram18_run32.bind (run row28422Orientation.signs 16 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084))).map Grid.toRows)
private def box28422_14_gram18_run64 : Option (Grid 12) := box28422_14_gram18_run64Rows.map Grid.ofRows
private theorem box28422_14_gram18_run64_eq : (box28422_14_gram18_run32.bind (run row28422Orientation.signs 16 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084)) = box28422_14_gram18_run64 := by decide +kernel

private theorem box28422_14_gram18_run : box28422_14_gram17_left.bind (run row28422Orientation.signs 80 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0ba90a190a94098a7b1a5b084a8935491a0919571b471b451b051ba90a190a940a07475a39283a273827354915091b78198719571719082703270974073407140) = box28422_14_gram18_run64 :=
  run_from_eq row28422Orientation.signs 32 48 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0ba90a190a94098a7b1a5b084a8935491a0919571b471b451b051ba90a190a940a07475a39283a273827354915091b78198719571719082703270974073407140 box28422_14_gram18_run0_eq (run_from_eq row28422Orientation.signs 32 16 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0 box28422_14_gram18_run32_eq (box28422_14_gram18_run64_eq))

def box28422_14_gram18 : Tree 12 := .close 80 0x71b5b1a5b184849398b1b781b481ba51ba90b490b190b940b720b296b1a5b084b091b481b971ba51ba90b490b940b1a5b08475a384938193b091b781b481b4715371ba51b451ba90b94098a7b1a5b08475a3a89384938193b4715371b45192a0ba90a190a94098a7b1a5b084a8935491a0919571b471b451b051ba90a190a940a07475a39283a273827354915091b78198719571719082703270974073407140
private theorem box28422_14_gram18_checked : box28422_14_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram18_run (by decide +kernel)

private def box28422_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram17_right.bind (run row28422Orientation.signs 32 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270a9409840813021306197a097b1a57184b084a974a074807475a3849381939783987321737692549197819571b47153719731ba90719092703270974073407320))).map Grid.toRows)
private def box28422_14_gram19_run0 : Option (Grid 12) := box28422_14_gram19_run0Rows.map Grid.ofRows
private theorem box28422_14_gram19_run0_eq : (box28422_14_gram17_right.bind (run row28422Orientation.signs 32 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270a9409840813021306197a097b1a57184b084a974a074807475a3849381939783987321737692549197819571b47153719731ba90719092703270974073407320)) = box28422_14_gram19_run0 := by decide +kernel

private def box28422_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram19_run0.bind (run row28422Orientation.signs 32 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270))).map Grid.toRows)
private def box28422_14_gram19_run32 : Option (Grid 12) := box28422_14_gram19_run32Rows.map Grid.ofRows
private theorem box28422_14_gram19_run32_eq : (box28422_14_gram19_run0.bind (run row28422Orientation.signs 32 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270)) = box28422_14_gram19_run32 := by decide +kernel

private def box28422_14_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram19_run32.bind (run row28422Orientation.signs 32 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b08484938193928382737632))).map Grid.toRows)
private def box28422_14_gram19_run64 : Option (Grid 12) := box28422_14_gram19_run64Rows.map Grid.ofRows
private theorem box28422_14_gram19_run64_eq : (box28422_14_gram19_run32.bind (run row28422Orientation.signs 32 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b08484938193928382737632)) = box28422_14_gram19_run64 := by decide +kernel

private def box28422_14_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram19_run64.bind (run row28422Orientation.signs 10 0x21b8b29621b5b1a5a195b18484939283527382b1))).map Grid.toRows)
private def box28422_14_gram19_run96 : Option (Grid 12) := box28422_14_gram19_run96Rows.map Grid.ofRows
private theorem box28422_14_gram19_run96_eq : (box28422_14_gram19_run64.bind (run row28422Orientation.signs 10 0x21b8b29621b5b1a5a195b18484939283527382b1)) = box28422_14_gram19_run96 := by decide +kernel

private theorem box28422_14_gram19_run : box28422_14_gram17_right.bind (run row28422Orientation.signs 106 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270a9409840813021306197a097b1a57184b084a974a074807475a3849381939783987321737692549197819571b47153719731ba90719092703270974073407320) = box28422_14_gram19_run96 :=
  run_from_eq row28422Orientation.signs 32 74 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270a9409840813021306197a097b1a57184b084a974a074807475a3849381939783987321737692549197819571b47153719731ba90719092703270974073407320 box28422_14_gram19_run0_eq (run_from_eq row28422Orientation.signs 32 42 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270 box28422_14_gram19_run32_eq (run_from_eq row28422Orientation.signs 32 10 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b08484938193928382737632 box28422_14_gram19_run64_eq (box28422_14_gram19_run96_eq)))

def box28422_14_gram19 : Tree 12 := .close 106 0x21b8b29621b5b1a5a195b18484939283527382b15391b48195715261ba90b49098a7619795b6b296b1a5b08475a3b9819781b4816571b451ba90b490b940a9409210a097b1a57184b0848493819392838273763254919571b4715371b451ba90a9402130321098a763976197a097b1a57184b08475a3a893849321735491b781b481957163715371b4517621b9a0ba9071908270a9409840813021306197a097b1a57184b084a974a074807475a3849381939783987321737692549197819571b47153719731ba90719092703270974073407320
private theorem box28422_14_gram19_checked : box28422_14_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram19_run (by decide +kernel)

def box28422_14_gram17 : Tree 12 := .split 34 0xb084b471b451b1a5ba90b084a940a097b471b451b051549150919781957171906190a940a097b1a57184a17475a3849397819871a19075a47184a9748074974073407140 0 7 (175476098089294) box28422_14_gram18 box28422_14_gram19
private theorem box28422_14_gram17_checked : box28422_14_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram17_run box28422_14_gram17_left_eq box28422_14_gram17_right_eq box28422_14_gram18_checked box28422_14_gram19_checked

private def box28422_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram16_right.bind (run row28422Orientation.signs 11 0x75a454a1b05163906190a0915091a190a940a07495a3))).map Grid.toRows)
private def box28422_14_gram20_run0 : Option (Grid 12) := box28422_14_gram20_run0Rows.map Grid.ofRows
private theorem box28422_14_gram20_run0_eq : (box28422_14_gram16_right.bind (run row28422Orientation.signs 11 0x75a454a1b05163906190a0915091a190a940a07495a3)) = box28422_14_gram20_run0 := by decide +kernel

private theorem box28422_14_gram20_run : box28422_14_gram16_right.bind (run row28422Orientation.signs 11 0x75a454a1b05163906190a0915091a190a940a07495a3) = box28422_14_gram20_run0 :=
  box28422_14_gram20_run0_eq

private def box28422_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram20_run0 0 0 0 7 (175476098089294) false).map Grid.toRows)
private def box28422_14_gram20_left : Option (Grid 12) := box28422_14_gram20_leftRows.map Grid.ofRows
private theorem box28422_14_gram20_left_eq : splitChild? row28422Orientation.signs box28422_14_gram20_run0 0 0 0 7 (175476098089294) false = box28422_14_gram20_left := by decide +kernel

private def box28422_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram20_run0 0 0 0 7 (175476098089294) true).map Grid.toRows)
private def box28422_14_gram20_right : Option (Grid 12) := box28422_14_gram20_rightRows.map Grid.ofRows
private theorem box28422_14_gram20_right_eq : splitChild? row28422Orientation.signs box28422_14_gram20_run0 0 0 0 7 (175476098089294) true = box28422_14_gram20_right := by decide +kernel

private def box28422_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram20_left.bind (run row28422Orientation.signs 32 0x951050a9a09795b665715061b9a061977632b061ba51b051a190a94063a9a6976197a097b1a575a350a360727632ba90a940a34063a9a697a097b08780737692b78171909270327097407340))).map Grid.toRows)
private def box28422_14_gram21_run0 : Option (Grid 12) := box28422_14_gram21_run0Rows.map Grid.ofRows
private theorem box28422_14_gram21_run0_eq : (box28422_14_gram20_left.bind (run row28422Orientation.signs 32 0x951050a9a09795b665715061b9a061977632b061ba51b051a190a94063a9a6976197a097b1a575a350a360727632ba90a940a34063a9a697a097b08780737692b78171909270327097407340)) = box28422_14_gram21_run0 := by decide +kernel

private def box28422_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram21_run0.bind (run row28422Orientation.signs 6 0x951050a9a09795b665715061))).map Grid.toRows)
private def box28422_14_gram21_run32 : Option (Grid 12) := box28422_14_gram21_run32Rows.map Grid.ofRows
private theorem box28422_14_gram21_run32_eq : (box28422_14_gram21_run0.bind (run row28422Orientation.signs 6 0x951050a9a09795b665715061)) = box28422_14_gram21_run32 := by decide +kernel

private theorem box28422_14_gram21_run : box28422_14_gram20_left.bind (run row28422Orientation.signs 38 0x951050a9a09795b665715061b9a061977632b061ba51b051a190a94063a9a6976197a097b1a575a350a360727632ba90a940a34063a9a697a097b08780737692b78171909270327097407340) = box28422_14_gram21_run32 :=
  run_from_eq row28422Orientation.signs 32 6 0x951050a9a09795b665715061b9a061977632b061ba51b051a190a94063a9a6976197a097b1a575a350a360727632ba90a940a34063a9a697a097b08780737692b78171909270327097407340 box28422_14_gram21_run0_eq (box28422_14_gram21_run32_eq)

def box28422_14_gram21 : Tree 12 := .close 38 0x951050a9a09795b665715061b9a061977632b061ba51b051a190a94063a9a6976197a097b1a575a350a360727632ba90a940a34063a9a697a097b08780737692b78171909270327097407340
private theorem box28422_14_gram21_checked : box28422_14_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram21_run (by decide +kernel)

private def box28422_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram20_right.bind (run row28422Orientation.signs 32 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397a097b084b471b451b051762163a9a697b1a550a354919571ba906390a94021306197a097609775a38493b0832173807376929871719092703270974073407320))).map Grid.toRows)
private def box28422_14_gram22_run0 : Option (Grid 12) := box28422_14_gram22_run0Rows.map Grid.ofRows
private theorem box28422_14_gram22_run0_eq : (box28422_14_gram20_right.bind (run row28422Orientation.signs 32 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397a097b084b471b451b051762163a9a697b1a550a354919571ba906390a94021306197a097609775a38493b0832173807376929871719092703270974073407320)) = box28422_14_gram22_run0 := by decide +kernel

private def box28422_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram22_run0.bind (run row28422Orientation.signs 32 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397))).map Grid.toRows)
private def box28422_14_gram22_run32 : Option (Grid 12) := box28422_14_gram22_run32Rows.map Grid.ofRows
private theorem box28422_14_gram22_run32_eq : (box28422_14_gram22_run0.bind (run row28422Orientation.signs 32 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397)) = box28422_14_gram22_run32 := by decide +kernel

private def box28422_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram22_run32.bind (run row28422Orientation.signs 32 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072))).map Grid.toRows)
private def box28422_14_gram22_run64 : Option (Grid 12) := box28422_14_gram22_run64Rows.map Grid.ofRows
private theorem box28422_14_gram22_run64_eq : (box28422_14_gram22_run32.bind (run row28422Orientation.signs 32 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072)) = box28422_14_gram22_run64 := by decide +kernel

private def box28422_14_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram22_run64.bind (run row28422Orientation.signs 18 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b490))).map Grid.toRows)
private def box28422_14_gram22_run96 : Option (Grid 12) := box28422_14_gram22_run96Rows.map Grid.ofRows
private theorem box28422_14_gram22_run96_eq : (box28422_14_gram22_run64.bind (run row28422Orientation.signs 18 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b490)) = box28422_14_gram22_run96 := by decide +kernel

private theorem box28422_14_gram22_run : box28422_14_gram20_right.bind (run row28422Orientation.signs 114 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397a097b084b471b451b051762163a9a697b1a550a354919571ba906390a94021306197a097609775a38493b0832173807376929871719092703270974073407320) = box28422_14_gram22_run96 :=
  run_from_eq row28422Orientation.signs 32 82 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397a097b084b471b451b051762163a9a697b1a550a354919571ba906390a94021306197a097609775a38493b0832173807376929871719092703270974073407320 box28422_14_gram22_run0_eq (run_from_eq row28422Orientation.signs 32 50 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397 box28422_14_gram22_run32_eq (run_from_eq row28422Orientation.signs 32 18 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072 box28422_14_gram22_run64_eq (box28422_14_gram22_run96_eq)))

def box28422_14_gram22 : Tree 12 := .close 114 0x40b880b4b084b072b781b481b490b720b296b1a5b084b091b481b971b471ba51ba90b49092b6b296b1a5b084b091b781b971b471ba51ba90b1a5b975b084b091b781b471ba51b451ba90b1a5b062b781b971b061ba90a190a9406197a0976097b1a56072b0627632b061ba90a94063976197a0976097b1a560727632b061b051ba90a94063976197a097b08450a360727632b471b4516397b1a57632b781ba90a9406397a097b084b471b451b051762163a9a697b1a550a354919571ba906390a94021306197a097609775a38493b0832173807376929871719092703270974073407320
private theorem box28422_14_gram22_checked : box28422_14_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram22_run (by decide +kernel)

def box28422_14_gram20 : Tree 12 := .split 11 0x75a454a1b05163906190a0915091a190a940a07495a3 0 7 (175476098089294) box28422_14_gram21 box28422_14_gram22
private theorem box28422_14_gram20_checked : box28422_14_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram20_run box28422_14_gram20_left_eq box28422_14_gram20_right_eq box28422_14_gram21_checked box28422_14_gram22_checked

def box28422_14_gram16 : Tree 12 := .split 18 0xa097a940a0979781a940a0977190a940a097a094a9749283978171908270327097407340 4 7 (-137371721846648) box28422_14_gram17 box28422_14_gram20
private theorem box28422_14_gram16_checked : box28422_14_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram16_run box28422_14_gram16_left_eq box28422_14_gram16_right_eq box28422_14_gram17_checked box28422_14_gram20_checked

private def box28422_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram15_right.bind (run row28422Orientation.signs 4 0x8074978397407320))).map Grid.toRows)
private def box28422_14_gram23_run0 : Option (Grid 12) := box28422_14_gram23_run0Rows.map Grid.ofRows
private theorem box28422_14_gram23_run0_eq : (box28422_14_gram15_right.bind (run row28422Orientation.signs 4 0x8074978397407320)) = box28422_14_gram23_run0 := by decide +kernel

private theorem box28422_14_gram23_run : box28422_14_gram15_right.bind (run row28422Orientation.signs 4 0x8074978397407320) = box28422_14_gram23_run0 :=
  box28422_14_gram23_run0_eq

private def box28422_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram23_run0 0 0 4 7 (-137371721846648) false).map Grid.toRows)
private def box28422_14_gram23_left : Option (Grid 12) := box28422_14_gram23_leftRows.map Grid.ofRows
private theorem box28422_14_gram23_left_eq : splitChild? row28422Orientation.signs box28422_14_gram23_run0 0 0 4 7 (-137371721846648) false = box28422_14_gram23_left := by decide +kernel

private def box28422_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram23_run0 0 0 4 7 (-137371721846648) true).map Grid.toRows)
private def box28422_14_gram23_right : Option (Grid 12) := box28422_14_gram23_rightRows.map Grid.ofRows
private theorem box28422_14_gram23_right_eq : splitChild? row28422Orientation.signs box28422_14_gram23_run0 0 0 4 7 (-137371721846648) true = box28422_14_gram23_right := by decide +kernel

private def box28422_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram23_left.bind (run row28422Orientation.signs 1 0x7043))).map Grid.toRows)
private def box28422_14_gram24_run0 : Option (Grid 12) := box28422_14_gram24_run0Rows.map Grid.ofRows
private theorem box28422_14_gram24_run0_eq : (box28422_14_gram23_left.bind (run row28422Orientation.signs 1 0x7043)) = box28422_14_gram24_run0 := by decide +kernel

private theorem box28422_14_gram24_run : box28422_14_gram23_left.bind (run row28422Orientation.signs 1 0x7043) = box28422_14_gram24_run0 :=
  box28422_14_gram24_run0_eq

def box28422_14_gram24 : Tree 12 := .close 1 0x7043
private theorem box28422_14_gram24_checked : box28422_14_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram24_run (by decide +kernel)

private def box28422_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram23_right.bind (run row28422Orientation.signs 2 0x95a3a974))).map Grid.toRows)
private def box28422_14_gram25_run0 : Option (Grid 12) := box28422_14_gram25_run0Rows.map Grid.ofRows
private theorem box28422_14_gram25_run0_eq : (box28422_14_gram23_right.bind (run row28422Orientation.signs 2 0x95a3a974)) = box28422_14_gram25_run0 := by decide +kernel

private theorem box28422_14_gram25_run : box28422_14_gram23_right.bind (run row28422Orientation.signs 2 0x95a3a974) = box28422_14_gram25_run0 :=
  box28422_14_gram25_run0_eq

private def box28422_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram25_run0 0 0 0 7 (198044980524768) false).map Grid.toRows)
private def box28422_14_gram25_left : Option (Grid 12) := box28422_14_gram25_leftRows.map Grid.ofRows
private theorem box28422_14_gram25_left_eq : splitChild? row28422Orientation.signs box28422_14_gram25_run0 0 0 0 7 (198044980524768) false = box28422_14_gram25_left := by decide +kernel

private def box28422_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram25_run0 0 0 0 7 (198044980524768) true).map Grid.toRows)
private def box28422_14_gram25_right : Option (Grid 12) := box28422_14_gram25_rightRows.map Grid.ofRows
private theorem box28422_14_gram25_right_eq : splitChild? row28422Orientation.signs box28422_14_gram25_run0 0 0 0 7 (198044980524768) true = box28422_14_gram25_right := by decide +kernel

private def box28422_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram25_left.bind (run row28422Orientation.signs 21 0x6197b05176925091957142319270713021306120a09775a3978392838273217375904270327073407140))).map Grid.toRows)
private def box28422_14_gram26_run0 : Option (Grid 12) := box28422_14_gram26_run0Rows.map Grid.ofRows
private theorem box28422_14_gram26_run0_eq : (box28422_14_gram25_left.bind (run row28422Orientation.signs 21 0x6197b05176925091957142319270713021306120a09775a3978392838273217375904270327073407140)) = box28422_14_gram26_run0 := by decide +kernel

private theorem box28422_14_gram26_run : box28422_14_gram25_left.bind (run row28422Orientation.signs 21 0x6197b05176925091957142319270713021306120a09775a3978392838273217375904270327073407140) = box28422_14_gram26_run0 :=
  box28422_14_gram26_run0_eq

private def box28422_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram26_run0 0 0 4 7 (-128212806923628) false).map Grid.toRows)
private def box28422_14_gram26_left : Option (Grid 12) := box28422_14_gram26_leftRows.map Grid.ofRows
private theorem box28422_14_gram26_left_eq : splitChild? row28422Orientation.signs box28422_14_gram26_run0 0 0 4 7 (-128212806923628) false = box28422_14_gram26_left := by decide +kernel

private def box28422_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram26_run0 0 0 4 7 (-128212806923628) true).map Grid.toRows)
private def box28422_14_gram26_right : Option (Grid 12) := box28422_14_gram26_rightRows.map Grid.ofRows
private theorem box28422_14_gram26_right_eq : splitChild? row28422Orientation.signs box28422_14_gram26_run0 0 0 4 7 (-128212806923628) true = box28422_14_gram26_right := by decide +kernel

private def box28422_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram26_left.bind (run row28422Orientation.signs 32 0x91766175716575a47194763275325491539195716571547163715261734097302130321061979576719475a36573217376327032537171909740734097302130321063972173974376927032637192713270974073407140))).map Grid.toRows)
private def box28422_14_gram27_run0 : Option (Grid 12) := box28422_14_gram27_run0Rows.map Grid.ofRows
private theorem box28422_14_gram27_run0_eq : (box28422_14_gram26_left.bind (run row28422Orientation.signs 32 0x91766175716575a47194763275325491539195716571547163715261734097302130321061979576719475a36573217376327032537171909740734097302130321063972173974376927032637192713270974073407140)) = box28422_14_gram27_run0 := by decide +kernel

private def box28422_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram27_run0.bind (run row28422Orientation.signs 12 0x91766175716575a471947632753254915391957165715471))).map Grid.toRows)
private def box28422_14_gram27_run32 : Option (Grid 12) := box28422_14_gram27_run32Rows.map Grid.ofRows
private theorem box28422_14_gram27_run32_eq : (box28422_14_gram27_run0.bind (run row28422Orientation.signs 12 0x91766175716575a471947632753254915391957165715471)) = box28422_14_gram27_run32 := by decide +kernel

private theorem box28422_14_gram27_run : box28422_14_gram26_left.bind (run row28422Orientation.signs 44 0x91766175716575a47194763275325491539195716571547163715261734097302130321061979576719475a36573217376327032537171909740734097302130321063972173974376927032637192713270974073407140) = box28422_14_gram27_run32 :=
  run_from_eq row28422Orientation.signs 32 12 0x91766175716575a47194763275325491539195716571547163715261734097302130321061979576719475a36573217376327032537171909740734097302130321063972173974376927032637192713270974073407140 box28422_14_gram27_run0_eq (box28422_14_gram27_run32_eq)

def box28422_14_gram27 : Tree 12 := .close 44 0x91766175716575a47194763275325491539195716571547163715261734097302130321061979576719475a36573217376327032537171909740734097302130321063972173974376927032637192713270974073407140
private theorem box28422_14_gram27_checked : box28422_14_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram27_run (by decide +kernel)

private def box28422_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram26_right.bind (run row28422Orientation.signs 32 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba90639761976097b1a5819360727632b051b9a0ba90a190a9406397b084a07475a38493928321737692b4325491509198719571b4716371537182719270427097407140))).map Grid.toRows)
private def box28422_14_gram28_run0 : Option (Grid 12) := box28422_14_gram28_run0Rows.map Grid.ofRows
private theorem box28422_14_gram28_run0_eq : (box28422_14_gram26_right.bind (run row28422Orientation.signs 32 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba90639761976097b1a5819360727632b051b9a0ba90a190a9406397b084a07475a38493928321737692b4325491509198719571b4716371537182719270427097407140)) = box28422_14_gram28_run0 := by decide +kernel

private def box28422_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram28_run0.bind (run row28422Orientation.signs 32 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba906397))).map Grid.toRows)
private def box28422_14_gram28_run32 : Option (Grid 12) := box28422_14_gram28_run32Rows.map Grid.ofRows
private theorem box28422_14_gram28_run32_eq : (box28422_14_gram28_run0.bind (run row28422Orientation.signs 32 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba906397)) = box28422_14_gram28_run32 := by decide +kernel

private def box28422_14_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram28_run32.bind (run row28422Orientation.signs 8 0x7240421021b821b7b796b296b1a57632))).map Grid.toRows)
private def box28422_14_gram28_run64 : Option (Grid 12) := box28422_14_gram28_run64Rows.map Grid.ofRows
private theorem box28422_14_gram28_run64_eq : (box28422_14_gram28_run32.bind (run row28422Orientation.signs 8 0x7240421021b821b7b796b296b1a57632)) = box28422_14_gram28_run64 := by decide +kernel

private theorem box28422_14_gram28_run : box28422_14_gram26_right.bind (run row28422Orientation.signs 72 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba90639761976097b1a5819360727632b051b9a0ba90a190a9406397b084a07475a38493928321737692b4325491509198719571b4716371537182719270427097407140) = box28422_14_gram28_run64 :=
  run_from_eq row28422Orientation.signs 32 40 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba90639761976097b1a5819360727632b051b9a0ba90a190a9406397b084a07475a38493928321737692b4325491509198719571b4716371537182719270427097407140 box28422_14_gram28_run0_eq (run_from_eq row28422Orientation.signs 32 8 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba906397 box28422_14_gram28_run32_eq (box28422_14_gram28_run64_eq))

def box28422_14_gram28 : Tree 12 := .close 72 0x7240421021b821b7b796b296b1a57632b981b7816371ba51ba906197b1a5b084b9837632b091b4716371b761b451b321ba906197b296b1a5b084849376325491b09198719571b061b451b9a0ba90639761976097b1a5819360727632b051b9a0ba90a190a9406397b084a07475a38493928321737692b4325491509198719571b4716371537182719270427097407140
private theorem box28422_14_gram28_checked : box28422_14_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram28_run (by decide +kernel)

def box28422_14_gram26 : Tree 12 := .split 21 0x6197b05176925091957142319270713021306120a09775a3978392838273217375904270327073407140 4 7 (-128212806923628) box28422_14_gram27 box28422_14_gram28
private theorem box28422_14_gram26_checked : box28422_14_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram26_run box28422_14_gram26_left_eq box28422_14_gram26_right_eq box28422_14_gram27_checked box28422_14_gram28_checked

private def box28422_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram25_right.bind (run row28422Orientation.signs 2 0x70437320))).map Grid.toRows)
private def box28422_14_gram29_run0 : Option (Grid 12) := box28422_14_gram29_run0Rows.map Grid.ofRows
private theorem box28422_14_gram29_run0_eq : (box28422_14_gram25_right.bind (run row28422Orientation.signs 2 0x70437320)) = box28422_14_gram29_run0 := by decide +kernel

private theorem box28422_14_gram29_run : box28422_14_gram25_right.bind (run row28422Orientation.signs 2 0x70437320) = box28422_14_gram29_run0 :=
  box28422_14_gram29_run0_eq

def box28422_14_gram29 : Tree 12 := .close 2 0x70437320
private theorem box28422_14_gram29_checked : box28422_14_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram29_run (by decide +kernel)

def box28422_14_gram25 : Tree 12 := .split 2 0x95a3a974 0 7 (198044980524768) box28422_14_gram26 box28422_14_gram29
private theorem box28422_14_gram25_checked : box28422_14_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram25_run box28422_14_gram25_left_eq box28422_14_gram25_right_eq box28422_14_gram26_checked box28422_14_gram29_checked

def box28422_14_gram23 : Tree 12 := .split 4 0x8074978397407320 4 7 (-137371721846648) box28422_14_gram24 box28422_14_gram25
private theorem box28422_14_gram23_checked : box28422_14_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram23_run box28422_14_gram23_left_eq box28422_14_gram23_right_eq box28422_14_gram24_checked box28422_14_gram25_checked

def box28422_14_gram15 : Tree 12 := .split 1 0x7184 0 7 (186760539307031) box28422_14_gram16 box28422_14_gram23
private theorem box28422_14_gram15_checked : box28422_14_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram15_run box28422_14_gram15_left_eq box28422_14_gram15_right_eq box28422_14_gram16_checked box28422_14_gram23_checked

def box28422_14_gram13 : Tree 12 := .split 1 0x7320 4 7 (-155689551692688) box28422_14_gram14 box28422_14_gram15
private theorem box28422_14_gram13_checked : box28422_14_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram13_run box28422_14_gram13_left_eq box28422_14_gram13_right_eq box28422_14_gram14_checked box28422_14_gram15_checked

def box28422_14_gram7 : Tree 12 := .split 1 0x97a4 0 7 (164191656871557) box28422_14_gram8 box28422_14_gram13
theorem box28422_14_gram7_checked : box28422_14_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram7_run box28422_14_gram7_left_eq box28422_14_gram7_right_eq box28422_14_gram8_checked box28422_14_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

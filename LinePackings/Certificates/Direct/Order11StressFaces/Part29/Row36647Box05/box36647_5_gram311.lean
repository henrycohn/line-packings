module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram311_run : box36647_5_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram1_right

private def box36647_5_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram1_right 0 0 5 6 (94653691289030) false).map Grid.toRows)
private def box36647_5_gram311_left : Option (Grid 11) := box36647_5_gram311_leftRows.map Grid.ofRows
private theorem box36647_5_gram311_left_eq : splitChild? row36647Orientation.signs box36647_5_gram1_right 0 0 5 6 (94653691289030) false = box36647_5_gram311_left := by decide +kernel

private def box36647_5_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram1_right 0 0 5 6 (94653691289030) true).map Grid.toRows)
private def box36647_5_gram311_right : Option (Grid 11) := box36647_5_gram311_rightRows.map Grid.ofRows
private theorem box36647_5_gram311_right_eq : splitChild? row36647Orientation.signs box36647_5_gram1_right 0 0 5 6 (94653691289030) true = box36647_5_gram311_right := by decide +kernel

private def box36647_5_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram311_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_5_gram312_run0 : Option (Grid 11) := box36647_5_gram312_run0Rows.map Grid.ofRows
private theorem box36647_5_gram312_run0_eq : (box36647_5_gram311_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_5_gram312_run0 := by decide +kernel

private theorem box36647_5_gram312_run : box36647_5_gram311_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_5_gram312_run0 :=
  box36647_5_gram312_run0_eq

private def box36647_5_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram312_run0 0 0 4 5 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram312_left : Option (Grid 11) := box36647_5_gram312_leftRows.map Grid.ofRows
private theorem box36647_5_gram312_left_eq : splitChild? row36647Orientation.signs box36647_5_gram312_run0 0 0 4 5 (43582074770383) false = box36647_5_gram312_left := by decide +kernel

private def box36647_5_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram312_run0 0 0 4 5 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram312_right : Option (Grid 11) := box36647_5_gram312_rightRows.map Grid.ofRows
private theorem box36647_5_gram312_right_eq : splitChild? row36647Orientation.signs box36647_5_gram312_run0 0 0 4 5 (43582074770383) true = box36647_5_gram312_right := by decide +kernel

private def box36647_5_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram312_left.bind (run row36647Orientation.signs 2 0xa4514251))).map Grid.toRows)
private def box36647_5_gram313_run0 : Option (Grid 11) := box36647_5_gram313_run0Rows.map Grid.ofRows
private theorem box36647_5_gram313_run0_eq : (box36647_5_gram312_left.bind (run row36647Orientation.signs 2 0xa4514251)) = box36647_5_gram313_run0 := by decide +kernel

private theorem box36647_5_gram313_run : box36647_5_gram312_left.bind (run row36647Orientation.signs 2 0xa4514251) = box36647_5_gram313_run0 :=
  box36647_5_gram313_run0_eq

private def box36647_5_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram313_run0 0 0 4 6 (-43582074770383) false).map Grid.toRows)
private def box36647_5_gram313_left : Option (Grid 11) := box36647_5_gram313_leftRows.map Grid.ofRows
private theorem box36647_5_gram313_left_eq : splitChild? row36647Orientation.signs box36647_5_gram313_run0 0 0 4 6 (-43582074770383) false = box36647_5_gram313_left := by decide +kernel

private def box36647_5_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram313_run0 0 0 4 6 (-43582074770383) true).map Grid.toRows)
private def box36647_5_gram313_right : Option (Grid 11) := box36647_5_gram313_rightRows.map Grid.ofRows
private theorem box36647_5_gram313_right_eq : splitChild? row36647Orientation.signs box36647_5_gram313_run0 0 0 4 6 (-43582074770383) true = box36647_5_gram313_right := by decide +kernel

private def box36647_5_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram313_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564))).map Grid.toRows)
private def box36647_5_gram314_run0 : Option (Grid 11) := box36647_5_gram314_run0Rows.map Grid.ofRows
private theorem box36647_5_gram314_run0_eq : (box36647_5_gram313_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564)) = box36647_5_gram314_run0 := by decide +kernel

private theorem box36647_5_gram314_run : box36647_5_gram313_left.bind (run row36647Orientation.signs 5 0x42a621a6619491549564) = box36647_5_gram314_run0 :=
  box36647_5_gram314_run0_eq

private def box36647_5_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram314_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram314_left : Option (Grid 11) := box36647_5_gram314_leftRows.map Grid.ofRows
private theorem box36647_5_gram314_left_eq : splitChild? row36647Orientation.signs box36647_5_gram314_run0 0 0 5 6 (43582074770383) false = box36647_5_gram314_left := by decide +kernel

private def box36647_5_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram314_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram314_right : Option (Grid 11) := box36647_5_gram314_rightRows.map Grid.ofRows
private theorem box36647_5_gram314_right_eq : splitChild? row36647Orientation.signs box36647_5_gram314_run0 0 0 5 6 (43582074770383) true = box36647_5_gram314_right := by decide +kernel

private def box36647_5_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram314_left.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546161a5a2659564))).map Grid.toRows)
private def box36647_5_gram315_run0 : Option (Grid 11) := box36647_5_gram315_run0Rows.map Grid.ofRows
private theorem box36647_5_gram315_run0_eq : (box36647_5_gram314_left.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546161a5a2659564)) = box36647_5_gram315_run0 := by decide +kernel

private def box36647_5_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram315_run0.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a9649564))).map Grid.toRows)
private def box36647_5_gram315_run8 : Option (Grid 11) := box36647_5_gram315_run8Rows.map Grid.ofRows
private theorem box36647_5_gram315_run8_eq : (box36647_5_gram315_run0.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a9649564)) = box36647_5_gram315_run8 := by decide +kernel

private def box36647_5_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram315_run8.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a6))).map Grid.toRows)
private def box36647_5_gram315_run16 : Option (Grid 11) := box36647_5_gram315_run16Rows.map Grid.ofRows
private theorem box36647_5_gram315_run16_eq : (box36647_5_gram315_run8.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a6)) = box36647_5_gram315_run16 := by decide +kernel

private def box36647_5_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram315_run16.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a964856491648164))).map Grid.toRows)
private def box36647_5_gram315_run24 : Option (Grid 11) := box36647_5_gram315_run24Rows.map Grid.ofRows
private theorem box36647_5_gram315_run24_eq : (box36647_5_gram315_run16.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a964856491648164)) = box36647_5_gram315_run24 := by decide +kernel

private def box36647_5_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram315_run24.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a54265))).map Grid.toRows)
private def box36647_5_gram315_run32 : Option (Grid 11) := box36647_5_gram315_run32Rows.map Grid.ofRows
private theorem box36647_5_gram315_run32_eq : (box36647_5_gram315_run24.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a54265)) = box36647_5_gram315_run32 := by decide +kernel

private def box36647_5_gram315_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram315_run32.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a1))).map Grid.toRows)
private def box36647_5_gram315_run40 : Option (Grid 11) := box36647_5_gram315_run40Rows.map Grid.ofRows
private theorem box36647_5_gram315_run40_eq : (box36647_5_gram315_run32.bind (run row36647Orientation.signs 8 0x906292707296907576546054708387927492806250626052984286a1)) = box36647_5_gram315_run40 := by decide +kernel

private def box36647_5_gram315_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram315_run40.bind (run row36647Orientation.signs 6 0x906292707296907576546054))).map Grid.toRows)
private def box36647_5_gram315_run48 : Option (Grid 11) := box36647_5_gram315_run48Rows.map Grid.ofRows
private theorem box36647_5_gram315_run48_eq : (box36647_5_gram315_run40.bind (run row36647Orientation.signs 6 0x906292707296907576546054)) = box36647_5_gram315_run48 := by decide +kernel

private theorem box36647_5_gram315_run : box36647_5_gram314_left.bind (run row36647Orientation.signs 54 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546161a5a2659564) = box36647_5_gram315_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546161a5a2659564 box36647_5_gram315_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a9649564 box36647_5_gram315_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a6 box36647_5_gram315_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a964856491648164 box36647_5_gram315_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a54265 box36647_5_gram315_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x906292707296907576546054708387927492806250626052984286a1 box36647_5_gram315_run40_eq (box36647_5_gram315_run48_eq))))))

def box36647_5_gram315 : Tree 11 := .close 54 0x906292707296907576546054708387927492806250626052984286a15061904160414021421092a682a542652165406598a46194a96485649164816491548154a9626052a4615461502192a686a5a965a465a26521656194a96495648564915465a2a461546161a5a2659564
private theorem box36647_5_gram315_checked : box36647_5_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram314_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram315_run (by decide +kernel)

private def box36647_5_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram314_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_5_gram316_run0 : Option (Grid 11) := box36647_5_gram316_run0Rows.map Grid.ofRows
private theorem box36647_5_gram316_run0_eq : (box36647_5_gram314_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_5_gram316_run0 := by decide +kernel

private theorem box36647_5_gram316_run : box36647_5_gram314_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_5_gram316_run0 :=
  box36647_5_gram316_run0_eq

private def box36647_5_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram316_run0 0 0 4 5 (18046266511059) false).map Grid.toRows)
private def box36647_5_gram316_left : Option (Grid 11) := box36647_5_gram316_leftRows.map Grid.ofRows
private theorem box36647_5_gram316_left_eq : splitChild? row36647Orientation.signs box36647_5_gram316_run0 0 0 4 5 (18046266511059) false = box36647_5_gram316_left := by decide +kernel

private def box36647_5_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram316_run0 0 0 4 5 (18046266511059) true).map Grid.toRows)
private def box36647_5_gram316_right : Option (Grid 11) := box36647_5_gram316_rightRows.map Grid.ofRows
private theorem box36647_5_gram316_right_eq : splitChild? row36647Orientation.signs box36647_5_gram316_run0 0 0 4 5 (18046266511059) true = box36647_5_gram316_right := by decide +kernel

private def box36647_5_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram316_left.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021312021a686a542656194956485649154))).map Grid.toRows)
private def box36647_5_gram317_run0 : Option (Grid 11) := box36647_5_gram317_run0Rows.map Grid.ofRows
private theorem box36647_5_gram317_run0_eq : (box36647_5_gram316_left.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021312021a686a542656194956485649154)) = box36647_5_gram317_run0 := by decide +kernel

private def box36647_5_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run0.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021))).map Grid.toRows)
private def box36647_5_gram317_run8 : Option (Grid 11) := box36647_5_gram317_run8Rows.map Grid.ofRows
private theorem box36647_5_gram317_run8_eq : (box36647_5_gram317_run0.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021)) = box36647_5_gram317_run8 := by decide +kernel

private def box36647_5_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run8.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a150616041421040658164815460545062))).map Grid.toRows)
private def box36647_5_gram317_run16 : Option (Grid 11) := box36647_5_gram317_run16Rows.map Grid.ofRows
private theorem box36647_5_gram317_run16_eq : (box36647_5_gram317_run8.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a150616041421040658164815460545062)) = box36647_5_gram317_run16 := by decide +kernel

private def box36647_5_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run16.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1))).map Grid.toRows)
private def box36647_5_gram317_run24 : Option (Grid 11) := box36647_5_gram317_run24Rows.map Grid.ofRows
private theorem box36647_5_gram317_run24_eq : (box36647_5_gram317_run16.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1)) = box36647_5_gram317_run24 := by decide +kernel

private def box36647_5_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run24.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065))).map Grid.toRows)
private def box36647_5_gram317_run32 : Option (Grid 11) := box36647_5_gram317_run32Rows.map Grid.ofRows
private theorem box36647_5_gram317_run32_eq : (box36647_5_gram317_run24.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065)) = box36647_5_gram317_run32 := by decide +kernel

private def box36647_5_gram317_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run32.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a150619041))).map Grid.toRows)
private def box36647_5_gram317_run40 : Option (Grid 11) := box36647_5_gram317_run40Rows.map Grid.ofRows
private theorem box36647_5_gram317_run40_eq : (box36647_5_gram317_run32.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a150619041)) = box36647_5_gram317_run40 := by decide +kernel

private def box36647_5_gram317_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run40.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a59075507498649564856482648164725470547083807387927492709293728062))).map Grid.toRows)
private def box36647_5_gram317_run48 : Option (Grid 11) := box36647_5_gram317_run48Rows.map Grid.ofRows
private theorem box36647_5_gram317_run48_eq : (box36647_5_gram317_run40.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a59075507498649564856482648164725470547083807387927492709293728062)) = box36647_5_gram317_run48 := by decide +kernel

private def box36647_5_gram317_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run48.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254))).map Grid.toRows)
private def box36647_5_gram317_run56 : Option (Grid 11) := box36647_5_gram317_run56Rows.map Grid.ofRows
private theorem box36647_5_gram317_run56_eq : (box36647_5_gram317_run48.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a590755074986495648564826481647254)) = box36647_5_gram317_run56 := by decide +kernel

private def box36647_5_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run56.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a5))).map Grid.toRows)
private def box36647_5_gram317_run64 : Option (Grid 11) := box36647_5_gram317_run64Rows.map Grid.ofRows
private theorem box36647_5_gram317_run64_eq : (box36647_5_gram317_run56.bind (run row36647Orientation.signs 8 0x703232817290329093703120329882969286218682a5)) = box36647_5_gram317_run64 := by decide +kernel

private def box36647_5_gram317_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram317_run64.bind (run row36647Orientation.signs 3 0x703232817290))).map Grid.toRows)
private def box36647_5_gram317_run72 : Option (Grid 11) := box36647_5_gram317_run72Rows.map Grid.ofRows
private theorem box36647_5_gram317_run72_eq : (box36647_5_gram317_run64.bind (run row36647Orientation.signs 3 0x703232817290)) = box36647_5_gram317_run72 := by decide +kernel

private theorem box36647_5_gram317_run : box36647_5_gram316_left.bind (run row36647Orientation.signs 75 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021312021a686a542656194956485649154) = box36647_5_gram317_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021312021a686a542656194956485649154 box36647_5_gram317_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021 box36647_5_gram317_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a150616041421040658164815460545062 box36647_5_gram317_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1 box36647_5_gram317_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065 box36647_5_gram317_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a150619041 box36647_5_gram317_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x703232817290329093703120329882969286218682a59075507498649564856482648164725470547083807387927492709293728062 box36647_5_gram317_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x703232817290329093703120329882969286218682a590755074986495648564826481647254 box36647_5_gram317_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x703232817290329093703120329882969286218682a5 box36647_5_gram317_run64_eq (box36647_5_gram317_run72_eq)))))))))

def box36647_5_gram317 : Tree 11 := .close 75 0x703232817290329093703120329882969286218682a590755074986495648564826481647254705470838073879274927092937280625062645261526052654286a1506190414210321021a69286918682a5a2654065986485648164605450626052654286a1506160414210406581648154605450625061604186a561948564915440515021312021a686a542656194956485649154
private theorem box36647_5_gram317_checked : box36647_5_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram316_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram317_run (by decide +kernel)

private def box36647_5_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram316_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram318_run0 : Option (Grid 11) := box36647_5_gram318_run0Rows.map Grid.ofRows
private theorem box36647_5_gram318_run0_eq : (box36647_5_gram316_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram318_run0 := by decide +kernel

private theorem box36647_5_gram318_run : box36647_5_gram316_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_5_gram318_run0 :=
  box36647_5_gram318_run0_eq

def box36647_5_gram318 : Tree 11 := .close 2 0x65424251
private theorem box36647_5_gram318_checked : box36647_5_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram316_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram318_run (by decide +kernel)

def box36647_5_gram316 : Tree 11 := .split 2 0xa2656152 4 5 (18046266511059) box36647_5_gram317 box36647_5_gram318
private theorem box36647_5_gram316_checked : box36647_5_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram314_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram316_run box36647_5_gram316_left_eq box36647_5_gram316_right_eq box36647_5_gram317_checked box36647_5_gram318_checked

def box36647_5_gram314 : Tree 11 := .split 5 0x42a621a6619491549564 5 6 (43582074770383) box36647_5_gram315 box36647_5_gram316
private theorem box36647_5_gram314_checked : box36647_5_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram314_run box36647_5_gram314_left_eq box36647_5_gram314_right_eq box36647_5_gram315_checked box36647_5_gram316_checked

private def box36647_5_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram313_right.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296a265a964a462a452654292a64296a964))).map Grid.toRows)
private def box36647_5_gram319_run0 : Option (Grid 11) := box36647_5_gram319_run0Rows.map Grid.ofRows
private theorem box36647_5_gram319_run0_eq : (box36647_5_gram313_right.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296a265a964a462a452654292a64296a964)) = box36647_5_gram319_run0 := by decide +kernel

private def box36647_5_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram319_run0.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296))).map Grid.toRows)
private def box36647_5_gram319_run8 : Option (Grid 11) := box36647_5_gram319_run8Rows.map Grid.ofRows
private theorem box36647_5_gram319_run8_eq : (box36647_5_gram319_run0.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296)) = box36647_5_gram319_run8 := by decide +kernel

private def box36647_5_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram319_run8.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a6))).map Grid.toRows)
private def box36647_5_gram319_run16 : Option (Grid 11) := box36647_5_gram319_run16Rows.map Grid.ofRows
private theorem box36647_5_gram319_run16_eq : (box36647_5_gram319_run8.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a6)) = box36647_5_gram319_run16 := by decide +kernel

private def box36647_5_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram319_run16.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574))).map Grid.toRows)
private def box36647_5_gram319_run24 : Option (Grid 11) := box36647_5_gram319_run24Rows.map Grid.ofRows
private theorem box36647_5_gram319_run24_eq : (box36647_5_gram319_run16.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574)) = box36647_5_gram319_run24 := by decide +kernel

private def box36647_5_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram319_run24.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a964726476547692))).map Grid.toRows)
private def box36647_5_gram319_run32 : Option (Grid 11) := box36647_5_gram319_run32Rows.map Grid.ofRows
private theorem box36647_5_gram319_run32_eq : (box36647_5_gram319_run24.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562654292a6a29672964296a964726476547692)) = box36647_5_gram319_run32 := by decide +kernel

private def box36647_5_gram319_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram319_run32.bind (run row36647Orientation.signs 8 0x429692759564726476927492647295626542))).map Grid.toRows)
private def box36647_5_gram319_run40 : Option (Grid 11) := box36647_5_gram319_run40Rows.map Grid.ofRows
private theorem box36647_5_gram319_run40_eq : (box36647_5_gram319_run32.bind (run row36647Orientation.signs 8 0x429692759564726476927492647295626542)) = box36647_5_gram319_run40 := by decide +kernel

private def box36647_5_gram319_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram319_run40.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_5_gram319_run48 : Option (Grid 11) := box36647_5_gram319_run48Rows.map Grid.ofRows
private theorem box36647_5_gram319_run48_eq : (box36647_5_gram319_run40.bind (run row36647Orientation.signs 1 0x4296)) = box36647_5_gram319_run48 := by decide +kernel

private theorem box36647_5_gram319_run : box36647_5_gram313_right.bind (run row36647Orientation.signs 49 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296a265a964a462a452654292a64296a964) = box36647_5_gram319_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296a265a964a462a452654292a64296a964 box36647_5_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296 box36647_5_gram319_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a6 box36647_5_gram319_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574 box36647_5_gram319_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x42969275956472647692749264729562654292a6a29672964296a964726476547692 box36647_5_gram319_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x429692759564726476927492647295626542 box36647_5_gram319_run40_eq (box36647_5_gram319_run48_eq))))))

def box36647_5_gram319 : Tree 11 := .close 49 0x42969275956472647692749264729562654292a6a29672964296a9647264765476927492a962a452654292a64296a2656574a964726476927492a962a452654292a64296a265a964a962a462654292a64296a265a964a462a452654292a64296a964
private theorem box36647_5_gram319_checked : box36647_5_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram313_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram319_run (by decide +kernel)

def box36647_5_gram313 : Tree 11 := .split 2 0xa4514251 4 6 (-43582074770383) box36647_5_gram314 box36647_5_gram319
private theorem box36647_5_gram313_checked : box36647_5_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram312_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram313_run box36647_5_gram313_left_eq box36647_5_gram313_right_eq box36647_5_gram314_checked box36647_5_gram319_checked

private def box36647_5_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram312_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram320_run0 : Option (Grid 11) := box36647_5_gram320_run0Rows.map Grid.ofRows
private theorem box36647_5_gram320_run0_eq : (box36647_5_gram312_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram320_run0 := by decide +kernel

private theorem box36647_5_gram320_run : box36647_5_gram312_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_5_gram320_run0 :=
  box36647_5_gram320_run0_eq

private def box36647_5_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram320_run0 0 0 4 6 (-43582074770383) false).map Grid.toRows)
private def box36647_5_gram320_left : Option (Grid 11) := box36647_5_gram320_leftRows.map Grid.ofRows
private theorem box36647_5_gram320_left_eq : splitChild? row36647Orientation.signs box36647_5_gram320_run0 0 0 4 6 (-43582074770383) false = box36647_5_gram320_left := by decide +kernel

private def box36647_5_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram320_run0 0 0 4 6 (-43582074770383) true).map Grid.toRows)
private def box36647_5_gram320_right : Option (Grid 11) := box36647_5_gram320_rightRows.map Grid.ofRows
private theorem box36647_5_gram320_right_eq : splitChild? row36647Orientation.signs box36647_5_gram320_run0 0 0 4 6 (-43582074770383) true = box36647_5_gram320_right := by decide +kernel

private theorem box36647_5_gram321_run : box36647_5_gram320_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram320_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram320_left

private def box36647_5_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram320_left 0 0 5 6 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram321_left : Option (Grid 11) := box36647_5_gram321_leftRows.map Grid.ofRows
private theorem box36647_5_gram321_left_eq : splitChild? row36647Orientation.signs box36647_5_gram320_left 0 0 5 6 (43582074770383) false = box36647_5_gram321_left := by decide +kernel

private def box36647_5_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram320_left 0 0 5 6 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram321_right : Option (Grid 11) := box36647_5_gram321_rightRows.map Grid.ofRows
private theorem box36647_5_gram321_right_eq : splitChild? row36647Orientation.signs box36647_5_gram320_left 0 0 5 6 (43582074770383) true = box36647_5_gram321_right := by decide +kernel

private def box36647_5_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram321_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564))).map Grid.toRows)
private def box36647_5_gram322_run0 : Option (Grid 11) := box36647_5_gram322_run0Rows.map Grid.ofRows
private theorem box36647_5_gram322_run0_eq : (box36647_5_gram321_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564)) = box36647_5_gram322_run0 := by decide +kernel

private theorem box36647_5_gram322_run : box36647_5_gram321_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564) = box36647_5_gram322_run0 :=
  box36647_5_gram322_run0_eq

def box36647_5_gram322 : Tree 11 := .close 5 0x65416194915461a59564
private theorem box36647_5_gram322_checked : box36647_5_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram321_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram322_run (by decide +kernel)

private def box36647_5_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram321_right.bind (run row36647Orientation.signs 4 0x9564654242a6a465))).map Grid.toRows)
private def box36647_5_gram323_run0 : Option (Grid 11) := box36647_5_gram323_run0Rows.map Grid.ofRows
private theorem box36647_5_gram323_run0_eq : (box36647_5_gram321_right.bind (run row36647Orientation.signs 4 0x9564654242a6a465)) = box36647_5_gram323_run0 := by decide +kernel

private theorem box36647_5_gram323_run : box36647_5_gram321_right.bind (run row36647Orientation.signs 4 0x9564654242a6a465) = box36647_5_gram323_run0 :=
  box36647_5_gram323_run0_eq

private def box36647_5_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram323_run0 0 0 4 5 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram323_left : Option (Grid 11) := box36647_5_gram323_leftRows.map Grid.ofRows
private theorem box36647_5_gram323_left_eq : splitChild? row36647Orientation.signs box36647_5_gram323_run0 0 0 4 5 (69117883029706) false = box36647_5_gram323_left := by decide +kernel

private def box36647_5_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram323_run0 0 0 4 5 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram323_right : Option (Grid 11) := box36647_5_gram323_rightRows.map Grid.ofRows
private theorem box36647_5_gram323_right_eq : splitChild? row36647Orientation.signs box36647_5_gram323_run0 0 0 4 5 (69117883029706) true = box36647_5_gram323_right := by decide +kernel

private def box36647_5_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram323_left.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251))).map Grid.toRows)
private def box36647_5_gram324_run0 : Option (Grid 11) := box36647_5_gram324_run0Rows.map Grid.ofRows
private theorem box36647_5_gram324_run0_eq : (box36647_5_gram323_left.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251)) = box36647_5_gram324_run0 := by decide +kernel

private theorem box36647_5_gram324_run : box36647_5_gram323_left.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251) = box36647_5_gram324_run0 :=
  box36647_5_gram324_run0_eq

def box36647_5_gram324 : Tree 11 := .close 7 0x654161a561949154645265424251
private theorem box36647_5_gram324_checked : box36647_5_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram323_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram324_run (by decide +kernel)

private def box36647_5_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram323_right.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251))).map Grid.toRows)
private def box36647_5_gram325_run0 : Option (Grid 11) := box36647_5_gram325_run0Rows.map Grid.ofRows
private theorem box36647_5_gram325_run0_eq : (box36647_5_gram323_right.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251)) = box36647_5_gram325_run0 := by decide +kernel

private theorem box36647_5_gram325_run : box36647_5_gram323_right.bind (run row36647Orientation.signs 7 0x654161a561949154645265424251) = box36647_5_gram325_run0 :=
  box36647_5_gram325_run0_eq

def box36647_5_gram325 : Tree 11 := .close 7 0x654161a561949154645265424251
private theorem box36647_5_gram325_checked : box36647_5_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram323_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram325_run (by decide +kernel)

def box36647_5_gram323 : Tree 11 := .split 4 0x9564654242a6a465 4 5 (69117883029706) box36647_5_gram324 box36647_5_gram325
private theorem box36647_5_gram323_checked : box36647_5_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram321_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram323_run box36647_5_gram323_left_eq box36647_5_gram323_right_eq box36647_5_gram324_checked box36647_5_gram325_checked

def box36647_5_gram321 : Tree 11 := .split 0 0x0 5 6 (43582074770383) box36647_5_gram322 box36647_5_gram323
private theorem box36647_5_gram321_checked : box36647_5_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram320_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram321_run box36647_5_gram321_left_eq box36647_5_gram321_right_eq box36647_5_gram322_checked box36647_5_gram323_checked

private def box36647_5_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram320_right.bind (run row36647Orientation.signs 8 0xa6526542425121a6429692a66184a964))).map Grid.toRows)
private def box36647_5_gram326_run0 : Option (Grid 11) := box36647_5_gram326_run0Rows.map Grid.ofRows
private theorem box36647_5_gram326_run0_eq : (box36647_5_gram320_right.bind (run row36647Orientation.signs 8 0xa6526542425121a6429692a66184a964)) = box36647_5_gram326_run0 := by decide +kernel

private theorem box36647_5_gram326_run : box36647_5_gram320_right.bind (run row36647Orientation.signs 8 0xa6526542425121a6429692a66184a964) = box36647_5_gram326_run0 :=
  box36647_5_gram326_run0_eq

def box36647_5_gram326 : Tree 11 := .close 8 0xa6526542425121a6429692a66184a964
private theorem box36647_5_gram326_checked : box36647_5_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram320_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram326_run (by decide +kernel)

def box36647_5_gram320 : Tree 11 := .split 1 0x4251 4 6 (-43582074770383) box36647_5_gram321 box36647_5_gram326
private theorem box36647_5_gram320_checked : box36647_5_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram312_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram320_run box36647_5_gram320_left_eq box36647_5_gram320_right_eq box36647_5_gram321_checked box36647_5_gram326_checked

def box36647_5_gram312 : Tree 11 := .split 2 0x61a5a265 4 5 (43582074770383) box36647_5_gram313 box36647_5_gram320
private theorem box36647_5_gram312_checked : box36647_5_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram311_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram312_run box36647_5_gram312_left_eq box36647_5_gram312_right_eq box36647_5_gram313_checked box36647_5_gram320_checked

private def box36647_5_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram311_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
private def box36647_5_gram327_run0 : Option (Grid 11) := box36647_5_gram327_run0Rows.map Grid.ofRows
private theorem box36647_5_gram327_run0_eq : (box36647_5_gram311_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_5_gram327_run0 := by decide +kernel

private theorem box36647_5_gram327_run : box36647_5_gram311_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_5_gram327_run0 :=
  box36647_5_gram327_run0_eq

private def box36647_5_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram327_run0 0 0 4 5 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram327_left : Option (Grid 11) := box36647_5_gram327_leftRows.map Grid.ofRows
private theorem box36647_5_gram327_left_eq : splitChild? row36647Orientation.signs box36647_5_gram327_run0 0 0 4 5 (43582074770383) false = box36647_5_gram327_left := by decide +kernel

private def box36647_5_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram327_run0 0 0 4 5 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram327_right : Option (Grid 11) := box36647_5_gram327_rightRows.map Grid.ofRows
private theorem box36647_5_gram327_right_eq : splitChild? row36647Orientation.signs box36647_5_gram327_run0 0 0 4 5 (43582074770383) true = box36647_5_gram327_right := by decide +kernel

private def box36647_5_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram327_left.bind (run row36647Orientation.signs 3 0x645242964251))).map Grid.toRows)
private def box36647_5_gram328_run0 : Option (Grid 11) := box36647_5_gram328_run0Rows.map Grid.ofRows
private theorem box36647_5_gram328_run0_eq : (box36647_5_gram327_left.bind (run row36647Orientation.signs 3 0x645242964251)) = box36647_5_gram328_run0 := by decide +kernel

private theorem box36647_5_gram328_run : box36647_5_gram327_left.bind (run row36647Orientation.signs 3 0x645242964251) = box36647_5_gram328_run0 :=
  box36647_5_gram328_run0_eq

private def box36647_5_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram328_run0 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram328_left : Option (Grid 11) := box36647_5_gram328_leftRows.map Grid.ofRows
private theorem box36647_5_gram328_left_eq : splitChild? row36647Orientation.signs box36647_5_gram328_run0 0 0 5 6 (145725307807677) false = box36647_5_gram328_left := by decide +kernel

private def box36647_5_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram328_run0 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram328_right : Option (Grid 11) := box36647_5_gram328_rightRows.map Grid.ofRows
private theorem box36647_5_gram328_right_eq : splitChild? row36647Orientation.signs box36647_5_gram328_run0 0 0 5 6 (145725307807677) true = box36647_5_gram328_right := by decide +kernel

private def box36647_5_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram328_left.bind (run row36647Orientation.signs 8 0x104240616051405150214265216561949164915461526542425121a6619495649154546264526152654242a6a265))).map Grid.toRows)
private def box36647_5_gram329_run0 : Option (Grid 11) := box36647_5_gram329_run0Rows.map Grid.ofRows
private theorem box36647_5_gram329_run0_eq : (box36647_5_gram328_left.bind (run row36647Orientation.signs 8 0x104240616051405150214265216561949164915461526542425121a6619495649154546264526152654242a6a265)) = box36647_5_gram329_run0 := by decide +kernel

private def box36647_5_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram329_run0.bind (run row36647Orientation.signs 8 0x104240616051405150214265216561949164915461526542425121a66194))).map Grid.toRows)
private def box36647_5_gram329_run8 : Option (Grid 11) := box36647_5_gram329_run8Rows.map Grid.ofRows
private theorem box36647_5_gram329_run8_eq : (box36647_5_gram329_run0.bind (run row36647Orientation.signs 8 0x104240616051405150214265216561949164915461526542425121a66194)) = box36647_5_gram329_run8 := by decide +kernel

private def box36647_5_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram329_run8.bind (run row36647Orientation.signs 7 0x1042406160514051502142652165))).map Grid.toRows)
private def box36647_5_gram329_run16 : Option (Grid 11) := box36647_5_gram329_run16Rows.map Grid.ofRows
private theorem box36647_5_gram329_run16_eq : (box36647_5_gram329_run8.bind (run row36647Orientation.signs 7 0x1042406160514051502142652165)) = box36647_5_gram329_run16 := by decide +kernel

private theorem box36647_5_gram329_run : box36647_5_gram328_left.bind (run row36647Orientation.signs 23 0x104240616051405150214265216561949164915461526542425121a6619495649154546264526152654242a6a265) = box36647_5_gram329_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x104240616051405150214265216561949164915461526542425121a6619495649154546264526152654242a6a265 box36647_5_gram329_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x104240616051405150214265216561949164915461526542425121a66194 box36647_5_gram329_run8_eq (box36647_5_gram329_run16_eq))

def box36647_5_gram329 : Tree 11 := .close 23 0x104240616051405150214265216561949164915461526542425121a6619495649154546264526152654242a6a265
private theorem box36647_5_gram329_checked : box36647_5_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram328_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram329_run (by decide +kernel)

private def box36647_5_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram328_right.bind (run row36647Orientation.signs 8 0x52645462645265424265654242a6a465a265))).map Grid.toRows)
private def box36647_5_gram330_run0 : Option (Grid 11) := box36647_5_gram330_run0Rows.map Grid.ofRows
private theorem box36647_5_gram330_run0_eq : (box36647_5_gram328_right.bind (run row36647Orientation.signs 8 0x52645462645265424265654242a6a465a265)) = box36647_5_gram330_run0 := by decide +kernel

private def box36647_5_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram330_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_5_gram330_run8 : Option (Grid 11) := box36647_5_gram330_run8Rows.map Grid.ofRows
private theorem box36647_5_gram330_run8_eq : (box36647_5_gram330_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_5_gram330_run8 := by decide +kernel

private theorem box36647_5_gram330_run : box36647_5_gram328_right.bind (run row36647Orientation.signs 9 0x52645462645265424265654242a6a465a265) = box36647_5_gram330_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x52645462645265424265654242a6a465a265 box36647_5_gram330_run0_eq (box36647_5_gram330_run8_eq)

def box36647_5_gram330 : Tree 11 := .close 9 0x52645462645265424265654242a6a465a265
private theorem box36647_5_gram330_checked : box36647_5_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram328_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram330_run (by decide +kernel)

def box36647_5_gram328 : Tree 11 := .split 3 0x645242964251 5 6 (145725307807677) box36647_5_gram329 box36647_5_gram330
private theorem box36647_5_gram328_checked : box36647_5_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram327_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram328_run box36647_5_gram328_left_eq box36647_5_gram328_right_eq box36647_5_gram329_checked box36647_5_gram330_checked

private def box36647_5_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram327_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram331_run0 : Option (Grid 11) := box36647_5_gram331_run0Rows.map Grid.ofRows
private theorem box36647_5_gram331_run0_eq : (box36647_5_gram327_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram331_run0 := by decide +kernel

private theorem box36647_5_gram331_run : box36647_5_gram327_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_5_gram331_run0 :=
  box36647_5_gram331_run0_eq

private def box36647_5_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram331_run0 0 0 4 6 (-43582074770383) false).map Grid.toRows)
private def box36647_5_gram331_left : Option (Grid 11) := box36647_5_gram331_leftRows.map Grid.ofRows
private theorem box36647_5_gram331_left_eq : splitChild? row36647Orientation.signs box36647_5_gram331_run0 0 0 4 6 (-43582074770383) false = box36647_5_gram331_left := by decide +kernel

private def box36647_5_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram331_run0 0 0 4 6 (-43582074770383) true).map Grid.toRows)
private def box36647_5_gram331_right : Option (Grid 11) := box36647_5_gram331_rightRows.map Grid.ofRows
private theorem box36647_5_gram331_right_eq : splitChild? row36647Orientation.signs box36647_5_gram331_run0 0 0 4 6 (-43582074770383) true = box36647_5_gram331_right := by decide +kernel

private theorem box36647_5_gram332_run : box36647_5_gram331_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram331_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram331_left

private def box36647_5_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram331_left 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram332_left : Option (Grid 11) := box36647_5_gram332_leftRows.map Grid.ofRows
private theorem box36647_5_gram332_left_eq : splitChild? row36647Orientation.signs box36647_5_gram331_left 0 0 5 6 (145725307807677) false = box36647_5_gram332_left := by decide +kernel

private def box36647_5_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram331_left 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram332_right : Option (Grid 11) := box36647_5_gram332_rightRows.map Grid.ofRows
private theorem box36647_5_gram332_right_eq : splitChild? row36647Orientation.signs box36647_5_gram331_left 0 0 5 6 (145725307807677) true = box36647_5_gram332_right := by decide +kernel

private def box36647_5_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram332_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265))).map Grid.toRows)
private def box36647_5_gram333_run0 : Option (Grid 11) := box36647_5_gram333_run0Rows.map Grid.ofRows
private theorem box36647_5_gram333_run0_eq : (box36647_5_gram332_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265)) = box36647_5_gram333_run0 := by decide +kernel

private theorem box36647_5_gram333_run : box36647_5_gram332_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265) = box36647_5_gram333_run0 :=
  box36647_5_gram333_run0_eq

def box36647_5_gram333 : Tree 11 := .close 6 0x6542425142a621a5a465a265
private theorem box36647_5_gram333_checked : box36647_5_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram332_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram333_run (by decide +kernel)

private def box36647_5_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram332_right.bind (run row36647Orientation.signs 8 0x4276769472646472746242979276769474624251429621a5a2657652))).map Grid.toRows)
private def box36647_5_gram334_run0 : Option (Grid 11) := box36647_5_gram334_run0Rows.map Grid.ofRows
private theorem box36647_5_gram334_run0_eq : (box36647_5_gram332_right.bind (run row36647Orientation.signs 8 0x4276769472646472746242979276769474624251429621a5a2657652)) = box36647_5_gram334_run0 := by decide +kernel

private def box36647_5_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram334_run0.bind (run row36647Orientation.signs 6 0x427676947264647274624297))).map Grid.toRows)
private def box36647_5_gram334_run8 : Option (Grid 11) := box36647_5_gram334_run8Rows.map Grid.ofRows
private theorem box36647_5_gram334_run8_eq : (box36647_5_gram334_run0.bind (run row36647Orientation.signs 6 0x427676947264647274624297)) = box36647_5_gram334_run8 := by decide +kernel

private theorem box36647_5_gram334_run : box36647_5_gram332_right.bind (run row36647Orientation.signs 14 0x4276769472646472746242979276769474624251429621a5a2657652) = box36647_5_gram334_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x4276769472646472746242979276769474624251429621a5a2657652 box36647_5_gram334_run0_eq (box36647_5_gram334_run8_eq)

def box36647_5_gram334 : Tree 11 := .close 14 0x4276769472646472746242979276769474624251429621a5a2657652
private theorem box36647_5_gram334_checked : box36647_5_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram332_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram334_run (by decide +kernel)

def box36647_5_gram332 : Tree 11 := .split 0 0x0 5 6 (145725307807677) box36647_5_gram333 box36647_5_gram334
private theorem box36647_5_gram332_checked : box36647_5_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram331_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram332_run box36647_5_gram332_left_eq box36647_5_gram332_right_eq box36647_5_gram333_checked box36647_5_gram334_checked

private def box36647_5_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram331_right.bind (run row36647Orientation.signs 7 0x5264647274627652764265424296))).map Grid.toRows)
private def box36647_5_gram335_run0 : Option (Grid 11) := box36647_5_gram335_run0Rows.map Grid.ofRows
private theorem box36647_5_gram335_run0_eq : (box36647_5_gram331_right.bind (run row36647Orientation.signs 7 0x5264647274627652764265424296)) = box36647_5_gram335_run0 := by decide +kernel

private theorem box36647_5_gram335_run : box36647_5_gram331_right.bind (run row36647Orientation.signs 7 0x5264647274627652764265424296) = box36647_5_gram335_run0 :=
  box36647_5_gram335_run0_eq

def box36647_5_gram335 : Tree 11 := .close 7 0x5264647274627652764265424296
private theorem box36647_5_gram335_checked : box36647_5_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram331_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram335_run (by decide +kernel)

def box36647_5_gram331 : Tree 11 := .split 1 0x4251 4 6 (-43582074770383) box36647_5_gram332 box36647_5_gram335
private theorem box36647_5_gram331_checked : box36647_5_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram327_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram331_run box36647_5_gram331_left_eq box36647_5_gram331_right_eq box36647_5_gram332_checked box36647_5_gram335_checked

def box36647_5_gram327 : Tree 11 := .split 2 0x92767652 4 5 (43582074770383) box36647_5_gram328 box36647_5_gram331
private theorem box36647_5_gram327_checked : box36647_5_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram311_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram327_run box36647_5_gram327_left_eq box36647_5_gram327_right_eq box36647_5_gram328_checked box36647_5_gram331_checked

def box36647_5_gram311 : Tree 11 := .split 0 0x0 5 6 (94653691289030) box36647_5_gram312 box36647_5_gram327
theorem box36647_5_gram311_checked : box36647_5_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram311_run box36647_5_gram311_left_eq box36647_5_gram311_right_eq box36647_5_gram312_checked box36647_5_gram327_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

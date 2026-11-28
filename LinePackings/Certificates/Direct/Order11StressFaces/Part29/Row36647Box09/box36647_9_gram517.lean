module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram517_run : box36647_9_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram1_right

private def box36647_9_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram1_right 0 0 5 6 (97923039720421) false).map Grid.toRows)
private def box36647_9_gram517_left : Option (Grid 11) := box36647_9_gram517_leftRows.map Grid.ofRows
private theorem box36647_9_gram517_left_eq : splitChild? row36647Orientation.signs box36647_9_gram1_right 0 0 5 6 (97923039720421) false = box36647_9_gram517_left := by decide +kernel

private def box36647_9_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram1_right 0 0 5 6 (97923039720421) true).map Grid.toRows)
private def box36647_9_gram517_right : Option (Grid 11) := box36647_9_gram517_rightRows.map Grid.ofRows
private theorem box36647_9_gram517_right_eq : splitChild? row36647Orientation.signs box36647_9_gram1_right 0 0 5 6 (97923039720421) true = box36647_9_gram517_right := by decide +kernel

private def box36647_9_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram517_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_9_gram518_run0 : Option (Grid 11) := box36647_9_gram518_run0Rows.map Grid.ofRows
private theorem box36647_9_gram518_run0_eq : (box36647_9_gram517_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_9_gram518_run0 := by decide +kernel

private theorem box36647_9_gram518_run : box36647_9_gram517_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_9_gram518_run0 :=
  box36647_9_gram518_run0_eq

private def box36647_9_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram518_run0 0 0 4 6 (-47626367285480) false).map Grid.toRows)
private def box36647_9_gram518_left : Option (Grid 11) := box36647_9_gram518_leftRows.map Grid.ofRows
private theorem box36647_9_gram518_left_eq : splitChild? row36647Orientation.signs box36647_9_gram518_run0 0 0 4 6 (-47626367285480) false = box36647_9_gram518_left := by decide +kernel

private def box36647_9_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram518_run0 0 0 4 6 (-47626367285480) true).map Grid.toRows)
private def box36647_9_gram518_right : Option (Grid 11) := box36647_9_gram518_rightRows.map Grid.ofRows
private theorem box36647_9_gram518_right_eq : splitChild? row36647Orientation.signs box36647_9_gram518_run0 0 0 4 6 (-47626367285480) true = box36647_9_gram518_right := by decide +kernel

private theorem box36647_9_gram519_run : box36647_9_gram518_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram518_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram518_left

private def box36647_9_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram518_left 0 0 4 5 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram519_left : Option (Grid 11) := box36647_9_gram519_leftRows.map Grid.ofRows
private theorem box36647_9_gram519_left_eq : splitChild? row36647Orientation.signs box36647_9_gram518_left 0 0 4 5 (47626367285479) false = box36647_9_gram519_left := by decide +kernel

private def box36647_9_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram518_left 0 0 4 5 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram519_right : Option (Grid 11) := box36647_9_gram519_rightRows.map Grid.ofRows
private theorem box36647_9_gram519_right_eq : splitChild? row36647Orientation.signs box36647_9_gram518_left 0 0 4 5 (47626367285479) true = box36647_9_gram519_right := by decide +kernel

private def box36647_9_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram519_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_9_gram520_run0 : Option (Grid 11) := box36647_9_gram520_run0Rows.map Grid.ofRows
private theorem box36647_9_gram520_run0_eq : (box36647_9_gram519_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_9_gram520_run0 := by decide +kernel

private theorem box36647_9_gram520_run : box36647_9_gram519_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_9_gram520_run0 :=
  box36647_9_gram520_run0_eq

private def box36647_9_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram520_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram520_left : Option (Grid 11) := box36647_9_gram520_leftRows.map Grid.ofRows
private theorem box36647_9_gram520_left_eq : splitChild? row36647Orientation.signs box36647_9_gram520_run0 0 0 5 6 (47626367285479) false = box36647_9_gram520_left := by decide +kernel

private def box36647_9_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram520_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram520_right : Option (Grid 11) := box36647_9_gram520_rightRows.map Grid.ofRows
private theorem box36647_9_gram520_right_eq : splitChild? row36647Orientation.signs box36647_9_gram520_run0 0 0 5 6 (47626367285479) true = box36647_9_gram520_right := by decide +kernel

private def box36647_9_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram520_left.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564915465a2546142a621a661a5a2659564))).map Grid.toRows)
private def box36647_9_gram521_run0 : Option (Grid 11) := box36647_9_gram521_run0Rows.map Grid.ofRows
private theorem box36647_9_gram521_run0_eq : (box36647_9_gram520_left.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564915465a2546142a621a661a5a2659564)) = box36647_9_gram521_run0 := by decide +kernel

private def box36647_9_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram521_run0.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564))).map Grid.toRows)
private def box36647_9_gram521_run8 : Option (Grid 11) := box36647_9_gram521_run8Rows.map Grid.ofRows
private theorem box36647_9_gram521_run8_eq : (box36647_9_gram521_run0.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564)) = box36647_9_gram521_run8 := by decide +kernel

private def box36647_9_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram521_run8.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a1656194856491546054))).map Grid.toRows)
private def box36647_9_gram521_run16 : Option (Grid 11) := box36647_9_gram521_run16Rows.map Grid.ofRows
private theorem box36647_9_gram521_run16_eq : (box36647_9_gram521_run8.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a1656194856491546054)) = box36647_9_gram521_run16 := by decide +kernel

private def box36647_9_gram521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram521_run16.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062))).map Grid.toRows)
private def box36647_9_gram521_run24 : Option (Grid 11) := box36647_9_gram521_run24Rows.map Grid.ofRows
private theorem box36647_9_gram521_run24_eq : (box36647_9_gram521_run16.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062)) = box36647_9_gram521_run24 := by decide +kernel

private def box36647_9_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram521_run24.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a25062))).map Grid.toRows)
private def box36647_9_gram521_run32 : Option (Grid 11) := box36647_9_gram521_run32Rows.map Grid.ofRows
private theorem box36647_9_gram521_run32_eq : (box36647_9_gram521_run24.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a25062)) = box36647_9_gram521_run32 := by decide +kernel

private def box36647_9_gram521_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram521_run32.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a5))).map Grid.toRows)
private def box36647_9_gram521_run40 : Option (Grid 11) := box36647_9_gram521_run40Rows.map Grid.ofRows
private theorem box36647_9_gram521_run40_eq : (box36647_9_gram521_run32.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562806250629041402142109286918682a5)) = box36647_9_gram521_run40 := by decide +kernel

private def box36647_9_gram521_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram521_run40.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562))).map Grid.toRows)
private def box36647_9_gram521_run48 : Option (Grid 11) := box36647_9_gram521_run48Rows.map Grid.ofRows
private theorem box36647_9_gram521_run48_eq : (box36647_9_gram521_run40.bind (run row36647Orientation.signs 8 0x90629270729690755074765460547083879274929562)) = box36647_9_gram521_run48 := by decide +kernel

private def box36647_9_gram521_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram521_run48.bind (run row36647Orientation.signs 3 0x906292707296))).map Grid.toRows)
private def box36647_9_gram521_run56 : Option (Grid 11) := box36647_9_gram521_run56Rows.map Grid.ofRows
private theorem box36647_9_gram521_run56_eq : (box36647_9_gram521_run48.bind (run row36647Orientation.signs 3 0x906292707296)) = box36647_9_gram521_run56 := by decide +kernel

private theorem box36647_9_gram521_run : box36647_9_gram520_left.bind (run row36647Orientation.signs 59 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564915465a2546142a621a661a5a2659564) = box36647_9_gram521_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564915465a2546142a621a661a5a2659564 box36647_9_gram521_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564 box36647_9_gram521_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a1656194856491546054 box36647_9_gram521_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062 box36647_9_gram521_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a25062 box36647_9_gram521_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x90629270729690755074765460547083879274929562806250629041402142109286918682a5 box36647_9_gram521_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x90629270729690755074765460547083879274929562 box36647_9_gram521_run48_eq (box36647_9_gram521_run56_eq)))))))

def box36647_9_gram521 : Tree 11 := .close 59 0x90629270729690755074765460547083879274929562806250629041402142109286918682a542652165406598648564605465a2506286a160a150a15461816481546054a062506286a5a265a165619485649154605465a25461502186a5a265216561948564915465a2546142a621a661a5a2659564
private theorem box36647_9_gram521_checked : box36647_9_gram521.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram520_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram521_run (by decide +kernel)

private def box36647_9_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram520_right.bind (run row36647Orientation.signs 4 0x615221a6a2656152))).map Grid.toRows)
private def box36647_9_gram522_run0 : Option (Grid 11) := box36647_9_gram522_run0Rows.map Grid.ofRows
private theorem box36647_9_gram522_run0_eq : (box36647_9_gram520_right.bind (run row36647Orientation.signs 4 0x615221a6a2656152)) = box36647_9_gram522_run0 := by decide +kernel

private theorem box36647_9_gram522_run : box36647_9_gram520_right.bind (run row36647Orientation.signs 4 0x615221a6a2656152) = box36647_9_gram522_run0 :=
  box36647_9_gram522_run0_eq

private def box36647_9_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram522_run0 0 0 4 6 (-72774703502951) false).map Grid.toRows)
private def box36647_9_gram522_left : Option (Grid 11) := box36647_9_gram522_leftRows.map Grid.ofRows
private theorem box36647_9_gram522_left_eq : splitChild? row36647Orientation.signs box36647_9_gram522_run0 0 0 4 6 (-72774703502951) false = box36647_9_gram522_left := by decide +kernel

private def box36647_9_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram522_run0 0 0 4 6 (-72774703502951) true).map Grid.toRows)
private def box36647_9_gram522_right : Option (Grid 11) := box36647_9_gram522_rightRows.map Grid.ofRows
private theorem box36647_9_gram522_right_eq : splitChild? row36647Orientation.signs box36647_9_gram522_run0 0 0 4 6 (-72774703502951) true = box36647_9_gram522_right := by decide +kernel

private def box36647_9_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram522_left.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154a461546186a461949154a46161949564))).map Grid.toRows)
private def box36647_9_gram523_run0 : Option (Grid 11) := box36647_9_gram523_run0Rows.map Grid.ofRows
private theorem box36647_9_gram523_run0_eq : (box36647_9_gram522_left.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154a461546186a461949154a46161949564)) = box36647_9_gram523_run0 := by decide +kernel

private def box36647_9_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram523_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154))).map Grid.toRows)
private def box36647_9_gram523_run8 : Option (Grid 11) := box36647_9_gram523_run8Rows.map Grid.ofRows
private theorem box36647_9_gram523_run8_eq : (box36647_9_gram523_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154)) = box36647_9_gram523_run8 := by decide +kernel

private def box36647_9_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram523_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051))).map Grid.toRows)
private def box36647_9_gram523_run16 : Option (Grid 11) := box36647_9_gram523_run16Rows.map Grid.ofRows
private theorem box36647_9_gram523_run16_eq : (box36647_9_gram523_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051)) = box36647_9_gram523_run16 := by decide +kernel

private def box36647_9_gram523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram523_run16.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a1))).map Grid.toRows)
private def box36647_9_gram523_run24 : Option (Grid 11) := box36647_9_gram523_run24Rows.map Grid.ofRows
private theorem box36647_9_gram523_run24_eq : (box36647_9_gram523_run16.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a1)) = box36647_9_gram523_run24 := by decide +kernel

private def box36647_9_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram523_run24.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492))).map Grid.toRows)
private def box36647_9_gram523_run32 : Option (Grid 11) := box36647_9_gram523_run32Rows.map Grid.ofRows
private theorem box36647_9_gram523_run32_eq : (box36647_9_gram523_run24.bind (run row36647Orientation.signs 8 0x80738792809270929041928640757083827387927492)) = box36647_9_gram523_run32 := by decide +kernel

private def box36647_9_gram523_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram523_run32.bind (run row36647Orientation.signs 3 0x807387928092))).map Grid.toRows)
private def box36647_9_gram523_run40 : Option (Grid 11) := box36647_9_gram523_run40Rows.map Grid.ofRows
private theorem box36647_9_gram523_run40_eq : (box36647_9_gram523_run32.bind (run row36647Orientation.signs 3 0x807387928092)) = box36647_9_gram523_run40 := by decide +kernel

private theorem box36647_9_gram523_run : box36647_9_gram522_left.bind (run row36647Orientation.signs 43 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154a461546186a461949154a46161949564) = box36647_9_gram523_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154a461546186a461949154a46161949564 box36647_9_gram523_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154 box36647_9_gram523_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051 box36647_9_gram523_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a1 box36647_9_gram523_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x80738792809270929041928640757083827387927492 box36647_9_gram523_run32_eq (box36647_9_gram523_run40_eq)))))

def box36647_9_gram523 : Tree 11 := .close 43 0x80738792809270929041928640757083827387927492809232108296928682a59864506286a185614251904160413120816486a14051502121a686a481946194986491649154a461546186a461949154a46161949564
private theorem box36647_9_gram523_checked : box36647_9_gram523.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram522_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram523_run (by decide +kernel)

private def box36647_9_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram522_right.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a691a621a6619491a66194a9649864a461))).map Grid.toRows)
private def box36647_9_gram524_run0 : Option (Grid 11) := box36647_9_gram524_run0Rows.map Grid.ofRows
private theorem box36647_9_gram524_run0_eq : (box36647_9_gram522_right.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a691a621a6619491a66194a9649864a461)) = box36647_9_gram524_run0 := by decide +kernel

private def box36647_9_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram524_run0.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a6))).map Grid.toRows)
private def box36647_9_gram524_run8 : Option (Grid 11) := box36647_9_gram524_run8Rows.map Grid.ofRows
private theorem box36647_9_gram524_run8_eq : (box36647_9_gram524_run0.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a6)) = box36647_9_gram524_run8 := by decide +kernel

private def box36647_9_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram524_run8.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041))).map Grid.toRows)
private def box36647_9_gram524_run16 : Option (Grid 11) := box36647_9_gram524_run16Rows.map Grid.ofRows
private theorem box36647_9_gram524_run16_eq : (box36647_9_gram524_run8.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041)) = box36647_9_gram524_run16 := by decide +kernel

private def box36647_9_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram524_run16.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a964986485648164))).map Grid.toRows)
private def box36647_9_gram524_run24 : Option (Grid 11) := box36647_9_gram524_run24Rows.map Grid.ofRows
private theorem box36647_9_gram524_run24_eq : (box36647_9_gram524_run16.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a964986485648164)) = box36647_9_gram524_run24 := by decide +kernel

private def box36647_9_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram524_run24.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a15061904160414210))).map Grid.toRows)
private def box36647_9_gram524_run32 : Option (Grid 11) := box36647_9_gram524_run32Rows.map Grid.ofRows
private theorem box36647_9_gram524_run32_eq : (box36647_9_gram524_run24.bind (run row36647Orientation.signs 8 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a15061904160414210)) = box36647_9_gram524_run32 := by decide +kernel

private def box36647_9_gram524_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram524_run32.bind (run row36647Orientation.signs 8 0x20977296928682a5986485647654708380738792749270925462906280626452))).map Grid.toRows)
private def box36647_9_gram524_run40 : Option (Grid 11) := box36647_9_gram524_run40Rows.map Grid.ofRows
private theorem box36647_9_gram524_run40_eq : (box36647_9_gram524_run32.bind (run row36647Orientation.signs 8 0x20977296928682a5986485647654708380738792749270925462906280626452)) = box36647_9_gram524_run40 := by decide +kernel

private def box36647_9_gram524_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram524_run40.bind (run row36647Orientation.signs 8 0x20977296928682a59864856476547083))).map Grid.toRows)
private def box36647_9_gram524_run48 : Option (Grid 11) := box36647_9_gram524_run48Rows.map Grid.ofRows
private theorem box36647_9_gram524_run48_eq : (box36647_9_gram524_run40.bind (run row36647Orientation.signs 8 0x20977296928682a59864856476547083)) = box36647_9_gram524_run48 := by decide +kernel

private theorem box36647_9_gram524_run : box36647_9_gram522_right.bind (run row36647Orientation.signs 56 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a691a621a6619491a66194a9649864a461) = box36647_9_gram524_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a691a621a6619491a66194a9649864a461 box36647_9_gram524_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a6 box36647_9_gram524_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041 box36647_9_gram524_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a964986485648164 box36647_9_gram524_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a15061904160414210 box36647_9_gram524_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x20977296928682a5986485647654708380738792749270925462906280626452 box36647_9_gram524_run40_eq (box36647_9_gram524_run48_eq))))))

def box36647_9_gram524 : Tree 11 := .close 56 0x20977296928682a598648564765470838073879274927092546290628062645260529842654286a1506190416041421092a6429682a54065a96498648564816460545062605286a1a461546150616041406581946194916460545461502192a691a621a6619491a66194a9649864a461
private theorem box36647_9_gram524_checked : box36647_9_gram524.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram522_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram524_run (by decide +kernel)

def box36647_9_gram522 : Tree 11 := .split 4 0x615221a6a2656152 4 6 (-72774703502951) box36647_9_gram523 box36647_9_gram524
private theorem box36647_9_gram522_checked : box36647_9_gram522.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram520_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram522_run box36647_9_gram522_left_eq box36647_9_gram522_right_eq box36647_9_gram523_checked box36647_9_gram524_checked

def box36647_9_gram520 : Tree 11 := .split 4 0x21a6619491549564 5 6 (47626367285479) box36647_9_gram521 box36647_9_gram522
private theorem box36647_9_gram520_checked : box36647_9_gram520.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram519_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram520_run box36647_9_gram520_left_eq box36647_9_gram520_right_eq box36647_9_gram521_checked box36647_9_gram522_checked

private theorem box36647_9_gram525_run : box36647_9_gram519_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram519_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram519_right

private def box36647_9_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram519_right 0 0 5 6 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram525_left : Option (Grid 11) := box36647_9_gram525_leftRows.map Grid.ofRows
private theorem box36647_9_gram525_left_eq : splitChild? row36647Orientation.signs box36647_9_gram519_right 0 0 5 6 (47626367285479) false = box36647_9_gram525_left := by decide +kernel

private def box36647_9_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram519_right 0 0 5 6 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram525_right : Option (Grid 11) := box36647_9_gram525_rightRows.map Grid.ofRows
private theorem box36647_9_gram525_right_eq : splitChild? row36647Orientation.signs box36647_9_gram519_right 0 0 5 6 (47626367285479) true = box36647_9_gram525_right := by decide +kernel

private def box36647_9_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram525_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564))).map Grid.toRows)
private def box36647_9_gram526_run0 : Option (Grid 11) := box36647_9_gram526_run0Rows.map Grid.ofRows
private theorem box36647_9_gram526_run0_eq : (box36647_9_gram525_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564)) = box36647_9_gram526_run0 := by decide +kernel

private theorem box36647_9_gram526_run : box36647_9_gram525_left.bind (run row36647Orientation.signs 5 0x65416194915461a59564) = box36647_9_gram526_run0 :=
  box36647_9_gram526_run0_eq

def box36647_9_gram526 : Tree 11 := .close 5 0x65416194915461a59564
private theorem box36647_9_gram526_checked : box36647_9_gram526.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram525_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram526_run (by decide +kernel)

private def box36647_9_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram525_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_9_gram527_run0 : Option (Grid 11) := box36647_9_gram527_run0Rows.map Grid.ofRows
private theorem box36647_9_gram527_run0_eq : (box36647_9_gram525_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_9_gram527_run0 := by decide +kernel

private theorem box36647_9_gram527_run : box36647_9_gram525_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_9_gram527_run0 :=
  box36647_9_gram527_run0_eq

private def box36647_9_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram527_run0 0 0 4 5 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram527_left : Option (Grid 11) := box36647_9_gram527_leftRows.map Grid.ofRows
private theorem box36647_9_gram527_left_eq : splitChild? row36647Orientation.signs box36647_9_gram527_run0 0 0 4 5 (72774703502950) false = box36647_9_gram527_left := by decide +kernel

private def box36647_9_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram527_run0 0 0 4 5 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram527_right : Option (Grid 11) := box36647_9_gram527_rightRows.map Grid.ofRows
private theorem box36647_9_gram527_right_eq : splitChild? row36647Orientation.signs box36647_9_gram527_run0 0 0 4 5 (72774703502950) true = box36647_9_gram527_right := by decide +kernel

private def box36647_9_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram527_left.bind (run row36647Orientation.signs 8 0x425121a661a5426561949154645265424251))).map Grid.toRows)
private def box36647_9_gram528_run0 : Option (Grid 11) := box36647_9_gram528_run0Rows.map Grid.ofRows
private theorem box36647_9_gram528_run0_eq : (box36647_9_gram527_left.bind (run row36647Orientation.signs 8 0x425121a661a5426561949154645265424251)) = box36647_9_gram528_run0 := by decide +kernel

private def box36647_9_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram528_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_9_gram528_run8 : Option (Grid 11) := box36647_9_gram528_run8Rows.map Grid.ofRows
private theorem box36647_9_gram528_run8_eq : (box36647_9_gram528_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram528_run8 := by decide +kernel

private theorem box36647_9_gram528_run : box36647_9_gram527_left.bind (run row36647Orientation.signs 9 0x425121a661a5426561949154645265424251) = box36647_9_gram528_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a661a5426561949154645265424251 box36647_9_gram528_run0_eq (box36647_9_gram528_run8_eq)

def box36647_9_gram528 : Tree 11 := .close 9 0x425121a661a5426561949154645265424251
private theorem box36647_9_gram528_checked : box36647_9_gram528.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram527_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram528_run (by decide +kernel)

private def box36647_9_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram527_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661a5a4656194915465424251))).map Grid.toRows)
private def box36647_9_gram529_run0 : Option (Grid 11) := box36647_9_gram529_run0Rows.map Grid.ofRows
private theorem box36647_9_gram529_run0_eq : (box36647_9_gram527_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661a5a4656194915465424251)) = box36647_9_gram529_run0 := by decide +kernel

private def box36647_9_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram529_run0.bind (run row36647Orientation.signs 3 0x645265424251))).map Grid.toRows)
private def box36647_9_gram529_run8 : Option (Grid 11) := box36647_9_gram529_run8Rows.map Grid.ofRows
private theorem box36647_9_gram529_run8_eq : (box36647_9_gram529_run0.bind (run row36647Orientation.signs 3 0x645265424251)) = box36647_9_gram529_run8 := by decide +kernel

private theorem box36647_9_gram529_run : box36647_9_gram527_right.bind (run row36647Orientation.signs 11 0x64526542425142a621a661a5a4656194915465424251) = box36647_9_gram529_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x64526542425142a621a661a5a4656194915465424251 box36647_9_gram529_run0_eq (box36647_9_gram529_run8_eq)

def box36647_9_gram529 : Tree 11 := .close 11 0x64526542425142a621a661a5a4656194915465424251
private theorem box36647_9_gram529_checked : box36647_9_gram529.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram527_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram529_run (by decide +kernel)

def box36647_9_gram527 : Tree 11 := .split 1 0x42a6 4 5 (72774703502950) box36647_9_gram528 box36647_9_gram529
private theorem box36647_9_gram527_checked : box36647_9_gram527.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram525_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram527_run box36647_9_gram527_left_eq box36647_9_gram527_right_eq box36647_9_gram528_checked box36647_9_gram529_checked

def box36647_9_gram525 : Tree 11 := .split 0 0x0 5 6 (47626367285479) box36647_9_gram526 box36647_9_gram527
private theorem box36647_9_gram525_checked : box36647_9_gram525.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram519_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram525_run box36647_9_gram525_left_eq box36647_9_gram525_right_eq box36647_9_gram526_checked box36647_9_gram527_checked

def box36647_9_gram519 : Tree 11 := .split 0 0x0 4 5 (47626367285479) box36647_9_gram520 box36647_9_gram525
private theorem box36647_9_gram519_checked : box36647_9_gram519.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram518_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram519_run box36647_9_gram519_left_eq box36647_9_gram519_right_eq box36647_9_gram520_checked box36647_9_gram525_checked

private def box36647_9_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram518_right.bind (run row36647Orientation.signs 5 0x429692a66184a9649864))).map Grid.toRows)
private def box36647_9_gram530_run0 : Option (Grid 11) := box36647_9_gram530_run0Rows.map Grid.ofRows
private theorem box36647_9_gram530_run0_eq : (box36647_9_gram518_right.bind (run row36647Orientation.signs 5 0x429692a66184a9649864)) = box36647_9_gram530_run0 := by decide +kernel

private theorem box36647_9_gram530_run : box36647_9_gram518_right.bind (run row36647Orientation.signs 5 0x429692a66184a9649864) = box36647_9_gram530_run0 :=
  box36647_9_gram530_run0_eq

private def box36647_9_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram530_run0 0 0 4 5 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram530_left : Option (Grid 11) := box36647_9_gram530_leftRows.map Grid.ofRows
private theorem box36647_9_gram530_left_eq : splitChild? row36647Orientation.signs box36647_9_gram530_run0 0 0 4 5 (47626367285479) false = box36647_9_gram530_left := by decide +kernel

private def box36647_9_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram530_run0 0 0 4 5 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram530_right : Option (Grid 11) := box36647_9_gram530_rightRows.map Grid.ofRows
private theorem box36647_9_gram530_right_eq : splitChild? row36647Orientation.signs box36647_9_gram530_run0 0 0 4 5 (47626367285479) true = box36647_9_gram530_right := by decide +kernel

private def box36647_9_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram530_left.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265618492a68194a9649154a46265424251))).map Grid.toRows)
private def box36647_9_gram531_run0 : Option (Grid 11) := box36647_9_gram531_run0Rows.map Grid.ofRows
private theorem box36647_9_gram531_run0_eq : (box36647_9_gram530_left.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265618492a68194a9649154a46265424251)) = box36647_9_gram531_run0 := by decide +kernel

private def box36647_9_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram531_run0.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265))).map Grid.toRows)
private def box36647_9_gram531_run8 : Option (Grid 11) := box36647_9_gram531_run8Rows.map Grid.ofRows
private theorem box36647_9_gram531_run8_eq : (box36647_9_gram531_run0.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265)) = box36647_9_gram531_run8 := by decide +kernel

private def box36647_9_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram531_run8.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962))).map Grid.toRows)
private def box36647_9_gram531_run16 : Option (Grid 11) := box36647_9_gram531_run16Rows.map Grid.ofRows
private theorem box36647_9_gram531_run16_eq : (box36647_9_gram531_run8.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962)) = box36647_9_gram531_run16 := by decide +kernel

private def box36647_9_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram531_run16.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296))).map Grid.toRows)
private def box36647_9_gram531_run24 : Option (Grid 11) := box36647_9_gram531_run24Rows.map Grid.ofRows
private theorem box36647_9_gram531_run24_eq : (box36647_9_gram531_run16.bind (run row36647Orientation.signs 8 0x42104065504250214296219492a691a64296)) = box36647_9_gram531_run24 := by decide +kernel

private def box36647_9_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram531_run24.bind (run row36647Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36647_9_gram531_run32 : Option (Grid 11) := box36647_9_gram531_run32Rows.map Grid.ofRows
private theorem box36647_9_gram531_run32_eq : (box36647_9_gram531_run24.bind (run row36647Orientation.signs 1 0x4210)) = box36647_9_gram531_run32 := by decide +kernel

private theorem box36647_9_gram531_run : box36647_9_gram530_left.bind (run row36647Orientation.signs 33 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265618492a68194a9649154a46265424251) = box36647_9_gram531_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265618492a68194a9649154a46265424251 box36647_9_gram531_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265 box36647_9_gram531_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962 box36647_9_gram531_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x42104065504250214296219492a691a64296 box36647_9_gram531_run24_eq (box36647_9_gram531_run32_eq))))

def box36647_9_gram531 : Tree 11 := .close 33 0x42104065504250214296219492a691a64296a964a962a45292a6429661a5a265a962654292a6a964a962a45221a64296a265618492a68194a9649154a46265424251
private theorem box36647_9_gram531_checked : box36647_9_gram531.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram530_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram531_run (by decide +kernel)

private def box36647_9_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram530_right.bind (run row36647Orientation.signs 8 0xa6526542425121a661a5a26565424251))).map Grid.toRows)
private def box36647_9_gram532_run0 : Option (Grid 11) := box36647_9_gram532_run0Rows.map Grid.ofRows
private theorem box36647_9_gram532_run0_eq : (box36647_9_gram530_right.bind (run row36647Orientation.signs 8 0xa6526542425121a661a5a26565424251)) = box36647_9_gram532_run0 := by decide +kernel

private theorem box36647_9_gram532_run : box36647_9_gram530_right.bind (run row36647Orientation.signs 8 0xa6526542425121a661a5a26565424251) = box36647_9_gram532_run0 :=
  box36647_9_gram532_run0_eq

def box36647_9_gram532 : Tree 11 := .close 8 0xa6526542425121a661a5a26565424251
private theorem box36647_9_gram532_checked : box36647_9_gram532.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram530_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram532_run (by decide +kernel)

def box36647_9_gram530 : Tree 11 := .split 5 0x429692a66184a9649864 4 5 (47626367285479) box36647_9_gram531 box36647_9_gram532
private theorem box36647_9_gram530_checked : box36647_9_gram530.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram518_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram530_run box36647_9_gram530_left_eq box36647_9_gram530_right_eq box36647_9_gram531_checked box36647_9_gram532_checked

def box36647_9_gram518 : Tree 11 := .split 2 0xa2656152 4 6 (-47626367285480) box36647_9_gram519 box36647_9_gram530
private theorem box36647_9_gram518_checked : box36647_9_gram518.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram517_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram518_run box36647_9_gram518_left_eq box36647_9_gram518_right_eq box36647_9_gram519_checked box36647_9_gram530_checked

private def box36647_9_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram517_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_9_gram533_run0 : Option (Grid 11) := box36647_9_gram533_run0Rows.map Grid.ofRows
private theorem box36647_9_gram533_run0_eq : (box36647_9_gram517_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_9_gram533_run0 := by decide +kernel

private theorem box36647_9_gram533_run : box36647_9_gram517_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_9_gram533_run0 :=
  box36647_9_gram533_run0_eq

private def box36647_9_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram533_run0 0 0 4 6 (-47626367285480) false).map Grid.toRows)
private def box36647_9_gram533_left : Option (Grid 11) := box36647_9_gram533_leftRows.map Grid.ofRows
private theorem box36647_9_gram533_left_eq : splitChild? row36647Orientation.signs box36647_9_gram533_run0 0 0 4 6 (-47626367285480) false = box36647_9_gram533_left := by decide +kernel

private def box36647_9_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram533_run0 0 0 4 6 (-47626367285480) true).map Grid.toRows)
private def box36647_9_gram533_right : Option (Grid 11) := box36647_9_gram533_rightRows.map Grid.ofRows
private theorem box36647_9_gram533_right_eq : splitChild? row36647Orientation.signs box36647_9_gram533_run0 0 0 4 6 (-47626367285480) true = box36647_9_gram533_right := by decide +kernel

private theorem box36647_9_gram534_run : box36647_9_gram533_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram533_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram533_left

private def box36647_9_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram533_left 0 0 5 6 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram534_left : Option (Grid 11) := box36647_9_gram534_leftRows.map Grid.ofRows
private theorem box36647_9_gram534_left_eq : splitChild? row36647Orientation.signs box36647_9_gram533_left 0 0 5 6 (148219712155363) false = box36647_9_gram534_left := by decide +kernel

private def box36647_9_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram533_left 0 0 5 6 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram534_right : Option (Grid 11) := box36647_9_gram534_rightRows.map Grid.ofRows
private theorem box36647_9_gram534_right_eq : splitChild? row36647Orientation.signs box36647_9_gram533_left 0 0 5 6 (148219712155363) true = box36647_9_gram534_right := by decide +kernel

private def box36647_9_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram534_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_9_gram535_run0 : Option (Grid 11) := box36647_9_gram535_run0Rows.map Grid.ofRows
private theorem box36647_9_gram535_run0_eq : (box36647_9_gram534_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_9_gram535_run0 := by decide +kernel

private theorem box36647_9_gram535_run : box36647_9_gram534_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_9_gram535_run0 :=
  box36647_9_gram535_run0_eq

private def box36647_9_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram535_run0 0 0 4 5 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram535_left : Option (Grid 11) := box36647_9_gram535_leftRows.map Grid.ofRows
private theorem box36647_9_gram535_left_eq : splitChild? row36647Orientation.signs box36647_9_gram535_run0 0 0 4 5 (47626367285479) false = box36647_9_gram535_left := by decide +kernel

private def box36647_9_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram535_run0 0 0 4 5 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram535_right : Option (Grid 11) := box36647_9_gram535_rightRows.map Grid.ofRows
private theorem box36647_9_gram535_right_eq : splitChild? row36647Orientation.signs box36647_9_gram535_run0 0 0 4 5 (47626367285479) true = box36647_9_gram535_right := by decide +kernel

private def box36647_9_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram535_left.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_9_gram536_run0 : Option (Grid 11) := box36647_9_gram536_run0Rows.map Grid.ofRows
private theorem box36647_9_gram536_run0_eq : (box36647_9_gram535_left.bind (run row36647Orientation.signs 1 0x4265)) = box36647_9_gram536_run0 := by decide +kernel

private theorem box36647_9_gram536_run : box36647_9_gram535_left.bind (run row36647Orientation.signs 1 0x4265) = box36647_9_gram536_run0 :=
  box36647_9_gram536_run0_eq

private def box36647_9_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram536_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram536_left : Option (Grid 11) := box36647_9_gram536_leftRows.map Grid.ofRows
private theorem box36647_9_gram536_left_eq : splitChild? row36647Orientation.signs box36647_9_gram536_run0 0 0 4 5 (22478031068008) false = box36647_9_gram536_left := by decide +kernel

private def box36647_9_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram536_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram536_right : Option (Grid 11) := box36647_9_gram536_rightRows.map Grid.ofRows
private theorem box36647_9_gram536_right_eq : splitChild? row36647Orientation.signs box36647_9_gram536_run0 0 0 4 5 (22478031068008) true = box36647_9_gram536_right := by decide +kernel

private def box36647_9_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram536_left.bind (run row36647Orientation.signs 8 0x10424021421042654051502121656194915421546452615265424251))).map Grid.toRows)
private def box36647_9_gram537_run0 : Option (Grid 11) := box36647_9_gram537_run0Rows.map Grid.ofRows
private theorem box36647_9_gram537_run0_eq : (box36647_9_gram536_left.bind (run row36647Orientation.signs 8 0x10424021421042654051502121656194915421546452615265424251)) = box36647_9_gram537_run0 := by decide +kernel

private def box36647_9_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram537_run0.bind (run row36647Orientation.signs 6 0x104240214210426540515021))).map Grid.toRows)
private def box36647_9_gram537_run8 : Option (Grid 11) := box36647_9_gram537_run8Rows.map Grid.ofRows
private theorem box36647_9_gram537_run8_eq : (box36647_9_gram537_run0.bind (run row36647Orientation.signs 6 0x104240214210426540515021)) = box36647_9_gram537_run8 := by decide +kernel

private theorem box36647_9_gram537_run : box36647_9_gram536_left.bind (run row36647Orientation.signs 14 0x10424021421042654051502121656194915421546452615265424251) = box36647_9_gram537_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x10424021421042654051502121656194915421546452615265424251 box36647_9_gram537_run0_eq (box36647_9_gram537_run8_eq)

def box36647_9_gram537 : Tree 11 := .close 14 0x10424021421042654051502121656194915421546452615265424251
private theorem box36647_9_gram537_checked : box36647_9_gram537.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram536_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram537_run (by decide +kernel)

private def box36647_9_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram536_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram538_run0 : Option (Grid 11) := box36647_9_gram538_run0Rows.map Grid.ofRows
private theorem box36647_9_gram538_run0_eq : (box36647_9_gram536_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram538_run0 := by decide +kernel

private theorem box36647_9_gram538_run : box36647_9_gram536_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram538_run0 :=
  box36647_9_gram538_run0_eq

def box36647_9_gram538 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram538_checked : box36647_9_gram538.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram536_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram538_run (by decide +kernel)

def box36647_9_gram536 : Tree 11 := .split 1 0x4265 4 5 (22478031068008) box36647_9_gram537 box36647_9_gram538
private theorem box36647_9_gram536_checked : box36647_9_gram536.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram535_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram536_run box36647_9_gram536_left_eq box36647_9_gram536_right_eq box36647_9_gram537_checked box36647_9_gram538_checked

private def box36647_9_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram535_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251))).map Grid.toRows)
private def box36647_9_gram539_run0 : Option (Grid 11) := box36647_9_gram539_run0Rows.map Grid.ofRows
private theorem box36647_9_gram539_run0_eq : (box36647_9_gram535_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251)) = box36647_9_gram539_run0 := by decide +kernel

private theorem box36647_9_gram539_run : box36647_9_gram535_right.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251) = box36647_9_gram539_run0 :=
  box36647_9_gram539_run0_eq

def box36647_9_gram539 : Tree 11 := .close 6 0x425121a5a265426565424251
private theorem box36647_9_gram539_checked : box36647_9_gram539.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram535_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram539_run (by decide +kernel)

def box36647_9_gram535 : Tree 11 := .split 3 0x42a621a5a265 4 5 (47626367285479) box36647_9_gram536 box36647_9_gram539
private theorem box36647_9_gram535_checked : box36647_9_gram535.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram534_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram535_run box36647_9_gram535_left_eq box36647_9_gram535_right_eq box36647_9_gram536_checked box36647_9_gram539_checked

private def box36647_9_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram534_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a265506276526052))).map Grid.toRows)
private def box36647_9_gram540_run0 : Option (Grid 11) := box36647_9_gram540_run0Rows.map Grid.ofRows
private theorem box36647_9_gram540_run0_eq : (box36647_9_gram534_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a265506276526052)) = box36647_9_gram540_run0 := by decide +kernel

private def box36647_9_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram540_run0.bind (run row36647Orientation.signs 3 0x215050626052))).map Grid.toRows)
private def box36647_9_gram540_run8 : Option (Grid 11) := box36647_9_gram540_run8Rows.map Grid.ofRows
private theorem box36647_9_gram540_run8_eq : (box36647_9_gram540_run0.bind (run row36647Orientation.signs 3 0x215050626052)) = box36647_9_gram540_run8 := by decide +kernel

private theorem box36647_9_gram540_run : box36647_9_gram534_right.bind (run row36647Orientation.signs 11 0x2150506260525062605242969276a265506276526052) = box36647_9_gram540_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x2150506260525062605242969276a265506276526052 box36647_9_gram540_run0_eq (box36647_9_gram540_run8_eq)

private def box36647_9_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram540_run8 0 0 4 5 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram540_left : Option (Grid 11) := box36647_9_gram540_leftRows.map Grid.ofRows
private theorem box36647_9_gram540_left_eq : splitChild? row36647Orientation.signs box36647_9_gram540_run8 0 0 4 5 (47626367285479) false = box36647_9_gram540_left := by decide +kernel

private def box36647_9_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram540_run8 0 0 4 5 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram540_right : Option (Grid 11) := box36647_9_gram540_rightRows.map Grid.ofRows
private theorem box36647_9_gram540_right_eq : splitChild? row36647Orientation.signs box36647_9_gram540_run8 0 0 4 5 (47626367285479) true = box36647_9_gram540_right := by decide +kernel

private def box36647_9_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram540_left.bind (run row36647Orientation.signs 8 0x6542425154626542426542a6a4654251))).map Grid.toRows)
private def box36647_9_gram541_run0 : Option (Grid 11) := box36647_9_gram541_run0Rows.map Grid.ofRows
private theorem box36647_9_gram541_run0_eq : (box36647_9_gram540_left.bind (run row36647Orientation.signs 8 0x6542425154626542426542a6a4654251)) = box36647_9_gram541_run0 := by decide +kernel

private theorem box36647_9_gram541_run : box36647_9_gram540_left.bind (run row36647Orientation.signs 8 0x6542425154626542426542a6a4654251) = box36647_9_gram541_run0 :=
  box36647_9_gram541_run0_eq

def box36647_9_gram541 : Tree 11 := .close 8 0x6542425154626542426542a6a4654251
private theorem box36647_9_gram541_checked : box36647_9_gram541.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram540_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram541_run (by decide +kernel)

private def box36647_9_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram540_right.bind (run row36647Orientation.signs 8 0x6542427676947264647274624297769474624251))).map Grid.toRows)
private def box36647_9_gram542_run0 : Option (Grid 11) := box36647_9_gram542_run0Rows.map Grid.ofRows
private theorem box36647_9_gram542_run0_eq : (box36647_9_gram540_right.bind (run row36647Orientation.signs 8 0x6542427676947264647274624297769474624251)) = box36647_9_gram542_run0 := by decide +kernel

private def box36647_9_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram542_run0.bind (run row36647Orientation.signs 2 0x65424276))).map Grid.toRows)
private def box36647_9_gram542_run8 : Option (Grid 11) := box36647_9_gram542_run8Rows.map Grid.ofRows
private theorem box36647_9_gram542_run8_eq : (box36647_9_gram542_run0.bind (run row36647Orientation.signs 2 0x65424276)) = box36647_9_gram542_run8 := by decide +kernel

private theorem box36647_9_gram542_run : box36647_9_gram540_right.bind (run row36647Orientation.signs 10 0x6542427676947264647274624297769474624251) = box36647_9_gram542_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542427676947264647274624297769474624251 box36647_9_gram542_run0_eq (box36647_9_gram542_run8_eq)

def box36647_9_gram542 : Tree 11 := .close 10 0x6542427676947264647274624297769474624251
private theorem box36647_9_gram542_checked : box36647_9_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram540_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram542_run (by decide +kernel)

def box36647_9_gram540 : Tree 11 := .split 11 0x2150506260525062605242969276a265506276526052 4 5 (47626367285479) box36647_9_gram541 box36647_9_gram542
private theorem box36647_9_gram540_checked : box36647_9_gram540.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram534_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram540_run box36647_9_gram540_left_eq box36647_9_gram540_right_eq box36647_9_gram541_checked box36647_9_gram542_checked

def box36647_9_gram534 : Tree 11 := .split 0 0x0 5 6 (148219712155363) box36647_9_gram535 box36647_9_gram540
private theorem box36647_9_gram534_checked : box36647_9_gram534.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram533_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram534_run box36647_9_gram534_left_eq box36647_9_gram534_right_eq box36647_9_gram535_checked box36647_9_gram540_checked

private def box36647_9_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram533_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_9_gram543_run0 : Option (Grid 11) := box36647_9_gram543_run0Rows.map Grid.ofRows
private theorem box36647_9_gram543_run0_eq : (box36647_9_gram533_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_9_gram543_run0 := by decide +kernel

private theorem box36647_9_gram543_run : box36647_9_gram533_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_9_gram543_run0 :=
  box36647_9_gram543_run0_eq

private def box36647_9_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram543_run0 0 0 5 6 (148219712155363) false).map Grid.toRows)
private def box36647_9_gram543_left : Option (Grid 11) := box36647_9_gram543_leftRows.map Grid.ofRows
private theorem box36647_9_gram543_left_eq : splitChild? row36647Orientation.signs box36647_9_gram543_run0 0 0 5 6 (148219712155363) false = box36647_9_gram543_left := by decide +kernel

private def box36647_9_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram543_run0 0 0 5 6 (148219712155363) true).map Grid.toRows)
private def box36647_9_gram543_right : Option (Grid 11) := box36647_9_gram543_rightRows.map Grid.ofRows
private theorem box36647_9_gram543_right_eq : splitChild? row36647Orientation.signs box36647_9_gram543_run0 0 0 5 6 (148219712155363) true = box36647_9_gram543_right := by decide +kernel

private def box36647_9_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram543_left.bind (run row36647Orientation.signs 7 0x425142655462654242a6a2656452))).map Grid.toRows)
private def box36647_9_gram544_run0 : Option (Grid 11) := box36647_9_gram544_run0Rows.map Grid.ofRows
private theorem box36647_9_gram544_run0_eq : (box36647_9_gram543_left.bind (run row36647Orientation.signs 7 0x425142655462654242a6a2656452)) = box36647_9_gram544_run0 := by decide +kernel

private theorem box36647_9_gram544_run : box36647_9_gram543_left.bind (run row36647Orientation.signs 7 0x425142655462654242a6a2656452) = box36647_9_gram544_run0 :=
  box36647_9_gram544_run0_eq

def box36647_9_gram544 : Tree 11 := .close 7 0x425142655462654242a6a2656452
private theorem box36647_9_gram544_checked : box36647_9_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram543_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram544_run (by decide +kernel)

private def box36647_9_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram543_right.bind (run row36647Orientation.signs 8 0x7462765264527642654242514296927621a5a26554627652))).map Grid.toRows)
private def box36647_9_gram545_run0 : Option (Grid 11) := box36647_9_gram545_run0Rows.map Grid.ofRows
private theorem box36647_9_gram545_run0_eq : (box36647_9_gram543_right.bind (run row36647Orientation.signs 8 0x7462765264527642654242514296927621a5a26554627652)) = box36647_9_gram545_run0 := by decide +kernel

private def box36647_9_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram545_run0.bind (run row36647Orientation.signs 4 0x7462765264527642))).map Grid.toRows)
private def box36647_9_gram545_run8 : Option (Grid 11) := box36647_9_gram545_run8Rows.map Grid.ofRows
private theorem box36647_9_gram545_run8_eq : (box36647_9_gram545_run0.bind (run row36647Orientation.signs 4 0x7462765264527642)) = box36647_9_gram545_run8 := by decide +kernel

private theorem box36647_9_gram545_run : box36647_9_gram543_right.bind (run row36647Orientation.signs 12 0x7462765264527642654242514296927621a5a26554627652) = box36647_9_gram545_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x7462765264527642654242514296927621a5a26554627652 box36647_9_gram545_run0_eq (box36647_9_gram545_run8_eq)

def box36647_9_gram545 : Tree 11 := .close 12 0x7462765264527642654242514296927621a5a26554627652
private theorem box36647_9_gram545_checked : box36647_9_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram543_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram545_run (by decide +kernel)

def box36647_9_gram543 : Tree 11 := .split 1 0x4296 5 6 (148219712155363) box36647_9_gram544 box36647_9_gram545
private theorem box36647_9_gram543_checked : box36647_9_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram533_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram543_run box36647_9_gram543_left_eq box36647_9_gram543_right_eq box36647_9_gram544_checked box36647_9_gram545_checked

def box36647_9_gram533 : Tree 11 := .split 1 0x9276 4 6 (-47626367285480) box36647_9_gram534 box36647_9_gram543
private theorem box36647_9_gram533_checked : box36647_9_gram533.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram517_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram533_run box36647_9_gram533_left_eq box36647_9_gram533_right_eq box36647_9_gram534_checked box36647_9_gram543_checked

def box36647_9_gram517 : Tree 11 := .split 0 0x0 5 6 (97923039720421) box36647_9_gram518 box36647_9_gram533
theorem box36647_9_gram517_checked : box36647_9_gram517.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram517_run box36647_9_gram517_left_eq box36647_9_gram517_right_eq box36647_9_gram518_checked box36647_9_gram533_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

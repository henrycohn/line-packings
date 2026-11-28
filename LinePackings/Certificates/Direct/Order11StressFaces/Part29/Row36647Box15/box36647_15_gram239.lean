module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram238_left.bind (run row36647Orientation.signs 8 0x21a66154615221a661949154a2659564))).map Grid.toRows)
private def box36647_15_gram239_run0 : Option (Grid 11) := box36647_15_gram239_run0Rows.map Grid.ofRows
private theorem box36647_15_gram239_run0_eq : (box36647_15_gram238_left.bind (run row36647Orientation.signs 8 0x21a66154615221a661949154a2659564)) = box36647_15_gram239_run0 := by decide +kernel

private theorem box36647_15_gram239_run : box36647_15_gram238_left.bind (run row36647Orientation.signs 8 0x21a66154615221a661949154a2659564) = box36647_15_gram239_run0 :=
  box36647_15_gram239_run0_eq

private def box36647_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram239_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram239_left : Option (Grid 11) := box36647_15_gram239_leftRows.map Grid.ofRows
private theorem box36647_15_gram239_left_eq : splitChild? row36647Orientation.signs box36647_15_gram239_run0 0 0 4 5 (66030530111298) false = box36647_15_gram239_left := by decide +kernel

private def box36647_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram239_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram239_right : Option (Grid 11) := box36647_15_gram239_rightRows.map Grid.ofRows
private theorem box36647_15_gram239_right_eq : splitChild? row36647Orientation.signs box36647_15_gram239_run0 0 0 4 5 (66030530111298) true = box36647_15_gram239_right := by decide +kernel

private def box36647_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram239_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram240_run0 : Option (Grid 11) := box36647_15_gram240_run0Rows.map Grid.ofRows
private theorem box36647_15_gram240_run0_eq : (box36647_15_gram239_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram240_run0 := by decide +kernel

private theorem box36647_15_gram240_run : box36647_15_gram239_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram240_run0 :=
  box36647_15_gram240_run0_eq

private def box36647_15_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram240_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram240_left : Option (Grid 11) := box36647_15_gram240_leftRows.map Grid.ofRows
private theorem box36647_15_gram240_left_eq : splitChild? row36647Orientation.signs box36647_15_gram240_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram240_left := by decide +kernel

private def box36647_15_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram240_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram240_right : Option (Grid 11) := box36647_15_gram240_rightRows.map Grid.ofRows
private theorem box36647_15_gram240_right_eq : splitChild? row36647Orientation.signs box36647_15_gram240_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram240_right := by decide +kernel

private def box36647_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram240_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_15_gram241_run0 : Option (Grid 11) := box36647_15_gram241_run0Rows.map Grid.ofRows
private theorem box36647_15_gram241_run0_eq : (box36647_15_gram240_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram241_run0 := by decide +kernel

private theorem box36647_15_gram241_run : box36647_15_gram240_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram241_run0 :=
  box36647_15_gram241_run0_eq

private def box36647_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram241_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram241_left : Option (Grid 11) := box36647_15_gram241_leftRows.map Grid.ofRows
private theorem box36647_15_gram241_left_eq : splitChild? row36647Orientation.signs box36647_15_gram241_run0 0 0 5 6 (66030530111298) false = box36647_15_gram241_left := by decide +kernel

private def box36647_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram241_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram241_right : Option (Grid 11) := box36647_15_gram241_rightRows.map Grid.ofRows
private theorem box36647_15_gram241_right_eq : splitChild? row36647Orientation.signs box36647_15_gram241_run0 0 0 5 6 (66030530111298) true = box36647_15_gram241_right := by decide +kernel

private def box36647_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram241_left.bind (run row36647Orientation.signs 8 0x90419254405150217495a265426521659564))).map Grid.toRows)
private def box36647_15_gram242_run0 : Option (Grid 11) := box36647_15_gram242_run0Rows.map Grid.ofRows
private theorem box36647_15_gram242_run0_eq : (box36647_15_gram241_left.bind (run row36647Orientation.signs 8 0x90419254405150217495a265426521659564)) = box36647_15_gram242_run0 := by decide +kernel

private def box36647_15_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram242_run0.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_15_gram242_run8 : Option (Grid 11) := box36647_15_gram242_run8Rows.map Grid.ofRows
private theorem box36647_15_gram242_run8_eq : (box36647_15_gram242_run0.bind (run row36647Orientation.signs 1 0x9041)) = box36647_15_gram242_run8 := by decide +kernel

private theorem box36647_15_gram242_run : box36647_15_gram241_left.bind (run row36647Orientation.signs 9 0x90419254405150217495a265426521659564) = box36647_15_gram242_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x90419254405150217495a265426521659564 box36647_15_gram242_run0_eq (box36647_15_gram242_run8_eq)

private def box36647_15_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram242_run8 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram242_left : Option (Grid 11) := box36647_15_gram242_leftRows.map Grid.ofRows
private theorem box36647_15_gram242_left_eq : splitChild? row36647Orientation.signs box36647_15_gram242_run8 0 0 4 5 (59891209889708) false = box36647_15_gram242_left := by decide +kernel

private def box36647_15_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram242_run8 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram242_right : Option (Grid 11) := box36647_15_gram242_rightRows.map Grid.ofRows
private theorem box36647_15_gram242_right_eq : splitChild? row36647Orientation.signs box36647_15_gram242_run8 0 0 4 5 (59891209889708) true = box36647_15_gram242_right := by decide +kernel

private def box36647_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram242_left.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265a1652165956492547254915461547492))).map Grid.toRows)
private def box36647_15_gram243_run0 : Option (Grid 11) := box36647_15_gram243_run0Rows.map Grid.ofRows
private theorem box36647_15_gram243_run0_eq : (box36647_15_gram242_left.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265a1652165956492547254915461547492)) = box36647_15_gram243_run0 := by decide +kernel

private def box36647_15_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram243_run0.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265))).map Grid.toRows)
private def box36647_15_gram243_run8 : Option (Grid 11) := box36647_15_gram243_run8Rows.map Grid.ofRows
private theorem box36647_15_gram243_run8_eq : (box36647_15_gram243_run0.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265)) = box36647_15_gram243_run8 := by decide +kernel

private def box36647_15_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram243_run8.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a964925472549154))).map Grid.toRows)
private def box36647_15_gram243_run16 : Option (Grid 11) := box36647_15_gram243_run16Rows.map Grid.ofRows
private theorem box36647_15_gram243_run16_eq : (box36647_15_gram243_run8.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a964925472549154)) = box36647_15_gram243_run16 := by decide +kernel

private def box36647_15_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram243_run16.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a998647254))).map Grid.toRows)
private def box36647_15_gram243_run24 : Option (Grid 11) := box36647_15_gram243_run24Rows.map Grid.ofRows
private theorem box36647_15_gram243_run24_eq : (box36647_15_gram243_run16.bind (run row36647Orientation.signs 8 0x9465957474927451712070838742702182a980a998647254)) = box36647_15_gram243_run24 := by decide +kernel

private def box36647_15_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram243_run24.bind (run row36647Orientation.signs 4 0x9465957474927451))).map Grid.toRows)
private def box36647_15_gram243_run32 : Option (Grid 11) := box36647_15_gram243_run32Rows.map Grid.ofRows
private theorem box36647_15_gram243_run32_eq : (box36647_15_gram243_run24.bind (run row36647Orientation.signs 4 0x9465957474927451)) = box36647_15_gram243_run32 := by decide +kernel

private theorem box36647_15_gram243_run : box36647_15_gram242_left.bind (run row36647Orientation.signs 36 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265a1652165956492547254915461547492) = box36647_15_gram243_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265a1652165956492547254915461547492 box36647_15_gram243_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265 box36647_15_gram243_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a964925472549154 box36647_15_gram243_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x9465957474927451712070838742702182a980a998647254 box36647_15_gram243_run24_eq (box36647_15_gram243_run32_eq))))

def box36647_15_gram243 : Tree 11 := .close 36 0x9465957474927451712070838742702182a980a9986472547154749290a186a4a9649254725491547492a0626052605190415021a4654265a1652165956492547254915461547492
private theorem box36647_15_gram243_checked : box36647_15_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram242_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram243_run (by decide +kernel)

private def box36647_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram242_right.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a4654265a165216595649254725461547492))).map Grid.toRows)
private def box36647_15_gram244_run0 : Option (Grid 11) := box36647_15_gram244_run0Rows.map Grid.ofRows
private theorem box36647_15_gram244_run0_eq : (box36647_15_gram242_right.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a4654265a165216595649254725461547492)) = box36647_15_gram244_run0 := by decide +kernel

private def box36647_15_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram244_run0.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a465))).map Grid.toRows)
private def box36647_15_gram244_run8 : Option (Grid 11) := box36647_15_gram244_run8Rows.map Grid.ofRows
private theorem box36647_15_gram244_run8_eq : (box36647_15_gram244_run0.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a465)) = box36647_15_gram244_run8 := by decide +kernel

private def box36647_15_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram244_run8.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a96492547254))).map Grid.toRows)
private def box36647_15_gram244_run16 : Option (Grid 11) := box36647_15_gram244_run16Rows.map Grid.ofRows
private theorem box36647_15_gram244_run16_eq : (box36647_15_gram244_run8.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a96492547254)) = box36647_15_gram244_run16 := by decide +kernel

private def box36647_15_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram244_run16.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a9))).map Grid.toRows)
private def box36647_15_gram244_run24 : Option (Grid 11) := box36647_15_gram244_run24Rows.map Grid.ofRows
private theorem box36647_15_gram244_run24_eq : (box36647_15_gram244_run16.bind (run row36647Orientation.signs 8 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a9)) = box36647_15_gram244_run24 := by decide +kernel

private def box36647_15_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram244_run24.bind (run row36647Orientation.signs 8 0x2170712072107165769472547083749280929072874274517021))).map Grid.toRows)
private def box36647_15_gram244_run32 : Option (Grid 11) := box36647_15_gram244_run32Rows.map Grid.ofRows
private theorem box36647_15_gram244_run32_eq : (box36647_15_gram244_run24.bind (run row36647Orientation.signs 8 0x2170712072107165769472547083749280929072874274517021)) = box36647_15_gram244_run32 := by decide +kernel

private def box36647_15_gram244_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram244_run32.bind (run row36647Orientation.signs 5 0x21707120721071657694))).map Grid.toRows)
private def box36647_15_gram244_run40 : Option (Grid 11) := box36647_15_gram244_run40Rows.map Grid.ofRows
private theorem box36647_15_gram244_run40_eq : (box36647_15_gram244_run32.bind (run row36647Orientation.signs 5 0x21707120721071657694)) = box36647_15_gram244_run40 := by decide +kernel

private theorem box36647_15_gram244_run : box36647_15_gram242_right.bind (run row36647Orientation.signs 45 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a4654265a165216595649254725461547492) = box36647_15_gram244_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a4654265a165216595649254725461547492 box36647_15_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a465 box36647_15_gram244_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a96492547254 box36647_15_gram244_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a9 box36647_15_gram244_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x2170712072107165769472547083749280929072874274517021 box36647_15_gram244_run32_eq (box36647_15_gram244_run40_eq)))))

def box36647_15_gram244 : Tree 11 := .close 45 0x217071207210716576947254708374928092907287427451702171207254715470837492874282a980a998647254749290a186a4a9649254725491547492a0626052504240515021a4654265a165216595649254725461547492
private theorem box36647_15_gram244_checked : box36647_15_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram242_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram244_run (by decide +kernel)

def box36647_15_gram242 : Tree 11 := .split 9 0x90419254405150217495a265426521659564 4 5 (59891209889708) box36647_15_gram243 box36647_15_gram244
private theorem box36647_15_gram242_checked : box36647_15_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram241_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram242_run box36647_15_gram242_left_eq box36647_15_gram242_right_eq box36647_15_gram243_checked box36647_15_gram244_checked

private def box36647_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram241_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram245_run0 : Option (Grid 11) := box36647_15_gram245_run0Rows.map Grid.ofRows
private theorem box36647_15_gram245_run0_eq : (box36647_15_gram241_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram245_run0 := by decide +kernel

private theorem box36647_15_gram245_run : box36647_15_gram241_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram245_run0 :=
  box36647_15_gram245_run0_eq

private def box36647_15_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram245_run0 0 0 4 5 (59891209889708) false).map Grid.toRows)
private def box36647_15_gram245_left : Option (Grid 11) := box36647_15_gram245_leftRows.map Grid.ofRows
private theorem box36647_15_gram245_left_eq : splitChild? row36647Orientation.signs box36647_15_gram245_run0 0 0 4 5 (59891209889708) false = box36647_15_gram245_left := by decide +kernel

private def box36647_15_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram245_run0 0 0 4 5 (59891209889708) true).map Grid.toRows)
private def box36647_15_gram245_right : Option (Grid 11) := box36647_15_gram245_rightRows.map Grid.ofRows
private theorem box36647_15_gram245_right_eq : splitChild? row36647Orientation.signs box36647_15_gram245_run0 0 0 4 5 (59891209889708) true = box36647_15_gram245_right := by decide +kernel

private def box36647_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram245_left.bind (run row36647Orientation.signs 8 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_15_gram246_run0 : Option (Grid 11) := box36647_15_gram246_run0Rows.map Grid.ofRows
private theorem box36647_15_gram246_run0_eq : (box36647_15_gram245_left.bind (run row36647Orientation.signs 8 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251)) = box36647_15_gram246_run0 := by decide +kernel

private def box36647_15_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram246_run0.bind (run row36647Orientation.signs 8 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a062605250424051))).map Grid.toRows)
private def box36647_15_gram246_run8 : Option (Grid 11) := box36647_15_gram246_run8Rows.map Grid.ofRows
private theorem box36647_15_gram246_run8_eq : (box36647_15_gram246_run0.bind (run row36647Orientation.signs 8 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a062605250424051)) = box36647_15_gram246_run8 := by decide +kernel

private def box36647_15_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram246_run8.bind (run row36647Orientation.signs 8 0x7254708387427492a05290a150619041804185a682a681a686a4))).map Grid.toRows)
private def box36647_15_gram246_run16 : Option (Grid 11) := box36647_15_gram246_run16Rows.map Grid.ofRows
private theorem box36647_15_gram246_run16_eq : (box36647_15_gram246_run8.bind (run row36647Orientation.signs 8 0x7254708387427492a05290a150619041804185a682a681a686a4)) = box36647_15_gram246_run16 := by decide +kernel

private def box36647_15_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram246_run16.bind (run row36647Orientation.signs 5 0x7254708387427492a052))).map Grid.toRows)
private def box36647_15_gram246_run24 : Option (Grid 11) := box36647_15_gram246_run24Rows.map Grid.ofRows
private theorem box36647_15_gram246_run24_eq : (box36647_15_gram246_run16.bind (run row36647Orientation.signs 5 0x7254708387427492a052)) = box36647_15_gram246_run24 := by decide +kernel

private theorem box36647_15_gram246_run : box36647_15_gram245_left.bind (run row36647Orientation.signs 29 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251) = box36647_15_gram246_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251 box36647_15_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a062605250424051 box36647_15_gram246_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x7254708387427492a05290a150619041804185a682a681a686a4 box36647_15_gram246_run16_eq (box36647_15_gram246_run24_eq)))

private def box36647_15_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram246_run24 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram246_left : Option (Grid 11) := box36647_15_gram246_leftRows.map Grid.ofRows
private theorem box36647_15_gram246_left_eq : splitChild? row36647Orientation.signs box36647_15_gram246_run24 0 0 4 6 (-194956254764688) false = box36647_15_gram246_left := by decide +kernel

private def box36647_15_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram246_run24 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram246_right : Option (Grid 11) := box36647_15_gram246_rightRows.map Grid.ofRows
private theorem box36647_15_gram246_right_eq : splitChild? row36647Orientation.signs box36647_15_gram246_run24 0 0 4 6 (-194956254764688) true = box36647_15_gram246_right := by decide +kernel

private def box36647_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram246_left.bind (run row36647Orientation.signs 8 0x72107254715470838742804182a681a67495a165869495646154))).map Grid.toRows)
private def box36647_15_gram247_run0 : Option (Grid 11) := box36647_15_gram247_run0Rows.map Grid.ofRows
private theorem box36647_15_gram247_run0_eq : (box36647_15_gram246_left.bind (run row36647Orientation.signs 8 0x72107254715470838742804182a681a67495a165869495646154)) = box36647_15_gram247_run0 := by decide +kernel

private def box36647_15_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram247_run0.bind (run row36647Orientation.signs 5 0x72107254715470838742))).map Grid.toRows)
private def box36647_15_gram247_run8 : Option (Grid 11) := box36647_15_gram247_run8Rows.map Grid.ofRows
private theorem box36647_15_gram247_run8_eq : (box36647_15_gram247_run0.bind (run row36647Orientation.signs 5 0x72107254715470838742)) = box36647_15_gram247_run8 := by decide +kernel

private theorem box36647_15_gram247_run : box36647_15_gram246_left.bind (run row36647Orientation.signs 13 0x72107254715470838742804182a681a67495a165869495646154) = box36647_15_gram247_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x72107254715470838742804182a681a67495a165869495646154 box36647_15_gram247_run0_eq (box36647_15_gram247_run8_eq)

def box36647_15_gram247 : Tree 11 := .close 13 0x72107254715470838742804182a681a67495a165869495646154
private theorem box36647_15_gram247_checked : box36647_15_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram246_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram247_run (by decide +kernel)

private def box36647_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram246_right.bind (run row36647Orientation.signs 8 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a4654265216586a4a964986495648564865461543270))).map Grid.toRows)
private def box36647_15_gram248_run0 : Option (Grid 11) := box36647_15_gram248_run0Rows.map Grid.ofRows
private theorem box36647_15_gram248_run0_eq : (box36647_15_gram246_right.bind (run row36647Orientation.signs 8 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a4654265216586a4a964986495648564865461543270)) = box36647_15_gram248_run0 := by decide +kernel

private def box36647_15_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram248_run0.bind (run row36647Orientation.signs 8 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a46542652165))).map Grid.toRows)
private def box36647_15_gram248_run8 : Option (Grid 11) := box36647_15_gram248_run8Rows.map Grid.ofRows
private theorem box36647_15_gram248_run8_eq : (box36647_15_gram248_run0.bind (run row36647Orientation.signs 8 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a46542652165)) = box36647_15_gram248_run8 := by decide +kernel

private def box36647_15_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram248_run8.bind (run row36647Orientation.signs 8 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a9))).map Grid.toRows)
private def box36647_15_gram248_run16 : Option (Grid 11) := box36647_15_gram248_run16Rows.map Grid.ofRows
private theorem box36647_15_gram248_run16_eq : (box36647_15_gram248_run8.bind (run row36647Orientation.signs 8 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a9)) = box36647_15_gram248_run16 := by decide +kernel

private def box36647_15_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram248_run16.bind (run row36647Orientation.signs 8 0x21702130712072103184327472548154715470547083))).map Grid.toRows)
private def box36647_15_gram248_run24 : Option (Grid 11) := box36647_15_gram248_run24Rows.map Grid.ofRows
private theorem box36647_15_gram248_run24_eq : (box36647_15_gram248_run16.bind (run row36647Orientation.signs 8 0x21702130712072103184327472548154715470547083)) = box36647_15_gram248_run24 := by decide +kernel

private def box36647_15_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram248_run24.bind (run row36647Orientation.signs 3 0x217021307120))).map Grid.toRows)
private def box36647_15_gram248_run32 : Option (Grid 11) := box36647_15_gram248_run32Rows.map Grid.ofRows
private theorem box36647_15_gram248_run32_eq : (box36647_15_gram248_run24.bind (run row36647Orientation.signs 3 0x217021307120)) = box36647_15_gram248_run32 := by decide +kernel

private theorem box36647_15_gram248_run : box36647_15_gram246_right.bind (run row36647Orientation.signs 35 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a4654265216586a4a964986495648564865461543270) = box36647_15_gram248_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a4654265216586a4a964986495648564865461543270 box36647_15_gram248_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a46542652165 box36647_15_gram248_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a9 box36647_15_gram248_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x21702130712072103184327472548154715470547083 box36647_15_gram248_run24_eq (box36647_15_gram248_run32_eq))))

def box36647_15_gram248 : Tree 11 := .close 35 0x2170213071207210318432747254815471547054708343824372405287424051502182a980a943a885a642a681a67495a4654265216586a4a964986495648564865461543270
private theorem box36647_15_gram248_checked : box36647_15_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram246_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram248_run (by decide +kernel)

def box36647_15_gram246 : Tree 11 := .split 29 0x7254708387427492a05290a150619041804185a682a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251 4 6 (-194956254764688) box36647_15_gram247 box36647_15_gram248
private theorem box36647_15_gram246_checked : box36647_15_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram245_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram246_run box36647_15_gram246_left_eq box36647_15_gram246_right_eq box36647_15_gram247_checked box36647_15_gram248_checked

private def box36647_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram245_right.bind (run row36647Orientation.signs 8 0x90a1904186a4a96472549154a06260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_15_gram249_run0 : Option (Grid 11) := box36647_15_gram249_run0Rows.map Grid.ofRows
private theorem box36647_15_gram249_run0_eq : (box36647_15_gram245_right.bind (run row36647Orientation.signs 8 0x90a1904186a4a96472549154a06260525042405150217495a46542652165956461544251)) = box36647_15_gram249_run0 := by decide +kernel

private def box36647_15_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram249_run0.bind (run row36647Orientation.signs 8 0x90a1904186a4a96472549154a062605250424051))).map Grid.toRows)
private def box36647_15_gram249_run8 : Option (Grid 11) := box36647_15_gram249_run8Rows.map Grid.ofRows
private theorem box36647_15_gram249_run8_eq : (box36647_15_gram249_run0.bind (run row36647Orientation.signs 8 0x90a1904186a4a96472549154a062605250424051)) = box36647_15_gram249_run8 := by decide +kernel

private def box36647_15_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram249_run8.bind (run row36647Orientation.signs 2 0x90a19041))).map Grid.toRows)
private def box36647_15_gram249_run16 : Option (Grid 11) := box36647_15_gram249_run16Rows.map Grid.ofRows
private theorem box36647_15_gram249_run16_eq : (box36647_15_gram249_run8.bind (run row36647Orientation.signs 2 0x90a19041)) = box36647_15_gram249_run16 := by decide +kernel

private theorem box36647_15_gram249_run : box36647_15_gram245_right.bind (run row36647Orientation.signs 18 0x90a1904186a4a96472549154a06260525042405150217495a46542652165956461544251) = box36647_15_gram249_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x90a1904186a4a96472549154a06260525042405150217495a46542652165956461544251 box36647_15_gram249_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x90a1904186a4a96472549154a062605250424051 box36647_15_gram249_run8_eq (box36647_15_gram249_run16_eq))

private def box36647_15_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram249_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram249_left : Option (Grid 11) := box36647_15_gram249_leftRows.map Grid.ofRows
private theorem box36647_15_gram249_left_eq : splitChild? row36647Orientation.signs box36647_15_gram249_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram249_left := by decide +kernel

private def box36647_15_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram249_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram249_right : Option (Grid 11) := box36647_15_gram249_rightRows.map Grid.ofRows
private theorem box36647_15_gram249_right_eq : splitChild? row36647Orientation.signs box36647_15_gram249_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram249_right := by decide +kernel

private def box36647_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram249_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547083874280a982a642a6749586a48694a96498649564))).map Grid.toRows)
private def box36647_15_gram250_run0 : Option (Grid 11) := box36647_15_gram250_run0Rows.map Grid.ofRows
private theorem box36647_15_gram250_run0_eq : (box36647_15_gram249_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547083874280a982a642a6749586a48694a96498649564)) = box36647_15_gram250_run0 := by decide +kernel

private def box36647_15_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram250_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547083874280a9))).map Grid.toRows)
private def box36647_15_gram250_run8 : Option (Grid 11) := box36647_15_gram250_run8Rows.map Grid.ofRows
private theorem box36647_15_gram250_run8_eq : (box36647_15_gram250_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547083874280a9)) = box36647_15_gram250_run8 := by decide +kernel

private def box36647_15_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram250_run8.bind (run row36647Orientation.signs 3 0x207172517021))).map Grid.toRows)
private def box36647_15_gram250_run16 : Option (Grid 11) := box36647_15_gram250_run16Rows.map Grid.ofRows
private theorem box36647_15_gram250_run16_eq : (box36647_15_gram250_run8.bind (run row36647Orientation.signs 3 0x207172517021)) = box36647_15_gram250_run16 := by decide +kernel

private theorem box36647_15_gram250_run : box36647_15_gram249_left.bind (run row36647Orientation.signs 19 0x207172517021217071207210725471547083874280a982a642a6749586a48694a96498649564) = box36647_15_gram250_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x207172517021217071207210725471547083874280a982a642a6749586a48694a96498649564 box36647_15_gram250_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x207172517021217071207210725471547083874280a9 box36647_15_gram250_run8_eq (box36647_15_gram250_run16_eq))

def box36647_15_gram250 : Tree 11 := .close 19 0x207172517021217071207210725471547083874280a982a642a6749586a48694a96498649564
private theorem box36647_15_gram250_checked : box36647_15_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram249_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram250_run (by decide +kernel)

private def box36647_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram249_right.bind (run row36647Orientation.signs 8 0x217071207210725471547083874280a982a67495426586a4a96498649564))).map Grid.toRows)
private def box36647_15_gram251_run0 : Option (Grid 11) := box36647_15_gram251_run0Rows.map Grid.ofRows
private theorem box36647_15_gram251_run0_eq : (box36647_15_gram249_right.bind (run row36647Orientation.signs 8 0x217071207210725471547083874280a982a67495426586a4a96498649564)) = box36647_15_gram251_run0 := by decide +kernel

private def box36647_15_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram251_run0.bind (run row36647Orientation.signs 7 0x2170712072107254715470838742))).map Grid.toRows)
private def box36647_15_gram251_run8 : Option (Grid 11) := box36647_15_gram251_run8Rows.map Grid.ofRows
private theorem box36647_15_gram251_run8_eq : (box36647_15_gram251_run0.bind (run row36647Orientation.signs 7 0x2170712072107254715470838742)) = box36647_15_gram251_run8 := by decide +kernel

private theorem box36647_15_gram251_run : box36647_15_gram249_right.bind (run row36647Orientation.signs 15 0x217071207210725471547083874280a982a67495426586a4a96498649564) = box36647_15_gram251_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x217071207210725471547083874280a982a67495426586a4a96498649564 box36647_15_gram251_run0_eq (box36647_15_gram251_run8_eq)

def box36647_15_gram251 : Tree 11 := .close 15 0x217071207210725471547083874280a982a67495426586a4a96498649564
private theorem box36647_15_gram251_checked : box36647_15_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram249_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram251_run (by decide +kernel)

def box36647_15_gram249 : Tree 11 := .split 18 0x90a1904186a4a96472549154a06260525042405150217495a46542652165956461544251 4 6 (-194956254764688) box36647_15_gram250 box36647_15_gram251
private theorem box36647_15_gram249_checked : box36647_15_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram245_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram249_run box36647_15_gram249_left_eq box36647_15_gram249_right_eq box36647_15_gram250_checked box36647_15_gram251_checked

def box36647_15_gram245 : Tree 11 := .split 1 0xa265 4 5 (59891209889708) box36647_15_gram246 box36647_15_gram249
private theorem box36647_15_gram245_checked : box36647_15_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram241_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram245_run box36647_15_gram245_left_eq box36647_15_gram245_right_eq box36647_15_gram246_checked box36647_15_gram249_checked

def box36647_15_gram241 : Tree 11 := .split 1 0x8694 5 6 (66030530111298) box36647_15_gram242 box36647_15_gram245
private theorem box36647_15_gram241_checked : box36647_15_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram240_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram241_run box36647_15_gram241_left_eq box36647_15_gram241_right_eq box36647_15_gram242_checked box36647_15_gram245_checked

private theorem box36647_15_gram252_run : box36647_15_gram240_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram240_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram240_right

private def box36647_15_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram240_right 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram252_left : Option (Grid 11) := box36647_15_gram252_leftRows.map Grid.ofRows
private theorem box36647_15_gram252_left_eq : splitChild? row36647Orientation.signs box36647_15_gram240_right 0 0 5 6 (66030530111298) false = box36647_15_gram252_left := by decide +kernel

private def box36647_15_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram240_right 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram252_right : Option (Grid 11) := box36647_15_gram252_rightRows.map Grid.ofRows
private theorem box36647_15_gram252_right_eq : splitChild? row36647Orientation.signs box36647_15_gram240_right 0 0 5 6 (66030530111298) true = box36647_15_gram252_right := by decide +kernel

private def box36647_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram252_left.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_15_gram253_run0 : Option (Grid 11) := box36647_15_gram253_run0Rows.map Grid.ofRows
private theorem box36647_15_gram253_run0_eq : (box36647_15_gram252_left.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154)) = box36647_15_gram253_run0 := by decide +kernel

private def box36647_15_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram253_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_15_gram253_run8 : Option (Grid 11) := box36647_15_gram253_run8Rows.map Grid.ofRows
private theorem box36647_15_gram253_run8_eq : (box36647_15_gram253_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021)) = box36647_15_gram253_run8 := by decide +kernel

private def box36647_15_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram253_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964))).map Grid.toRows)
private def box36647_15_gram253_run16 : Option (Grid 11) := box36647_15_gram253_run16Rows.map Grid.ofRows
private theorem box36647_15_gram253_run16_eq : (box36647_15_gram253_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964)) = box36647_15_gram253_run16 := by decide +kernel

private def box36647_15_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram253_run16.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a9))).map Grid.toRows)
private def box36647_15_gram253_run24 : Option (Grid 11) := box36647_15_gram253_run24Rows.map Grid.ofRows
private theorem box36647_15_gram253_run24_eq : (box36647_15_gram253_run16.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a9)) = box36647_15_gram253_run24 := by decide +kernel

private def box36647_15_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram253_run24.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021))).map Grid.toRows)
private def box36647_15_gram253_run32 : Option (Grid 11) := box36647_15_gram253_run32Rows.map Grid.ofRows
private theorem box36647_15_gram253_run32_eq : (box36647_15_gram253_run24.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021)) = box36647_15_gram253_run32 := by decide +kernel

private def box36647_15_gram253_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram253_run32.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120))).map Grid.toRows)
private def box36647_15_gram253_run40 : Option (Grid 11) := box36647_15_gram253_run40Rows.map Grid.ofRows
private theorem box36647_15_gram253_run40_eq : (box36647_15_gram253_run32.bind (run row36647Orientation.signs 8 0x2170712072107154708380929072874290a17120)) = box36647_15_gram253_run40 := by decide +kernel

private def box36647_15_gram253_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram253_run40.bind (run row36647Orientation.signs 2 0x21707120))).map Grid.toRows)
private def box36647_15_gram253_run48 : Option (Grid 11) := box36647_15_gram253_run48Rows.map Grid.ofRows
private theorem box36647_15_gram253_run48_eq : (box36647_15_gram253_run40.bind (run row36647Orientation.signs 2 0x21707120)) = box36647_15_gram253_run48 := by decide +kernel

private theorem box36647_15_gram253_run : box36647_15_gram252_left.bind (run row36647Orientation.signs 50 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154) = box36647_15_gram253_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154 box36647_15_gram253_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021 box36647_15_gram253_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964 box36647_15_gram253_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a9 box36647_15_gram253_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021 box36647_15_gram253_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x2170712072107154708380929072874290a17120 box36647_15_gram253_run40_eq (box36647_15_gram253_run48_eq))))))

def box36647_15_gram253 : Tree 11 := .close 50 0x2170712072107154708380929072874290a17120a0987083827380737492907287427021327071207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154
private theorem box36647_15_gram253_checked : box36647_15_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram252_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram253_run (by decide +kernel)

private def box36647_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram252_right.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_15_gram254_run0 : Option (Grid 11) := box36647_15_gram254_run0Rows.map Grid.ofRows
private theorem box36647_15_gram254_run0_eq : (box36647_15_gram252_right.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495a465a2654265a1652165956461546152)) = box36647_15_gram254_run0 := by decide +kernel

private def box36647_15_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run0.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495))).map Grid.toRows)
private def box36647_15_gram254_run8 : Option (Grid 11) := box36647_15_gram254_run8Rows.map Grid.ofRows
private theorem box36647_15_gram254_run8_eq : (box36647_15_gram254_run0.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495)) = box36647_15_gram254_run8 := by decide +kernel

private def box36647_15_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run8.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a9649254))).map Grid.toRows)
private def box36647_15_gram254_run16 : Option (Grid 11) := box36647_15_gram254_run16Rows.map Grid.ofRows
private theorem box36647_15_gram254_run16_eq : (box36647_15_gram254_run8.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a9649254)) = box36647_15_gram254_run16 := by decide +kernel

private def box36647_15_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run16.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492))).map Grid.toRows)
private def box36647_15_gram254_run24 : Option (Grid 11) := box36647_15_gram254_run24Rows.map Grid.ofRows
private theorem box36647_15_gram254_run24_eq : (box36647_15_gram254_run16.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492)) = box36647_15_gram254_run24 := by decide +kernel

private def box36647_15_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run24.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a9765472547083827374928742))).map Grid.toRows)
private def box36647_15_gram254_run32 : Option (Grid 11) := box36647_15_gram254_run32Rows.map Grid.ofRows
private theorem box36647_15_gram254_run32_eq : (box36647_15_gram254_run24.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a9765472547083827374928742)) = box36647_15_gram254_run32 := by decide +kernel

private def box36647_15_gram254_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run32.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041))).map Grid.toRows)
private def box36647_15_gram254_run40 : Option (Grid 11) := box36647_15_gram254_run40Rows.map Grid.ofRows
private theorem box36647_15_gram254_run40_eq : (box36647_15_gram254_run32.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041)) = box36647_15_gram254_run40 := by decide +kernel

private def box36647_15_gram254_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run40.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a9715470838273749290728742))).map Grid.toRows)
private def box36647_15_gram254_run48 : Option (Grid 11) := box36647_15_gram254_run48Rows.map Grid.ofRows
private theorem box36647_15_gram254_run48_eq : (box36647_15_gram254_run40.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a9715470838273749290728742)) = box36647_15_gram254_run48 := by decide +kernel

private def box36647_15_gram254_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run48.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742))).map Grid.toRows)
private def box36647_15_gram254_run56 : Option (Grid 11) := box36647_15_gram254_run56Rows.map Grid.ofRows
private theorem box36647_15_gram254_run56_eq : (box36647_15_gram254_run48.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742)) = box36647_15_gram254_run56 := by decide +kernel

private def box36647_15_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run56.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a0987083827380739072))).map Grid.toRows)
private def box36647_15_gram254_run64 : Option (Grid 11) := box36647_15_gram254_run64Rows.map Grid.ofRows
private theorem box36647_15_gram254_run64_eq : (box36647_15_gram254_run56.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651745170217120a0987083827380739072)) = box36647_15_gram254_run64 := by decide +kernel

private def box36647_15_gram254_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run64.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651))).map Grid.toRows)
private def box36647_15_gram254_run72 : Option (Grid 11) := box36647_15_gram254_run72Rows.map Grid.ofRows
private theorem box36647_15_gram254_run72_eq : (box36647_15_gram254_run64.bind (run row36647Orientation.signs 8 0x706576947083807260725062874260a17651)) = box36647_15_gram254_run72 := by decide +kernel

private def box36647_15_gram254_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram254_run72.bind (run row36647Orientation.signs 1 0x7065))).map Grid.toRows)
private def box36647_15_gram254_run80 : Option (Grid 11) := box36647_15_gram254_run80Rows.map Grid.ofRows
private theorem box36647_15_gram254_run80_eq : (box36647_15_gram254_run72.bind (run row36647Orientation.signs 1 0x7065)) = box36647_15_gram254_run80 := by decide +kernel

private theorem box36647_15_gram254_run : box36647_15_gram252_right.bind (run row36647Orientation.signs 81 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495a465a2654265a1652165956461546152) = box36647_15_gram254_run80 :=
  run_from_eq row36647Orientation.signs 8 73 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495a465a2654265a1652165956461546152 box36647_15_gram254_run0_eq (run_from_eq row36647Orientation.signs 8 65 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495 box36647_15_gram254_run8_eq (run_from_eq row36647Orientation.signs 8 57 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a9649254 box36647_15_gram254_run16_eq (run_from_eq row36647Orientation.signs 8 49 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492 box36647_15_gram254_run24_eq (run_from_eq row36647Orientation.signs 8 41 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a9765472547083827374928742 box36647_15_gram254_run32_eq (run_from_eq row36647Orientation.signs 8 33 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041 box36647_15_gram254_run40_eq (run_from_eq row36647Orientation.signs 8 25 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a9715470838273749290728742 box36647_15_gram254_run48_eq (run_from_eq row36647Orientation.signs 8 17 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742 box36647_15_gram254_run56_eq (run_from_eq row36647Orientation.signs 8 9 0x706576947083807260725062874260a17651745170217120a0987083827380739072 box36647_15_gram254_run64_eq (run_from_eq row36647Orientation.signs 8 1 0x706576947083807260725062874260a17651 box36647_15_gram254_run72_eq (box36647_15_gram254_run80_eq))))))))))

def box36647_15_gram254 : Tree 11 := .close 81 0x706576947083807260725062874260a17651745170217120a098708382738073907287427021712080a97083827390728742327080a971547083827374929072874270217254715470838273749287429041327080a976547254708382737492874290a14051327082a980a9986472547492a062605270425061904186a4a964925472549154605240524051502182a67495a465a2654265a1652165956461546152
private theorem box36647_15_gram254_checked : box36647_15_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram252_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram254_run (by decide +kernel)

def box36647_15_gram252 : Tree 11 := .split 0 0x0 5 6 (66030530111298) box36647_15_gram253 box36647_15_gram254
private theorem box36647_15_gram252_checked : box36647_15_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram240_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram252_run box36647_15_gram252_left_eq box36647_15_gram252_right_eq box36647_15_gram253_checked box36647_15_gram254_checked

def box36647_15_gram240 : Tree 11 := .split 1 0x4251 4 6 (-188816934543098) box36647_15_gram241 box36647_15_gram252
private theorem box36647_15_gram240_checked : box36647_15_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram239_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram240_run box36647_15_gram240_left_eq box36647_15_gram240_right_eq box36647_15_gram241_checked box36647_15_gram252_checked

private def box36647_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram239_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram255_run0 : Option (Grid 11) := box36647_15_gram255_run0Rows.map Grid.ofRows
private theorem box36647_15_gram255_run0_eq : (box36647_15_gram239_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram255_run0 := by decide +kernel

private theorem box36647_15_gram255_run : box36647_15_gram239_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram255_run0 :=
  box36647_15_gram255_run0_eq

private def box36647_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram255_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram255_left : Option (Grid 11) := box36647_15_gram255_leftRows.map Grid.ofRows
private theorem box36647_15_gram255_left_eq : splitChild? row36647Orientation.signs box36647_15_gram255_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram255_left := by decide +kernel

private def box36647_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram255_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram255_right : Option (Grid 11) := box36647_15_gram255_rightRows.map Grid.ofRows
private theorem box36647_15_gram255_right_eq : splitChild? row36647Orientation.signs box36647_15_gram255_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram255_right := by decide +kernel

private def box36647_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram255_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_15_gram256_run0 : Option (Grid 11) := box36647_15_gram256_run0Rows.map Grid.ofRows
private theorem box36647_15_gram256_run0_eq : (box36647_15_gram255_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram256_run0 := by decide +kernel

private theorem box36647_15_gram256_run : box36647_15_gram255_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram256_run0 :=
  box36647_15_gram256_run0_eq

private def box36647_15_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram256_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram256_left : Option (Grid 11) := box36647_15_gram256_leftRows.map Grid.ofRows
private theorem box36647_15_gram256_left_eq : splitChild? row36647Orientation.signs box36647_15_gram256_run0 0 0 5 6 (66030530111298) false = box36647_15_gram256_left := by decide +kernel

private def box36647_15_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram256_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram256_right : Option (Grid 11) := box36647_15_gram256_rightRows.map Grid.ofRows
private theorem box36647_15_gram256_right_eq : splitChild? row36647Orientation.signs box36647_15_gram256_run0 0 0 5 6 (66030530111298) true = box36647_15_gram256_right := by decide +kernel

private def box36647_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram256_left.bind (run row36647Orientation.signs 6 0x904140515021a26521656154))).map Grid.toRows)
private def box36647_15_gram257_run0 : Option (Grid 11) := box36647_15_gram257_run0Rows.map Grid.ofRows
private theorem box36647_15_gram257_run0_eq : (box36647_15_gram256_left.bind (run row36647Orientation.signs 6 0x904140515021a26521656154)) = box36647_15_gram257_run0 := by decide +kernel

private theorem box36647_15_gram257_run : box36647_15_gram256_left.bind (run row36647Orientation.signs 6 0x904140515021a26521656154) = box36647_15_gram257_run0 :=
  box36647_15_gram257_run0_eq

private def box36647_15_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram257_run0 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram257_left : Option (Grid 11) := box36647_15_gram257_leftRows.map Grid.ofRows
private theorem box36647_15_gram257_left_eq : splitChild? row36647Orientation.signs box36647_15_gram257_run0 0 0 4 5 (72169850332888) false = box36647_15_gram257_left := by decide +kernel

private def box36647_15_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram257_run0 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram257_right : Option (Grid 11) := box36647_15_gram257_rightRows.map Grid.ofRows
private theorem box36647_15_gram257_right_eq : splitChild? row36647Orientation.signs box36647_15_gram257_run0 0 0 4 5 (72169850332888) true = box36647_15_gram257_right := by decide +kernel

private def box36647_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram257_left.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram258_run0 : Option (Grid 11) := box36647_15_gram258_run0Rows.map Grid.ofRows
private theorem box36647_15_gram258_run0_eq : (box36647_15_gram257_left.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251)) = box36647_15_gram258_run0 := by decide +kernel

private def box36647_15_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram258_run0.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_15_gram258_run8 : Option (Grid 11) := box36647_15_gram258_run8Rows.map Grid.ofRows
private theorem box36647_15_gram258_run8_eq : (box36647_15_gram258_run0.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a0626052504240515021)) = box36647_15_gram258_run8 := by decide +kernel

private def box36647_15_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram258_run8.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964))).map Grid.toRows)
private def box36647_15_gram258_run16 : Option (Grid 11) := box36647_15_gram258_run16Rows.map Grid.ofRows
private theorem box36647_15_gram258_run16_eq : (box36647_15_gram258_run8.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964)) = box36647_15_gram258_run16 := by decide +kernel

private def box36647_15_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram258_run16.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9))).map Grid.toRows)
private def box36647_15_gram258_run24 : Option (Grid 11) := box36647_15_gram258_run24Rows.map Grid.ofRows
private theorem box36647_15_gram258_run24_eq : (box36647_15_gram258_run16.bind (run row36647Orientation.signs 8 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9)) = box36647_15_gram258_run24 := by decide +kernel

private def box36647_15_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram258_run24.bind (run row36647Orientation.signs 8 0x80738072874270424071749671657694765470838092907287427451))).map Grid.toRows)
private def box36647_15_gram258_run32 : Option (Grid 11) := box36647_15_gram258_run32Rows.map Grid.ofRows
private theorem box36647_15_gram258_run32_eq : (box36647_15_gram258_run24.bind (run row36647Orientation.signs 8 0x80738072874270424071749671657694765470838092907287427451)) = box36647_15_gram258_run32 := by decide +kernel

private def box36647_15_gram258_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram258_run32.bind (run row36647Orientation.signs 6 0x807380728742704240717496))).map Grid.toRows)
private def box36647_15_gram258_run40 : Option (Grid 11) := box36647_15_gram258_run40Rows.map Grid.ofRows
private theorem box36647_15_gram258_run40_eq : (box36647_15_gram258_run32.bind (run row36647Orientation.signs 6 0x807380728742704240717496)) = box36647_15_gram258_run40 := by decide +kernel

private theorem box36647_15_gram258_run : box36647_15_gram257_left.bind (run row36647Orientation.signs 46 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251) = box36647_15_gram258_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251 box36647_15_gram258_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a0626052504240515021 box36647_15_gram258_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964 box36647_15_gram258_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9 box36647_15_gram258_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x80738072874270424071749671657694765470838092907287427451 box36647_15_gram258_run32_eq (box36647_15_gram258_run40_eq)))))

def box36647_15_gram258 : Tree 11 := .close 46 0x8073807287427042407174967165769476547083809290728742745171207254708374928742702182a980a9986472547154749290a1405186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251
private theorem box36647_15_gram258_checked : box36647_15_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram257_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram258_run (by decide +kernel)

private def box36647_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram257_right.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram259_run0 : Option (Grid 11) := box36647_15_gram259_run0Rows.map Grid.ofRows
private theorem box36647_15_gram259_run0_eq : (box36647_15_gram257_right.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251)) = box36647_15_gram259_run0 := by decide +kernel

private def box36647_15_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram259_run0.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_15_gram259_run8 : Option (Grid 11) := box36647_15_gram259_run8Rows.map Grid.ofRows
private theorem box36647_15_gram259_run8_eq : (box36647_15_gram259_run0.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a0626052504240515021)) = box36647_15_gram259_run8 := by decide +kernel

private def box36647_15_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram259_run8.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964))).map Grid.toRows)
private def box36647_15_gram259_run16 : Option (Grid 11) := box36647_15_gram259_run16Rows.map Grid.ofRows
private theorem box36647_15_gram259_run16_eq : (box36647_15_gram259_run8.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964)) = box36647_15_gram259_run16 := by decide +kernel

private def box36647_15_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram259_run16.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a9))).map Grid.toRows)
private def box36647_15_gram259_run24 : Option (Grid 11) := box36647_15_gram259_run24Rows.map Grid.ofRows
private theorem box36647_15_gram259_run24_eq : (box36647_15_gram259_run16.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a9)) = box36647_15_gram259_run24 := by decide +kernel

private def box36647_15_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram259_run24.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021))).map Grid.toRows)
private def box36647_15_gram259_run32 : Option (Grid 11) := box36647_15_gram259_run32Rows.map Grid.ofRows
private theorem box36647_15_gram259_run32_eq : (box36647_15_gram259_run24.bind (run row36647Orientation.signs 8 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021)) = box36647_15_gram259_run32 := by decide +kernel

private def box36647_15_gram259_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram259_run32.bind (run row36647Orientation.signs 8 0x80738072874270424071745140517120509772547154708387427451))).map Grid.toRows)
private def box36647_15_gram259_run40 : Option (Grid 11) := box36647_15_gram259_run40Rows.map Grid.ofRows
private theorem box36647_15_gram259_run40_eq : (box36647_15_gram259_run32.bind (run row36647Orientation.signs 8 0x80738072874270424071745140517120509772547154708387427451)) = box36647_15_gram259_run40 := by decide +kernel

private def box36647_15_gram259_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram259_run40.bind (run row36647Orientation.signs 6 0x807380728742704240717451))).map Grid.toRows)
private def box36647_15_gram259_run48 : Option (Grid 11) := box36647_15_gram259_run48Rows.map Grid.ofRows
private theorem box36647_15_gram259_run48_eq : (box36647_15_gram259_run40.bind (run row36647Orientation.signs 6 0x807380728742704240717451)) = box36647_15_gram259_run48 := by decide +kernel

private theorem box36647_15_gram259_run : box36647_15_gram257_right.bind (run row36647Orientation.signs 54 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251) = box36647_15_gram259_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251 box36647_15_gram259_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a0626052504240515021 box36647_15_gram259_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964 box36647_15_gram259_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a9 box36647_15_gram259_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021 box36647_15_gram259_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x80738072874270424071745140517120509772547154708387427451 box36647_15_gram259_run40_eq (box36647_15_gram259_run48_eq))))))

def box36647_15_gram259 : Tree 11 := .close 54 0x807380728742704240717451405171205097725471547083874274517021712080a970837492907287427021712072547154708374928742702182a980a9986472547154749290a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251
private theorem box36647_15_gram259_checked : box36647_15_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram257_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram259_run (by decide +kernel)

def box36647_15_gram257 : Tree 11 := .split 6 0x904140515021a26521656154 4 5 (72169850332888) box36647_15_gram258 box36647_15_gram259
private theorem box36647_15_gram257_checked : box36647_15_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram256_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram257_run box36647_15_gram257_left_eq box36647_15_gram257_right_eq box36647_15_gram258_checked box36647_15_gram259_checked

private def box36647_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram256_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram260_run0 : Option (Grid 11) := box36647_15_gram260_run0Rows.map Grid.ofRows
private theorem box36647_15_gram260_run0_eq : (box36647_15_gram256_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram260_run0 := by decide +kernel

private theorem box36647_15_gram260_run : box36647_15_gram256_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram260_run0 :=
  box36647_15_gram260_run0_eq

private def box36647_15_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram260_run0 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram260_left : Option (Grid 11) := box36647_15_gram260_leftRows.map Grid.ofRows
private theorem box36647_15_gram260_left_eq : splitChild? row36647Orientation.signs box36647_15_gram260_run0 0 0 4 5 (72169850332888) false = box36647_15_gram260_left := by decide +kernel

private def box36647_15_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram260_run0 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram260_right : Option (Grid 11) := box36647_15_gram260_rightRows.map Grid.ofRows
private theorem box36647_15_gram260_right_eq : splitChild? row36647Orientation.signs box36647_15_gram260_run0 0 0 4 5 (72169850332888) true = box36647_15_gram260_right := by decide +kernel

private def box36647_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram260_left.bind (run row36647Orientation.signs 8 0x7254749290a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_15_gram261_run0 : Option (Grid 11) := box36647_15_gram261_run0Rows.map Grid.ofRows
private theorem box36647_15_gram261_run0_eq : (box36647_15_gram260_left.bind (run row36647Orientation.signs 8 0x7254749290a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251)) = box36647_15_gram261_run0 := by decide +kernel

private def box36647_15_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram261_run0.bind (run row36647Orientation.signs 8 0x7254749290a1904186a4a964925472549154a062a052605250424051))).map Grid.toRows)
private def box36647_15_gram261_run8 : Option (Grid 11) := box36647_15_gram261_run8Rows.map Grid.ofRows
private theorem box36647_15_gram261_run8_eq : (box36647_15_gram261_run0.bind (run row36647Orientation.signs 8 0x7254749290a1904186a4a964925472549154a062a052605250424051)) = box36647_15_gram261_run8 := by decide +kernel

private def box36647_15_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram261_run8.bind (run row36647Orientation.signs 6 0x7254749290a1904186a4a964))).map Grid.toRows)
private def box36647_15_gram261_run16 : Option (Grid 11) := box36647_15_gram261_run16Rows.map Grid.ofRows
private theorem box36647_15_gram261_run16_eq : (box36647_15_gram261_run8.bind (run row36647Orientation.signs 6 0x7254749290a1904186a4a964)) = box36647_15_gram261_run16 := by decide +kernel

private theorem box36647_15_gram261_run : box36647_15_gram260_left.bind (run row36647Orientation.signs 22 0x7254749290a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251) = box36647_15_gram261_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7254749290a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251 box36647_15_gram261_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7254749290a1904186a4a964925472549154a062a052605250424051 box36647_15_gram261_run8_eq (box36647_15_gram261_run16_eq))

private def box36647_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram261_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram261_left : Option (Grid 11) := box36647_15_gram261_leftRows.map Grid.ofRows
private theorem box36647_15_gram261_left_eq : splitChild? row36647Orientation.signs box36647_15_gram261_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram261_left := by decide +kernel

private def box36647_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram261_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram261_right : Option (Grid 11) := box36647_15_gram261_rightRows.map Grid.ofRows
private theorem box36647_15_gram261_right_eq : splitChild? row36647Orientation.signs box36647_15_gram261_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram261_right := by decide +kernel

private def box36647_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram261_left.bind (run row36647Orientation.signs 8 0x217071207210725471547054708387424051502182a980a942a67495a4652165a964986495646154))).map Grid.toRows)
private def box36647_15_gram262_run0 : Option (Grid 11) := box36647_15_gram262_run0Rows.map Grid.ofRows
private theorem box36647_15_gram262_run0_eq : (box36647_15_gram261_left.bind (run row36647Orientation.signs 8 0x217071207210725471547054708387424051502182a980a942a67495a4652165a964986495646154)) = box36647_15_gram262_run0 := by decide +kernel

private def box36647_15_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram262_run0.bind (run row36647Orientation.signs 8 0x217071207210725471547054708387424051502182a980a9))).map Grid.toRows)
private def box36647_15_gram262_run8 : Option (Grid 11) := box36647_15_gram262_run8Rows.map Grid.ofRows
private theorem box36647_15_gram262_run8_eq : (box36647_15_gram262_run0.bind (run row36647Orientation.signs 8 0x217071207210725471547054708387424051502182a980a9)) = box36647_15_gram262_run8 := by decide +kernel

private def box36647_15_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram262_run8.bind (run row36647Orientation.signs 4 0x2170712072107254))).map Grid.toRows)
private def box36647_15_gram262_run16 : Option (Grid 11) := box36647_15_gram262_run16Rows.map Grid.ofRows
private theorem box36647_15_gram262_run16_eq : (box36647_15_gram262_run8.bind (run row36647Orientation.signs 4 0x2170712072107254)) = box36647_15_gram262_run16 := by decide +kernel

private theorem box36647_15_gram262_run : box36647_15_gram261_left.bind (run row36647Orientation.signs 20 0x217071207210725471547054708387424051502182a980a942a67495a4652165a964986495646154) = box36647_15_gram262_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x217071207210725471547054708387424051502182a980a942a67495a4652165a964986495646154 box36647_15_gram262_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x217071207210725471547054708387424051502182a980a9 box36647_15_gram262_run8_eq (box36647_15_gram262_run16_eq))

def box36647_15_gram262 : Tree 11 := .close 20 0x217071207210725471547054708387424051502182a980a942a67495a4652165a964986495646154
private theorem box36647_15_gram262_checked : box36647_15_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram261_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram262_run (by decide +kernel)

private def box36647_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram261_right.bind (run row36647Orientation.signs 8 0x7210725471547054708387424051502182a980a9749542652165a964986495646154))).map Grid.toRows)
private def box36647_15_gram263_run0 : Option (Grid 11) := box36647_15_gram263_run0Rows.map Grid.ofRows
private theorem box36647_15_gram263_run0_eq : (box36647_15_gram261_right.bind (run row36647Orientation.signs 8 0x7210725471547054708387424051502182a980a9749542652165a964986495646154)) = box36647_15_gram263_run0 := by decide +kernel

private def box36647_15_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram263_run0.bind (run row36647Orientation.signs 8 0x7210725471547054708387424051502182a9))).map Grid.toRows)
private def box36647_15_gram263_run8 : Option (Grid 11) := box36647_15_gram263_run8Rows.map Grid.ofRows
private theorem box36647_15_gram263_run8_eq : (box36647_15_gram263_run0.bind (run row36647Orientation.signs 8 0x7210725471547054708387424051502182a9)) = box36647_15_gram263_run8 := by decide +kernel

private def box36647_15_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram263_run8.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_15_gram263_run16 : Option (Grid 11) := box36647_15_gram263_run16Rows.map Grid.ofRows
private theorem box36647_15_gram263_run16_eq : (box36647_15_gram263_run8.bind (run row36647Orientation.signs 1 0x7210)) = box36647_15_gram263_run16 := by decide +kernel

private theorem box36647_15_gram263_run : box36647_15_gram261_right.bind (run row36647Orientation.signs 17 0x7210725471547054708387424051502182a980a9749542652165a964986495646154) = box36647_15_gram263_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x7210725471547054708387424051502182a980a9749542652165a964986495646154 box36647_15_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x7210725471547054708387424051502182a9 box36647_15_gram263_run8_eq (box36647_15_gram263_run16_eq))

def box36647_15_gram263 : Tree 11 := .close 17 0x7210725471547054708387424051502182a980a9749542652165a964986495646154
private theorem box36647_15_gram263_checked : box36647_15_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram261_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram263_run (by decide +kernel)

def box36647_15_gram261 : Tree 11 := .split 22 0x7254749290a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251 4 6 (-194956254764688) box36647_15_gram262 box36647_15_gram263
private theorem box36647_15_gram261_checked : box36647_15_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram260_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram261_run box36647_15_gram261_left_eq box36647_15_gram261_right_eq box36647_15_gram262_checked box36647_15_gram263_checked

private def box36647_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram260_right.bind (run row36647Orientation.signs 8 0x90a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_15_gram264_run0 : Option (Grid 11) := box36647_15_gram264_run0Rows.map Grid.ofRows
private theorem box36647_15_gram264_run0_eq : (box36647_15_gram260_right.bind (run row36647Orientation.signs 8 0x90a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251)) = box36647_15_gram264_run0 := by decide +kernel

private def box36647_15_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram264_run0.bind (run row36647Orientation.signs 8 0x90a1904186a4a964925472549154a062a052605250424051))).map Grid.toRows)
private def box36647_15_gram264_run8 : Option (Grid 11) := box36647_15_gram264_run8Rows.map Grid.ofRows
private theorem box36647_15_gram264_run8_eq : (box36647_15_gram264_run0.bind (run row36647Orientation.signs 8 0x90a1904186a4a964925472549154a062a052605250424051)) = box36647_15_gram264_run8 := by decide +kernel

private def box36647_15_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram264_run8.bind (run row36647Orientation.signs 4 0x90a1904186a4a964))).map Grid.toRows)
private def box36647_15_gram264_run16 : Option (Grid 11) := box36647_15_gram264_run16Rows.map Grid.ofRows
private theorem box36647_15_gram264_run16_eq : (box36647_15_gram264_run8.bind (run row36647Orientation.signs 4 0x90a1904186a4a964)) = box36647_15_gram264_run16 := by decide +kernel

private theorem box36647_15_gram264_run : box36647_15_gram260_right.bind (run row36647Orientation.signs 20 0x90a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251) = box36647_15_gram264_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x90a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251 box36647_15_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x90a1904186a4a964925472549154a062a052605250424051 box36647_15_gram264_run8_eq (box36647_15_gram264_run16_eq))

private def box36647_15_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram264_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram264_left : Option (Grid 11) := box36647_15_gram264_leftRows.map Grid.ofRows
private theorem box36647_15_gram264_left_eq : splitChild? row36647Orientation.signs box36647_15_gram264_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram264_left := by decide +kernel

private def box36647_15_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram264_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram264_right : Option (Grid 11) := box36647_15_gram264_rightRows.map Grid.ofRows
private theorem box36647_15_gram264_right_eq : splitChild? row36647Orientation.signs box36647_15_gram264_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram264_right := by decide +kernel

private def box36647_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram264_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708387424051502182a980a942a67495a46571652165a964986495646154))).map Grid.toRows)
private def box36647_15_gram265_run0 : Option (Grid 11) := box36647_15_gram265_run0Rows.map Grid.ofRows
private theorem box36647_15_gram265_run0_eq : (box36647_15_gram264_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708387424051502182a980a942a67495a46571652165a964986495646154)) = box36647_15_gram265_run0 := by decide +kernel

private def box36647_15_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram265_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708387424051502182a980a942a6))).map Grid.toRows)
private def box36647_15_gram265_run8 : Option (Grid 11) := box36647_15_gram265_run8Rows.map Grid.ofRows
private theorem box36647_15_gram265_run8_eq : (box36647_15_gram265_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708387424051502182a980a942a6)) = box36647_15_gram265_run8 := by decide +kernel

private def box36647_15_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram265_run8.bind (run row36647Orientation.signs 8 0x20717251702121707120721072547154))).map Grid.toRows)
private def box36647_15_gram265_run16 : Option (Grid 11) := box36647_15_gram265_run16Rows.map Grid.ofRows
private theorem box36647_15_gram265_run16_eq : (box36647_15_gram265_run8.bind (run row36647Orientation.signs 8 0x20717251702121707120721072547154)) = box36647_15_gram265_run16 := by decide +kernel

private theorem box36647_15_gram265_run : box36647_15_gram264_left.bind (run row36647Orientation.signs 24 0x207172517021217071207210725471547054708387424051502182a980a942a67495a46571652165a964986495646154) = box36647_15_gram265_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x207172517021217071207210725471547054708387424051502182a980a942a67495a46571652165a964986495646154 box36647_15_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x207172517021217071207210725471547054708387424051502182a980a942a6 box36647_15_gram265_run8_eq (box36647_15_gram265_run16_eq))

def box36647_15_gram265 : Tree 11 := .close 24 0x207172517021217071207210725471547054708387424051502182a980a942a67495a46571652165a964986495646154
private theorem box36647_15_gram265_checked : box36647_15_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram264_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram265_run (by decide +kernel)

private def box36647_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram264_right.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a942a67495a96498649564))).map Grid.toRows)
private def box36647_15_gram266_run0 : Option (Grid 11) := box36647_15_gram266_run0Rows.map Grid.ofRows
private theorem box36647_15_gram266_run0_eq : (box36647_15_gram264_right.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a942a67495a96498649564)) = box36647_15_gram266_run0 := by decide +kernel

private def box36647_15_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram266_run0.bind (run row36647Orientation.signs 5 0x21707120721071547083))).map Grid.toRows)
private def box36647_15_gram266_run8 : Option (Grid 11) := box36647_15_gram266_run8Rows.map Grid.ofRows
private theorem box36647_15_gram266_run8_eq : (box36647_15_gram266_run0.bind (run row36647Orientation.signs 5 0x21707120721071547083)) = box36647_15_gram266_run8 := by decide +kernel

private theorem box36647_15_gram266_run : box36647_15_gram264_right.bind (run row36647Orientation.signs 13 0x21707120721071547083874282a980a942a67495a96498649564) = box36647_15_gram266_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x21707120721071547083874282a980a942a67495a96498649564 box36647_15_gram266_run0_eq (box36647_15_gram266_run8_eq)

def box36647_15_gram266 : Tree 11 := .close 13 0x21707120721071547083874282a980a942a67495a96498649564
private theorem box36647_15_gram266_checked : box36647_15_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram264_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram266_run (by decide +kernel)

def box36647_15_gram264 : Tree 11 := .split 20 0x90a1904186a4a964925472549154a062a05260525042405150217495a46542652165956461544251 4 6 (-194956254764688) box36647_15_gram265 box36647_15_gram266
private theorem box36647_15_gram264_checked : box36647_15_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram260_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram264_run box36647_15_gram264_left_eq box36647_15_gram264_right_eq box36647_15_gram265_checked box36647_15_gram266_checked

def box36647_15_gram260 : Tree 11 := .split 1 0xa265 4 5 (72169850332888) box36647_15_gram261 box36647_15_gram264
private theorem box36647_15_gram260_checked : box36647_15_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram260_run box36647_15_gram260_left_eq box36647_15_gram260_right_eq box36647_15_gram261_checked box36647_15_gram264_checked

def box36647_15_gram256 : Tree 11 := .split 1 0x8694 5 6 (66030530111298) box36647_15_gram257 box36647_15_gram260
private theorem box36647_15_gram256_checked : box36647_15_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram255_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram256_run box36647_15_gram256_left_eq box36647_15_gram256_right_eq box36647_15_gram257_checked box36647_15_gram260_checked

private theorem box36647_15_gram267_run : box36647_15_gram255_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram255_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram255_right

private def box36647_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram255_right 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram267_left : Option (Grid 11) := box36647_15_gram267_leftRows.map Grid.ofRows
private theorem box36647_15_gram267_left_eq : splitChild? row36647Orientation.signs box36647_15_gram255_right 0 0 5 6 (66030530111298) false = box36647_15_gram267_left := by decide +kernel

private def box36647_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram255_right 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram267_right : Option (Grid 11) := box36647_15_gram267_rightRows.map Grid.ofRows
private theorem box36647_15_gram267_right_eq : splitChild? row36647Orientation.signs box36647_15_gram255_right 0 0 5 6 (66030530111298) true = box36647_15_gram267_right := by decide +kernel

private def box36647_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram267_left.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_15_gram268_run0 : Option (Grid 11) := box36647_15_gram268_run0Rows.map Grid.ofRows
private theorem box36647_15_gram268_run0_eq : (box36647_15_gram267_left.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a1652165956461546152)) = box36647_15_gram268_run0 := by decide +kernel

private def box36647_15_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram268_run0.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495))).map Grid.toRows)
private def box36647_15_gram268_run8 : Option (Grid 11) := box36647_15_gram268_run8Rows.map Grid.ofRows
private theorem box36647_15_gram268_run8_eq : (box36647_15_gram268_run0.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495)) = box36647_15_gram268_run8 := by decide +kernel

private def box36647_15_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram268_run8.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a9649254))).map Grid.toRows)
private def box36647_15_gram268_run16 : Option (Grid 11) := box36647_15_gram268_run16Rows.map Grid.ofRows
private theorem box36647_15_gram268_run16_eq : (box36647_15_gram268_run8.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a9649254)) = box36647_15_gram268_run16 := by decide +kernel

private def box36647_15_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram268_run16.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a9))).map Grid.toRows)
private def box36647_15_gram268_run24 : Option (Grid 11) := box36647_15_gram268_run24Rows.map Grid.ofRows
private theorem box36647_15_gram268_run24_eq : (box36647_15_gram268_run16.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a9)) = box36647_15_gram268_run24 := by decide +kernel

private def box36647_15_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram268_run24.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a098708380737492907287427021))).map Grid.toRows)
private def box36647_15_gram268_run32 : Option (Grid 11) := box36647_15_gram268_run32Rows.map Grid.ofRows
private theorem box36647_15_gram268_run32_eq : (box36647_15_gram268_run24.bind (run row36647Orientation.signs 8 0x7210715470837021712080a9a098708380737492907287427021)) = box36647_15_gram268_run32 := by decide +kernel

private def box36647_15_gram268_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram268_run32.bind (run row36647Orientation.signs 5 0x72107154708370217120))).map Grid.toRows)
private def box36647_15_gram268_run40 : Option (Grid 11) := box36647_15_gram268_run40Rows.map Grid.ofRows
private theorem box36647_15_gram268_run40_eq : (box36647_15_gram268_run32.bind (run row36647Orientation.signs 5 0x72107154708370217120)) = box36647_15_gram268_run40 := by decide +kernel

private theorem box36647_15_gram268_run : box36647_15_gram267_left.bind (run row36647Orientation.signs 45 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a1652165956461546152) = box36647_15_gram268_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a1652165956461546152 box36647_15_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495 box36647_15_gram268_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a9649254 box36647_15_gram268_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a9 box36647_15_gram268_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x7210715470837021712080a9a098708380737492907287427021 box36647_15_gram268_run32_eq (box36647_15_gram268_run40_eq)))))

def box36647_15_gram268 : Tree 11 := .close 45 0x7210715470837021712080a9a09870838073749290728742702171207254715470837492874282a980a998647254749290a1904186a4a964925472549154a06260525042405150217495a465a2654265a1652165956461546152
private theorem box36647_15_gram268_checked : box36647_15_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram267_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram268_run (by decide +kernel)

private def box36647_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram267_right.bind (run row36647Orientation.signs 8 0x7254749298647254749286a4a96492547254502182a67495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram269_run0 : Option (Grid 11) := box36647_15_gram269_run0Rows.map Grid.ofRows
private theorem box36647_15_gram269_run0_eq : (box36647_15_gram267_right.bind (run row36647Orientation.signs 8 0x7254749298647254749286a4a96492547254502182a67495a465a26542652165956461546152)) = box36647_15_gram269_run0 := by decide +kernel

private def box36647_15_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram269_run0.bind (run row36647Orientation.signs 8 0x7254749298647254749286a4a96492547254502182a6))).map Grid.toRows)
private def box36647_15_gram269_run8 : Option (Grid 11) := box36647_15_gram269_run8Rows.map Grid.ofRows
private theorem box36647_15_gram269_run8_eq : (box36647_15_gram269_run0.bind (run row36647Orientation.signs 8 0x7254749298647254749286a4a96492547254502182a6)) = box36647_15_gram269_run8 := by decide +kernel

private def box36647_15_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram269_run8.bind (run row36647Orientation.signs 3 0x725474929864))).map Grid.toRows)
private def box36647_15_gram269_run16 : Option (Grid 11) := box36647_15_gram269_run16Rows.map Grid.ofRows
private theorem box36647_15_gram269_run16_eq : (box36647_15_gram269_run8.bind (run row36647Orientation.signs 3 0x725474929864)) = box36647_15_gram269_run16 := by decide +kernel

private theorem box36647_15_gram269_run : box36647_15_gram267_right.bind (run row36647Orientation.signs 19 0x7254749298647254749286a4a96492547254502182a67495a465a26542652165956461546152) = box36647_15_gram269_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x7254749298647254749286a4a96492547254502182a67495a465a26542652165956461546152 box36647_15_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x7254749298647254749286a4a96492547254502182a6 box36647_15_gram269_run8_eq (box36647_15_gram269_run16_eq))

private def box36647_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram269_run16 0 0 4 5 (72169850332888) false).map Grid.toRows)
private def box36647_15_gram269_left : Option (Grid 11) := box36647_15_gram269_leftRows.map Grid.ofRows
private theorem box36647_15_gram269_left_eq : splitChild? row36647Orientation.signs box36647_15_gram269_run16 0 0 4 5 (72169850332888) false = box36647_15_gram269_left := by decide +kernel

private def box36647_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram269_run16 0 0 4 5 (72169850332888) true).map Grid.toRows)
private def box36647_15_gram269_right : Option (Grid 11) := box36647_15_gram269_rightRows.map Grid.ofRows
private theorem box36647_15_gram269_right_eq : splitChild? row36647Orientation.signs box36647_15_gram269_run16 0 0 4 5 (72169850332888) true = box36647_15_gram269_right := by decide +kernel

private def box36647_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram269_left.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a46542657165216595647654925472547154615474924251))).map Grid.toRows)
private def box36647_15_gram270_run0 : Option (Grid 11) := box36647_15_gram270_run0Rows.map Grid.ofRows
private theorem box36647_15_gram270_run0_eq : (box36647_15_gram269_left.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a46542657165216595647654925472547154615474924251)) = box36647_15_gram270_run0 := by decide +kernel

private def box36647_15_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram270_run0.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a465426571652165))).map Grid.toRows)
private def box36647_15_gram270_run8 : Option (Grid 11) := box36647_15_gram270_run8Rows.map Grid.ofRows
private theorem box36647_15_gram270_run8_eq : (box36647_15_gram270_run0.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a465426571652165)) = box36647_15_gram270_run8 := by decide +kernel

private def box36647_15_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram270_run8.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a49154715480737492a062605298428742854250424051))).map Grid.toRows)
private def box36647_15_gram270_run16 : Option (Grid 11) := box36647_15_gram270_run16Rows.map Grid.ofRows
private theorem box36647_15_gram270_run16_eq : (box36647_15_gram270_run8.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a49154715480737492a062605298428742854250424051)) = box36647_15_gram270_run16 := by decide +kernel

private def box36647_15_gram270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram270_run16.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a4915471548073))).map Grid.toRows)
private def box36647_15_gram270_run24 : Option (Grid 11) := box36647_15_gram270_run24Rows.map Grid.ofRows
private theorem box36647_15_gram270_run24_eq : (box36647_15_gram270_run16.bind (run row36647Orientation.signs 8 0x807387428041704182a981a940a8806586a4915471548073)) = box36647_15_gram270_run24 := by decide +kernel

private def box36647_15_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram270_run24.bind (run row36647Orientation.signs 4 0x8073874280417041))).map Grid.toRows)
private def box36647_15_gram270_run32 : Option (Grid 11) := box36647_15_gram270_run32Rows.map Grid.ofRows
private theorem box36647_15_gram270_run32_eq : (box36647_15_gram270_run24.bind (run row36647Orientation.signs 4 0x8073874280417041)) = box36647_15_gram270_run32 := by decide +kernel

private theorem box36647_15_gram270_run : box36647_15_gram269_left.bind (run row36647Orientation.signs 36 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a46542657165216595647654925472547154615474924251) = box36647_15_gram270_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a46542657165216595647654925472547154615474924251 box36647_15_gram270_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a465426571652165 box36647_15_gram270_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x807387428041704182a981a940a8806586a49154715480737492a062605298428742854250424051 box36647_15_gram270_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x807387428041704182a981a940a8806586a4915471548073 box36647_15_gram270_run24_eq (box36647_15_gram270_run32_eq))))

def box36647_15_gram270 : Tree 11 := .close 36 0x807387428041704182a981a940a8806586a49154715480737492a0626052984287428542504240517021502182a97495a46542657165216595647654925472547154615474924251
private theorem box36647_15_gram270_checked : box36647_15_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram270_run (by decide +kernel)

private def box36647_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram269_right.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154715461547492a452a052504242514051))).map Grid.toRows)
private def box36647_15_gram271_run0 : Option (Grid 11) := box36647_15_gram271_run0Rows.map Grid.ofRows
private theorem box36647_15_gram271_run0_eq : (box36647_15_gram269_right.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154715461547492a452a052504242514051)) = box36647_15_gram271_run0 := by decide +kernel

private def box36647_15_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram271_run0.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154))).map Grid.toRows)
private def box36647_15_gram271_run8 : Option (Grid 11) := box36647_15_gram271_run8Rows.map Grid.ofRows
private theorem box36647_15_gram271_run8_eq : (box36647_15_gram271_run0.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154)) = box36647_15_gram271_run8 := by decide +kernel

private def box36647_15_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram271_run8.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a165))).map Grid.toRows)
private def box36647_15_gram271_run16 : Option (Grid 11) := box36647_15_gram271_run16Rows.map Grid.ofRows
private theorem box36647_15_gram271_run16_eq : (box36647_15_gram271_run8.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a165)) = box36647_15_gram271_run16 := by decide +kernel

private def box36647_15_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram271_run16.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1))).map Grid.toRows)
private def box36647_15_gram271_run24 : Option (Grid 11) := box36647_15_gram271_run24Rows.map Grid.ofRows
private theorem box36647_15_gram271_run24_eq : (box36647_15_gram271_run16.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1)) = box36647_15_gram271_run24 := by decide +kernel

private def box36647_15_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram271_run24.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a9649254))).map Grid.toRows)
private def box36647_15_gram271_run32 : Option (Grid 11) := box36647_15_gram271_run32Rows.map Grid.ofRows
private theorem box36647_15_gram271_run32_eq : (box36647_15_gram271_run24.bind (run row36647Orientation.signs 8 0x8140812082a980a990a840a8a098806586a4a9649254)) = box36647_15_gram271_run32 := by decide +kernel

private def box36647_15_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram271_run32.bind (run row36647Orientation.signs 3 0x8140812082a9))).map Grid.toRows)
private def box36647_15_gram271_run40 : Option (Grid 11) := box36647_15_gram271_run40Rows.map Grid.ofRows
private theorem box36647_15_gram271_run40_eq : (box36647_15_gram271_run32.bind (run row36647Orientation.signs 3 0x8140812082a9)) = box36647_15_gram271_run40 := by decide +kernel

private theorem box36647_15_gram271_run : box36647_15_gram269_right.bind (run row36647Orientation.signs 43 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154715461547492a452a052504242514051) = box36647_15_gram271_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154715461547492a452a052504242514051 box36647_15_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154 box36647_15_gram271_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a165 box36647_15_gram271_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1 box36647_15_gram271_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x8140812082a980a990a840a8a098806586a4a9649254 box36647_15_gram271_run32_eq (box36647_15_gram271_run40_eq)))))

def box36647_15_gram271 : Tree 11 := .close 43 0x8140812082a980a990a840a8a098806586a4a96492548073a0626052984287428542504290a1405190417021502182a9a4654265a16571652165a96495647654925472549154715461547492a452a052504242514051
private theorem box36647_15_gram271_checked : box36647_15_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram269_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram271_run (by decide +kernel)

def box36647_15_gram269 : Tree 11 := .split 19 0x7254749298647254749286a4a96492547254502182a67495a465a26542652165956461546152 4 5 (72169850332888) box36647_15_gram270 box36647_15_gram271
private theorem box36647_15_gram269_checked : box36647_15_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram267_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram269_run box36647_15_gram269_left_eq box36647_15_gram269_right_eq box36647_15_gram270_checked box36647_15_gram271_checked

def box36647_15_gram267 : Tree 11 := .split 0 0x0 5 6 (66030530111298) box36647_15_gram268 box36647_15_gram269
private theorem box36647_15_gram267_checked : box36647_15_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram255_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram267_run box36647_15_gram267_left_eq box36647_15_gram267_right_eq box36647_15_gram268_checked box36647_15_gram269_checked

def box36647_15_gram255 : Tree 11 := .split 1 0x4251 4 6 (-188816934543098) box36647_15_gram256 box36647_15_gram267
private theorem box36647_15_gram255_checked : box36647_15_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram239_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram255_run box36647_15_gram255_left_eq box36647_15_gram255_right_eq box36647_15_gram256_checked box36647_15_gram267_checked

def box36647_15_gram239 : Tree 11 := .split 8 0x21a66154615221a661949154a2659564 4 5 (66030530111298) box36647_15_gram240 box36647_15_gram255
theorem box36647_15_gram239_checked : box36647_15_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram238_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram239_run box36647_15_gram239_left_eq box36647_15_gram239_right_eq box36647_15_gram240_checked box36647_15_gram255_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

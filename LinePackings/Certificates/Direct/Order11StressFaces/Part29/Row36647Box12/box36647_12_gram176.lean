module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram156_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_12_gram176_run0 : Option (Grid 11) := box36647_12_gram176_run0Rows.map Grid.ofRows
private theorem box36647_12_gram176_run0_eq : (box36647_12_gram156_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram176_run0 := by decide +kernel

private theorem box36647_12_gram176_run : box36647_12_gram156_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram176_run0 :=
  box36647_12_gram176_run0_eq

private def box36647_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram176_run0 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram176_left : Option (Grid 11) := box36647_12_gram176_leftRows.map Grid.ofRows
private theorem box36647_12_gram176_left_eq : splitChild? row36647Orientation.signs box36647_12_gram176_run0 0 0 4 5 (63107408756382) false = box36647_12_gram176_left := by decide +kernel

private def box36647_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram176_run0 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram176_right : Option (Grid 11) := box36647_12_gram176_rightRows.map Grid.ofRows
private theorem box36647_12_gram176_right_eq : splitChild? row36647Orientation.signs box36647_12_gram176_run0 0 0 4 5 (63107408756382) true = box36647_12_gram176_right := by decide +kernel

private def box36647_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram176_left.bind (run row36647Orientation.signs 4 0x425121a661949154))).map Grid.toRows)
private def box36647_12_gram177_run0 : Option (Grid 11) := box36647_12_gram177_run0Rows.map Grid.ofRows
private theorem box36647_12_gram177_run0_eq : (box36647_12_gram176_left.bind (run row36647Orientation.signs 4 0x425121a661949154)) = box36647_12_gram177_run0 := by decide +kernel

private theorem box36647_12_gram177_run : box36647_12_gram176_left.bind (run row36647Orientation.signs 4 0x425121a661949154) = box36647_12_gram177_run0 :=
  box36647_12_gram177_run0_eq

private def box36647_12_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram177_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram177_left : Option (Grid 11) := box36647_12_gram177_leftRows.map Grid.ofRows
private theorem box36647_12_gram177_left_eq : splitChild? row36647Orientation.signs box36647_12_gram177_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram177_left := by decide +kernel

private def box36647_12_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram177_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram177_right : Option (Grid 11) := box36647_12_gram177_rightRows.map Grid.ofRows
private theorem box36647_12_gram177_right_eq : splitChild? row36647Orientation.signs box36647_12_gram177_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram177_right := by decide +kernel

private def box36647_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram177_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram178_run0 : Option (Grid 11) := box36647_12_gram178_run0Rows.map Grid.ofRows
private theorem box36647_12_gram178_run0_eq : (box36647_12_gram177_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram178_run0 := by decide +kernel

private theorem box36647_12_gram178_run : box36647_12_gram177_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram178_run0 :=
  box36647_12_gram178_run0_eq

private def box36647_12_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram178_run0 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram178_left : Option (Grid 11) := box36647_12_gram178_leftRows.map Grid.ofRows
private theorem box36647_12_gram178_left_eq : splitChild? row36647Orientation.signs box36647_12_gram178_run0 0 0 5 6 (87961694398547) false = box36647_12_gram178_left := by decide +kernel

private def box36647_12_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram178_run0 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram178_right : Option (Grid 11) := box36647_12_gram178_rightRows.map Grid.ofRows
private theorem box36647_12_gram178_right_eq : splitChild? row36647Orientation.signs box36647_12_gram178_run0 0 0 5 6 (87961694398547) true = box36647_12_gram178_right := by decide +kernel

private def box36647_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram178_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a681a686a49254725450217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_12_gram179_run0 : Option (Grid 11) := box36647_12_gram179_run0Rows.map Grid.ofRows
private theorem box36647_12_gram179_run0_eq : (box36647_12_gram178_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a681a686a49254725450217495a465a26542652165956461546152)) = box36647_12_gram179_run0 := by decide +kernel

private def box36647_12_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram179_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a681a686a4925472545021))).map Grid.toRows)
private def box36647_12_gram179_run8 : Option (Grid 11) := box36647_12_gram179_run8Rows.map Grid.ofRows
private theorem box36647_12_gram179_run8_eq : (box36647_12_gram179_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a681a686a4925472545021)) = box36647_12_gram179_run8 := by decide +kernel

private def box36647_12_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram179_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_12_gram179_run16 : Option (Grid 11) := box36647_12_gram179_run16Rows.map Grid.ofRows
private theorem box36647_12_gram179_run16_eq : (box36647_12_gram179_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_12_gram179_run16 := by decide +kernel

private theorem box36647_12_gram179_run : box36647_12_gram178_left.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a681a686a49254725450217495a465a26542652165956461546152) = box36647_12_gram179_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a681a686a49254725450217495a465a26542652165956461546152 box36647_12_gram179_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a681a686a4925472545021 box36647_12_gram179_run8_eq (box36647_12_gram179_run16_eq))

private def box36647_12_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram179_run16 0 0 4 5 (56893837345841) false).map Grid.toRows)
private def box36647_12_gram179_left : Option (Grid 11) := box36647_12_gram179_leftRows.map Grid.ofRows
private theorem box36647_12_gram179_left_eq : splitChild? row36647Orientation.signs box36647_12_gram179_run16 0 0 4 5 (56893837345841) false = box36647_12_gram179_left := by decide +kernel

private def box36647_12_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram179_run16 0 0 4 5 (56893837345841) true).map Grid.toRows)
private def box36647_12_gram179_right : Option (Grid 11) := box36647_12_gram179_rightRows.map Grid.ofRows
private theorem box36647_12_gram179_right_eq : splitChild? row36647Orientation.signs box36647_12_gram179_run16 0 0 4 5 (56893837345841) true = box36647_12_gram179_right := by decide +kernel

private def box36647_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram179_left.bind (run row36647Orientation.signs 8 0x2170712072107254715470838742804182a67495426581949564725491548154749242514051))).map Grid.toRows)
private def box36647_12_gram180_run0 : Option (Grid 11) := box36647_12_gram180_run0Rows.map Grid.ofRows
private theorem box36647_12_gram180_run0_eq : (box36647_12_gram179_left.bind (run row36647Orientation.signs 8 0x2170712072107254715470838742804182a67495426581949564725491548154749242514051)) = box36647_12_gram180_run0 := by decide +kernel

private def box36647_12_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram180_run0.bind (run row36647Orientation.signs 8 0x2170712072107254715470838742804182a674954265))).map Grid.toRows)
private def box36647_12_gram180_run8 : Option (Grid 11) := box36647_12_gram180_run8Rows.map Grid.ofRows
private theorem box36647_12_gram180_run8_eq : (box36647_12_gram180_run0.bind (run row36647Orientation.signs 8 0x2170712072107254715470838742804182a674954265)) = box36647_12_gram180_run8 := by decide +kernel

private def box36647_12_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram180_run8.bind (run row36647Orientation.signs 3 0x217071207210))).map Grid.toRows)
private def box36647_12_gram180_run16 : Option (Grid 11) := box36647_12_gram180_run16Rows.map Grid.ofRows
private theorem box36647_12_gram180_run16_eq : (box36647_12_gram180_run8.bind (run row36647Orientation.signs 3 0x217071207210)) = box36647_12_gram180_run16 := by decide +kernel

private theorem box36647_12_gram180_run : box36647_12_gram179_left.bind (run row36647Orientation.signs 19 0x2170712072107254715470838742804182a67495426581949564725491548154749242514051) = box36647_12_gram180_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x2170712072107254715470838742804182a67495426581949564725491548154749242514051 box36647_12_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x2170712072107254715470838742804182a674954265 box36647_12_gram180_run8_eq (box36647_12_gram180_run16_eq))

def box36647_12_gram180 : Tree 11 := .close 19 0x2170712072107254715470838742804182a67495426581949564725491548154749242514051
private theorem box36647_12_gram180_checked : box36647_12_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram179_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram180_run (by decide +kernel)

private def box36647_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram179_right.bind (run row36647Orientation.signs 8 0x97547492957174517120925472549154715470838742804182a67495426595647254815442514051))).map Grid.toRows)
private def box36647_12_gram181_run0 : Option (Grid 11) := box36647_12_gram181_run0Rows.map Grid.ofRows
private theorem box36647_12_gram181_run0_eq : (box36647_12_gram179_right.bind (run row36647Orientation.signs 8 0x97547492957174517120925472549154715470838742804182a67495426595647254815442514051)) = box36647_12_gram181_run0 := by decide +kernel

private def box36647_12_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram181_run0.bind (run row36647Orientation.signs 8 0x975474929571745171209254725491547154708387428041))).map Grid.toRows)
private def box36647_12_gram181_run8 : Option (Grid 11) := box36647_12_gram181_run8Rows.map Grid.ofRows
private theorem box36647_12_gram181_run8_eq : (box36647_12_gram181_run0.bind (run row36647Orientation.signs 8 0x975474929571745171209254725491547154708387428041)) = box36647_12_gram181_run8 := by decide +kernel

private def box36647_12_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram181_run8.bind (run row36647Orientation.signs 4 0x9754749295717451))).map Grid.toRows)
private def box36647_12_gram181_run16 : Option (Grid 11) := box36647_12_gram181_run16Rows.map Grid.ofRows
private theorem box36647_12_gram181_run16_eq : (box36647_12_gram181_run8.bind (run row36647Orientation.signs 4 0x9754749295717451)) = box36647_12_gram181_run16 := by decide +kernel

private theorem box36647_12_gram181_run : box36647_12_gram179_right.bind (run row36647Orientation.signs 20 0x97547492957174517120925472549154715470838742804182a67495426595647254815442514051) = box36647_12_gram181_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x97547492957174517120925472549154715470838742804182a67495426595647254815442514051 box36647_12_gram181_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x975474929571745171209254725491547154708387428041 box36647_12_gram181_run8_eq (box36647_12_gram181_run16_eq))

def box36647_12_gram181 : Tree 11 := .close 20 0x97547492957174517120925472549154715470838742804182a67495426595647254815442514051
private theorem box36647_12_gram181_checked : box36647_12_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram179_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram181_run (by decide +kernel)

def box36647_12_gram179 : Tree 11 := .split 18 0x85a6865485a6865485a681a686a49254725450217495a465a26542652165956461546152 4 5 (56893837345841) box36647_12_gram180 box36647_12_gram181
private theorem box36647_12_gram179_checked : box36647_12_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram178_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram179_run box36647_12_gram179_left_eq box36647_12_gram179_right_eq box36647_12_gram180_checked box36647_12_gram181_checked

private def box36647_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram178_right.bind (run row36647Orientation.signs 8 0x215442a67254a45242a67495a465a2659564))).map Grid.toRows)
private def box36647_12_gram182_run0 : Option (Grid 11) := box36647_12_gram182_run0Rows.map Grid.ofRows
private theorem box36647_12_gram182_run0_eq : (box36647_12_gram178_right.bind (run row36647Orientation.signs 8 0x215442a67254a45242a67495a465a2659564)) = box36647_12_gram182_run0 := by decide +kernel

private def box36647_12_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram182_run0.bind (run row36647Orientation.signs 1 0x2154))).map Grid.toRows)
private def box36647_12_gram182_run8 : Option (Grid 11) := box36647_12_gram182_run8Rows.map Grid.ofRows
private theorem box36647_12_gram182_run8_eq : (box36647_12_gram182_run0.bind (run row36647Orientation.signs 1 0x2154)) = box36647_12_gram182_run8 := by decide +kernel

private theorem box36647_12_gram182_run : box36647_12_gram178_right.bind (run row36647Orientation.signs 9 0x215442a67254a45242a67495a465a2659564) = box36647_12_gram182_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x215442a67254a45242a67495a465a2659564 box36647_12_gram182_run0_eq (box36647_12_gram182_run8_eq)

private def box36647_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram182_run8 0 0 5 6 (94175265809088) false).map Grid.toRows)
private def box36647_12_gram182_left : Option (Grid 11) := box36647_12_gram182_leftRows.map Grid.ofRows
private theorem box36647_12_gram182_left_eq : splitChild? row36647Orientation.signs box36647_12_gram182_run8 0 0 5 6 (94175265809088) false = box36647_12_gram182_left := by decide +kernel

private def box36647_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram182_run8 0 0 5 6 (94175265809088) true).map Grid.toRows)
private def box36647_12_gram182_right : Option (Grid 11) := box36647_12_gram182_rightRows.map Grid.ofRows
private theorem box36647_12_gram182_right_eq : splitChild? row36647Orientation.signs box36647_12_gram182_run8 0 0 5 6 (94175265809088) true = box36647_12_gram182_right := by decide +kernel

private def box36647_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram182_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470838742804182a642a681a67495a465a265a16595646154615240515021))).map Grid.toRows)
private def box36647_12_gram183_run0 : Option (Grid 11) := box36647_12_gram183_run0Rows.map Grid.ofRows
private theorem box36647_12_gram183_run0_eq : (box36647_12_gram182_left.bind (run row36647Orientation.signs 8 0x9465957474517120725470838742804182a642a681a67495a465a265a16595646154615240515021)) = box36647_12_gram183_run0 := by decide +kernel

private def box36647_12_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram183_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470838742804182a642a681a67495))).map Grid.toRows)
private def box36647_12_gram183_run8 : Option (Grid 11) := box36647_12_gram183_run8Rows.map Grid.ofRows
private theorem box36647_12_gram183_run8_eq : (box36647_12_gram183_run0.bind (run row36647Orientation.signs 8 0x9465957474517120725470838742804182a642a681a67495)) = box36647_12_gram183_run8 := by decide +kernel

private def box36647_12_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram183_run8.bind (run row36647Orientation.signs 4 0x9465957474517120))).map Grid.toRows)
private def box36647_12_gram183_run16 : Option (Grid 11) := box36647_12_gram183_run16Rows.map Grid.ofRows
private theorem box36647_12_gram183_run16_eq : (box36647_12_gram183_run8.bind (run row36647Orientation.signs 4 0x9465957474517120)) = box36647_12_gram183_run16 := by decide +kernel

private theorem box36647_12_gram183_run : box36647_12_gram182_left.bind (run row36647Orientation.signs 20 0x9465957474517120725470838742804182a642a681a67495a465a265a16595646154615240515021) = box36647_12_gram183_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x9465957474517120725470838742804182a642a681a67495a465a265a16595646154615240515021 box36647_12_gram183_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x9465957474517120725470838742804182a642a681a67495 box36647_12_gram183_run8_eq (box36647_12_gram183_run16_eq))

def box36647_12_gram183 : Tree 11 := .close 20 0x9465957474517120725470838742804182a642a681a67495a465a265a16595646154615240515021
private theorem box36647_12_gram183_checked : box36647_12_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram182_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram183_run (by decide +kernel)

private def box36647_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram182_right.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465a265a165216595646154615240515021))).map Grid.toRows)
private def box36647_12_gram184_run0 : Option (Grid 11) := box36647_12_gram184_run0Rows.map Grid.ofRows
private theorem box36647_12_gram184_run0_eq : (box36647_12_gram182_right.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465a265a165216595646154615240515021)) = box36647_12_gram184_run0 := by decide +kernel

private def box36647_12_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram184_run0.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465))).map Grid.toRows)
private def box36647_12_gram184_run8 : Option (Grid 11) := box36647_12_gram184_run8Rows.map Grid.ofRows
private theorem box36647_12_gram184_run8_eq : (box36647_12_gram184_run0.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465)) = box36647_12_gram184_run8 := by decide +kernel

private def box36647_12_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram184_run8.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a742))).map Grid.toRows)
private def box36647_12_gram184_run16 : Option (Grid 11) := box36647_12_gram184_run16Rows.map Grid.ofRows
private theorem box36647_12_gram184_run16_eq : (box36647_12_gram184_run8.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a742)) = box36647_12_gram184_run16 := by decide +kernel

private def box36647_12_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram184_run16.bind (run row36647Orientation.signs 8 0x721072a5a765716570657694708380726052))).map Grid.toRows)
private def box36647_12_gram184_run24 : Option (Grid 11) := box36647_12_gram184_run24Rows.map Grid.ofRows
private theorem box36647_12_gram184_run24_eq : (box36647_12_gram184_run16.bind (run row36647Orientation.signs 8 0x721072a5a765716570657694708380726052)) = box36647_12_gram184_run24 := by decide +kernel

private def box36647_12_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram184_run24.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_12_gram184_run32 : Option (Grid 11) := box36647_12_gram184_run32Rows.map Grid.ofRows
private theorem box36647_12_gram184_run32_eq : (box36647_12_gram184_run24.bind (run row36647Orientation.signs 1 0x7210)) = box36647_12_gram184_run32 := by decide +kernel

private theorem box36647_12_gram184_run : box36647_12_gram182_right.bind (run row36647Orientation.signs 33 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465a265a165216595646154615240515021) = box36647_12_gram184_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465a265a165216595646154615240515021 box36647_12_gram184_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465 box36647_12_gram184_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a742 box36647_12_gram184_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x721072a5a765716570657694708380726052 box36647_12_gram184_run24_eq (box36647_12_gram184_run32_eq))))

def box36647_12_gram184 : Tree 11 := .close 33 0x721072a5a76571657065769470838072605287427451712082a672a586a47083a74287428041502182a642a681a67495a465a265a165216595646154615240515021
private theorem box36647_12_gram184_checked : box36647_12_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram184_run (by decide +kernel)

def box36647_12_gram182 : Tree 11 := .split 9 0x215442a67254a45242a67495a465a2659564 5 6 (94175265809088) box36647_12_gram183 box36647_12_gram184
private theorem box36647_12_gram182_checked : box36647_12_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram178_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram182_run box36647_12_gram182_left_eq box36647_12_gram182_right_eq box36647_12_gram183_checked box36647_12_gram184_checked

def box36647_12_gram178 : Tree 11 := .split 1 0x8694 5 6 (87961694398547) box36647_12_gram179 box36647_12_gram182
private theorem box36647_12_gram178_checked : box36647_12_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram177_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram178_run box36647_12_gram178_left_eq box36647_12_gram178_right_eq box36647_12_gram179_checked box36647_12_gram182_checked

private def box36647_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram177_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_12_gram185_run0 : Option (Grid 11) := box36647_12_gram185_run0Rows.map Grid.ofRows
private theorem box36647_12_gram185_run0_eq : (box36647_12_gram177_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_12_gram185_run0 := by decide +kernel

private theorem box36647_12_gram185_run : box36647_12_gram177_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_12_gram185_run0 :=
  box36647_12_gram185_run0_eq

private def box36647_12_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram185_run0 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram185_left : Option (Grid 11) := box36647_12_gram185_leftRows.map Grid.ofRows
private theorem box36647_12_gram185_left_eq : splitChild? row36647Orientation.signs box36647_12_gram185_run0 0 0 5 6 (87961694398547) false = box36647_12_gram185_left := by decide +kernel

private def box36647_12_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram185_run0 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram185_right : Option (Grid 11) := box36647_12_gram185_rightRows.map Grid.ofRows
private theorem box36647_12_gram185_right_eq : splitChild? row36647Orientation.signs box36647_12_gram185_run0 0 0 5 6 (87961694398547) true = box36647_12_gram185_right := by decide +kernel

private def box36647_12_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram185_left.bind (run row36647Orientation.signs 8 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465a2654265a16521659564916461546152))).map Grid.toRows)
private def box36647_12_gram186_run0 : Option (Grid 11) := box36647_12_gram186_run0Rows.map Grid.ofRows
private theorem box36647_12_gram186_run0_eq : (box36647_12_gram185_left.bind (run row36647Orientation.signs 8 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465a2654265a16521659564916461546152)) = box36647_12_gram186_run0 := by decide +kernel

private def box36647_12_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram186_run0.bind (run row36647Orientation.signs 8 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465))).map Grid.toRows)
private def box36647_12_gram186_run8 : Option (Grid 11) := box36647_12_gram186_run8Rows.map Grid.ofRows
private theorem box36647_12_gram186_run8_eq : (box36647_12_gram186_run0.bind (run row36647Orientation.signs 8 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465)) = box36647_12_gram186_run8 := by decide +kernel

private def box36647_12_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram186_run8.bind (run row36647Orientation.signs 8 0x7021217071207210725471547054708374928742804182a681a67495))).map Grid.toRows)
private def box36647_12_gram186_run16 : Option (Grid 11) := box36647_12_gram186_run16Rows.map Grid.ofRows
private theorem box36647_12_gram186_run16_eq : (box36647_12_gram186_run8.bind (run row36647Orientation.signs 8 0x7021217071207210725471547054708374928742804182a681a67495)) = box36647_12_gram186_run16 := by decide +kernel

private def box36647_12_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram186_run16.bind (run row36647Orientation.signs 6 0x702121707120721072547154))).map Grid.toRows)
private def box36647_12_gram186_run24 : Option (Grid 11) := box36647_12_gram186_run24Rows.map Grid.ofRows
private theorem box36647_12_gram186_run24_eq : (box36647_12_gram186_run16.bind (run row36647Orientation.signs 6 0x702121707120721072547154)) = box36647_12_gram186_run24 := by decide +kernel

private theorem box36647_12_gram186_run : box36647_12_gram185_left.bind (run row36647Orientation.signs 30 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465a2654265a16521659564916461546152) = box36647_12_gram186_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465a2654265a16521659564916461546152 box36647_12_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465 box36647_12_gram186_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x7021217071207210725471547054708374928742804182a681a67495 box36647_12_gram186_run16_eq (box36647_12_gram186_run24_eq)))

def box36647_12_gram186 : Tree 11 := .close 30 0x7021217071207210725471547054708374928742804182a681a6749586a4925472544051954150217495a465a2654265a16521659564916461546152
private theorem box36647_12_gram186_checked : box36647_12_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram185_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram186_run (by decide +kernel)

private def box36647_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram185_right.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495a465a265a16581949564916461546152))).map Grid.toRows)
private def box36647_12_gram187_run0 : Option (Grid 11) := box36647_12_gram187_run0Rows.map Grid.ofRows
private theorem box36647_12_gram187_run0_eq : (box36647_12_gram185_right.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495a465a265a16581949564916461546152)) = box36647_12_gram187_run0 := by decide +kernel

private def box36647_12_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram187_run0.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495))).map Grid.toRows)
private def box36647_12_gram187_run8 : Option (Grid 11) := box36647_12_gram187_run8Rows.map Grid.ofRows
private theorem box36647_12_gram187_run8_eq : (box36647_12_gram187_run0.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495)) = box36647_12_gram187_run8 := by decide +kernel

private def box36647_12_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram187_run8.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051))).map Grid.toRows)
private def box36647_12_gram187_run16 : Option (Grid 11) := box36647_12_gram187_run16Rows.map Grid.ofRows
private theorem box36647_12_gram187_run16_eq : (box36647_12_gram187_run8.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051)) = box36647_12_gram187_run16 := by decide +kernel

private def box36647_12_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram187_run16.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a6))).map Grid.toRows)
private def box36647_12_gram187_run24 : Option (Grid 11) := box36647_12_gram187_run24Rows.map Grid.ofRows
private theorem box36647_12_gram187_run24_eq : (box36647_12_gram187_run16.bind (run row36647Orientation.signs 8 0x70547083807374928742704240518041502182a681a621a6)) = box36647_12_gram187_run24 := by decide +kernel

private def box36647_12_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram187_run24.bind (run row36647Orientation.signs 4 0x7054708380737492))).map Grid.toRows)
private def box36647_12_gram187_run32 : Option (Grid 11) := box36647_12_gram187_run32Rows.map Grid.ofRows
private theorem box36647_12_gram187_run32_eq : (box36647_12_gram187_run24.bind (run row36647Orientation.signs 4 0x7054708380737492)) = box36647_12_gram187_run32 := by decide +kernel

private theorem box36647_12_gram187_run : box36647_12_gram185_right.bind (run row36647Orientation.signs 36 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495a465a265a16581949564916461546152) = box36647_12_gram187_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495a465a265a16581949564916461546152 box36647_12_gram187_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495 box36647_12_gram187_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051 box36647_12_gram187_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x70547083807374928742704240518041502182a681a621a6 box36647_12_gram187_run24_eq (box36647_12_gram187_run32_eq))))

def box36647_12_gram187 : Tree 11 := .close 36 0x70547083807374928742704240518041502182a681a621a67495a265a16586a49254825472544051954185416541502142a681a621a67495a465a265a16581949564916461546152
private theorem box36647_12_gram187_checked : box36647_12_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram185_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram187_run (by decide +kernel)

def box36647_12_gram185 : Tree 11 := .split 2 0x91549564 5 6 (87961694398547) box36647_12_gram186 box36647_12_gram187
private theorem box36647_12_gram185_checked : box36647_12_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram177_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram185_run box36647_12_gram185_left_eq box36647_12_gram185_right_eq box36647_12_gram186_checked box36647_12_gram187_checked

def box36647_12_gram177 : Tree 11 := .split 4 0x425121a661949154 4 6 (-187378836967209) box36647_12_gram178 box36647_12_gram185
private theorem box36647_12_gram177_checked : box36647_12_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram176_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram177_run box36647_12_gram177_left_eq box36647_12_gram177_right_eq box36647_12_gram178_checked box36647_12_gram185_checked

private def box36647_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram176_right.bind (run row36647Orientation.signs 8 0x42a6a452425121a6a465426561949154))).map Grid.toRows)
private def box36647_12_gram188_run0 : Option (Grid 11) := box36647_12_gram188_run0Rows.map Grid.ofRows
private theorem box36647_12_gram188_run0_eq : (box36647_12_gram176_right.bind (run row36647Orientation.signs 8 0x42a6a452425121a6a465426561949154)) = box36647_12_gram188_run0 := by decide +kernel

private theorem box36647_12_gram188_run : box36647_12_gram176_right.bind (run row36647Orientation.signs 8 0x42a6a452425121a6a465426561949154) = box36647_12_gram188_run0 :=
  box36647_12_gram188_run0_eq

private def box36647_12_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram188_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram188_left : Option (Grid 11) := box36647_12_gram188_leftRows.map Grid.ofRows
private theorem box36647_12_gram188_left_eq : splitChild? row36647Orientation.signs box36647_12_gram188_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram188_left := by decide +kernel

private def box36647_12_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram188_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram188_right : Option (Grid 11) := box36647_12_gram188_rightRows.map Grid.ofRows
private theorem box36647_12_gram188_right_eq : splitChild? row36647Orientation.signs box36647_12_gram188_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram188_right := by decide +kernel

private def box36647_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram188_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram189_run0 : Option (Grid 11) := box36647_12_gram189_run0Rows.map Grid.ofRows
private theorem box36647_12_gram189_run0_eq : (box36647_12_gram188_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram189_run0 := by decide +kernel

private theorem box36647_12_gram189_run : box36647_12_gram188_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram189_run0 :=
  box36647_12_gram189_run0_eq

private def box36647_12_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram189_run0 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram189_left : Option (Grid 11) := box36647_12_gram189_leftRows.map Grid.ofRows
private theorem box36647_12_gram189_left_eq : splitChild? row36647Orientation.signs box36647_12_gram189_run0 0 0 5 6 (87961694398547) false = box36647_12_gram189_left := by decide +kernel

private def box36647_12_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram189_run0 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram189_right : Option (Grid 11) := box36647_12_gram189_rightRows.map Grid.ofRows
private theorem box36647_12_gram189_right_eq : splitChild? row36647Orientation.signs box36647_12_gram189_run0 0 0 5 6 (87961694398547) true = box36647_12_gram189_right := by decide +kernel

private def box36647_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram189_left.bind (run row36647Orientation.signs 8 0x502142a67495a465a2652165956461546152))).map Grid.toRows)
private def box36647_12_gram190_run0 : Option (Grid 11) := box36647_12_gram190_run0Rows.map Grid.ofRows
private theorem box36647_12_gram190_run0_eq : (box36647_12_gram189_left.bind (run row36647Orientation.signs 8 0x502142a67495a465a2652165956461546152)) = box36647_12_gram190_run0 := by decide +kernel

private def box36647_12_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram190_run0.bind (run row36647Orientation.signs 1 0x5021))).map Grid.toRows)
private def box36647_12_gram190_run8 : Option (Grid 11) := box36647_12_gram190_run8Rows.map Grid.ofRows
private theorem box36647_12_gram190_run8_eq : (box36647_12_gram190_run0.bind (run row36647Orientation.signs 1 0x5021)) = box36647_12_gram190_run8 := by decide +kernel

private theorem box36647_12_gram190_run : box36647_12_gram189_left.bind (run row36647Orientation.signs 9 0x502142a67495a465a2652165956461546152) = box36647_12_gram190_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x502142a67495a465a2652165956461546152 box36647_12_gram190_run0_eq (box36647_12_gram190_run8_eq)

private def box36647_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram190_run8 0 0 4 5 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram190_left : Option (Grid 11) := box36647_12_gram190_leftRows.map Grid.ofRows
private theorem box36647_12_gram190_left_eq : splitChild? row36647Orientation.signs box36647_12_gram190_run8 0 0 4 5 (69320980166923) false = box36647_12_gram190_left := by decide +kernel

private def box36647_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram190_run8 0 0 4 5 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram190_right : Option (Grid 11) := box36647_12_gram190_rightRows.map Grid.ofRows
private theorem box36647_12_gram190_right_eq : splitChild? row36647Orientation.signs box36647_12_gram190_run8 0 0 4 5 (69320980166923) true = box36647_12_gram190_right := by decide +kernel

private def box36647_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram190_left.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165216586a4956472546154504242514051))).map Grid.toRows)
private def box36647_12_gram191_run0 : Option (Grid 11) := box36647_12_gram191_run0Rows.map Grid.ofRows
private theorem box36647_12_gram191_run0_eq : (box36647_12_gram190_left.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165216586a4956472546154504242514051)) = box36647_12_gram191_run0 := by decide +kernel

private def box36647_12_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram191_run0.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165))).map Grid.toRows)
private def box36647_12_gram191_run8 : Option (Grid 11) := box36647_12_gram191_run8Rows.map Grid.ofRows
private theorem box36647_12_gram191_run8_eq : (box36647_12_gram191_run0.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165)) = box36647_12_gram191_run8 := by decide +kernel

private def box36647_12_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram191_run8.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a4925472547154215470547083605287424051))).map Grid.toRows)
private def box36647_12_gram191_run16 : Option (Grid 11) := box36647_12_gram191_run16Rows.map Grid.ofRows
private theorem box36647_12_gram191_run16_eq : (box36647_12_gram191_run8.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a4925472547154215470547083605287424051)) = box36647_12_gram191_run16 := by decide +kernel

private def box36647_12_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram191_run16.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a49254))).map Grid.toRows)
private def box36647_12_gram191_run24 : Option (Grid 11) := box36647_12_gram191_run24Rows.map Grid.ofRows
private theorem box36647_12_gram191_run24_eq : (box36647_12_gram191_run16.bind (run row36647Orientation.signs 8 0x60757065769470838073749280728742745170215021712082a686a49254)) = box36647_12_gram191_run24 := by decide +kernel

private def box36647_12_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram191_run24.bind (run row36647Orientation.signs 7 0x6075706576947083807374928072))).map Grid.toRows)
private def box36647_12_gram191_run32 : Option (Grid 11) := box36647_12_gram191_run32Rows.map Grid.ofRows
private theorem box36647_12_gram191_run32_eq : (box36647_12_gram191_run24.bind (run row36647Orientation.signs 7 0x6075706576947083807374928072)) = box36647_12_gram191_run32 := by decide +kernel

private theorem box36647_12_gram191_run : box36647_12_gram190_left.bind (run row36647Orientation.signs 39 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165216586a4956472546154504242514051) = box36647_12_gram191_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165216586a4956472546154504242514051 box36647_12_gram191_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165 box36647_12_gram191_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x60757065769470838073749280728742745170215021712082a686a4925472547154215470547083605287424051 box36647_12_gram191_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x60757065769470838073749280728742745170215021712082a686a49254 box36647_12_gram191_run24_eq (box36647_12_gram191_run32_eq))))

def box36647_12_gram191 : Tree 11 := .close 39 0x60757065769470838073749280728742745170215021712082a686a49254725471542154705470836052874240518041502182a642a681a67495a465a165216586a4956472546154504242514051
private theorem box36647_12_gram191_checked : box36647_12_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram190_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram191_run (by decide +kernel)

private def box36647_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram190_right.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a96495647654725491546154a45242514051))).map Grid.toRows)
private def box36647_12_gram192_run0 : Option (Grid 11) := box36647_12_gram192_run0Rows.map Grid.ofRows
private theorem box36647_12_gram192_run0_eq : (box36647_12_gram190_right.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a96495647654725491546154a45242514051)) = box36647_12_gram192_run0 := by decide +kernel

private def box36647_12_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run0.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a964))).map Grid.toRows)
private def box36647_12_gram192_run8 : Option (Grid 11) := box36647_12_gram192_run8Rows.map Grid.ofRows
private theorem box36647_12_gram192_run8_eq : (box36647_12_gram192_run0.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a964)) = box36647_12_gram192_run8 := by decide +kernel

private def box36647_12_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run8.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a6))).map Grid.toRows)
private def box36647_12_gram192_run16 : Option (Grid 11) := box36647_12_gram192_run16Rows.map Grid.ofRows
private theorem box36647_12_gram192_run16_eq : (box36647_12_gram192_run8.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a6)) = box36647_12_gram192_run16 := by decide +kernel

private def box36647_12_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run16.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452))).map Grid.toRows)
private def box36647_12_gram192_run24 : Option (Grid 11) := box36647_12_gram192_run24Rows.map Grid.ofRows
private theorem box36647_12_gram192_run24_eq : (box36647_12_gram192_run16.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452)) = box36647_12_gram192_run24 := by decide +kernel

private def box36647_12_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run24.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a4))).map Grid.toRows)
private def box36647_12_gram192_run32 : Option (Grid 11) := box36647_12_gram192_run32Rows.map Grid.ofRows
private theorem box36647_12_gram192_run32_eq : (box36647_12_gram192_run24.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a4)) = box36647_12_gram192_run32 := by decide +kernel

private def box36647_12_gram192_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run32.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a9617451))).map Grid.toRows)
private def box36647_12_gram192_run40 : Option (Grid 11) := box36647_12_gram192_run40Rows.map Grid.ofRows
private theorem box36647_12_gram192_run40_eq : (box36647_12_gram192_run32.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a9617451)) = box36647_12_gram192_run40 := by decide +kernel

private def box36647_12_gram192_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run40.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a0849864725471549054705470838073))).map Grid.toRows)
private def box36647_12_gram192_run48 : Option (Grid 11) := box36647_12_gram192_run48Rows.map Grid.ofRows
private theorem box36647_12_gram192_run48_eq : (box36647_12_gram192_run40.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765a0849864725471549054705470838073)) = box36647_12_gram192_run48 := by decide +kernel

private def box36647_12_gram192_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run48.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765))).map Grid.toRows)
private def box36647_12_gram192_run56 : Option (Grid 11) := box36647_12_gram192_run56Rows.map Grid.ofRows
private theorem box36647_12_gram192_run56_eq : (box36647_12_gram192_run48.bind (run row36647Orientation.signs 8 0x873087208210721082a981a980a990a8a098a075a765)) = box36647_12_gram192_run56 := by decide +kernel

private def box36647_12_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram192_run56.bind (run row36647Orientation.signs 3 0x873087208210))).map Grid.toRows)
private def box36647_12_gram192_run64 : Option (Grid 11) := box36647_12_gram192_run64Rows.map Grid.ofRows
private theorem box36647_12_gram192_run64_eq : (box36647_12_gram192_run56.bind (run row36647Orientation.signs 3 0x873087208210)) = box36647_12_gram192_run64 := by decide +kernel

private theorem box36647_12_gram192_run : box36647_12_gram190_right.bind (run row36647Orientation.signs 67 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a96495647654725491546154a45242514051) = box36647_12_gram192_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a96495647654725491546154a45242514051 box36647_12_gram192_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a964 box36647_12_gram192_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a6 box36647_12_gram192_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452 box36647_12_gram192_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a4 box36647_12_gram192_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a9617451 box36647_12_gram192_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x873087208210721082a981a980a990a8a098a075a765a0849864725471549054705470838073 box36647_12_gram192_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x873087208210721082a981a980a990a8a098a075a765 box36647_12_gram192_run56_eq (box36647_12_gram192_run64_eq))))))))

def box36647_12_gram192 : Tree 11 := .close 67 0x873087208210721082a981a980a990a8a098a075a765a08498647254715490547054708380737492907240728742a7917691a96174514051804170215021712081a942a686a49864925472549154715421547083a452a05287425042a96140518041502182a642a681a67495a465a165216586a4a96495647654725491546154a45242514051
private theorem box36647_12_gram192_checked : box36647_12_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram190_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram192_run (by decide +kernel)

def box36647_12_gram190 : Tree 11 := .split 9 0x502142a67495a465a2652165956461546152 4 5 (69320980166923) box36647_12_gram191 box36647_12_gram192
private theorem box36647_12_gram190_checked : box36647_12_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram190_run box36647_12_gram190_left_eq box36647_12_gram190_right_eq box36647_12_gram191_checked box36647_12_gram192_checked

private def box36647_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram189_right.bind (run row36647Orientation.signs 8 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a67495a465a265a1657165956461546152))).map Grid.toRows)
private def box36647_12_gram193_run0 : Option (Grid 11) := box36647_12_gram193_run0Rows.map Grid.ofRows
private theorem box36647_12_gram193_run0_eq : (box36647_12_gram189_right.bind (run row36647Orientation.signs 8 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a67495a465a265a1657165956461546152)) = box36647_12_gram193_run0 := by decide +kernel

private def box36647_12_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram193_run0.bind (run row36647Orientation.signs 8 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a6))).map Grid.toRows)
private def box36647_12_gram193_run8 : Option (Grid 11) := box36647_12_gram193_run8Rows.map Grid.ofRows
private theorem box36647_12_gram193_run8_eq : (box36647_12_gram193_run0.bind (run row36647Orientation.signs 8 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a6)) = box36647_12_gram193_run8 := by decide +kernel

private def box36647_12_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram193_run8.bind (run row36647Orientation.signs 7 0x42a686a42154a45282a642a672a5))).map Grid.toRows)
private def box36647_12_gram193_run16 : Option (Grid 11) := box36647_12_gram193_run16Rows.map Grid.ofRows
private theorem box36647_12_gram193_run16_eq : (box36647_12_gram193_run8.bind (run row36647Orientation.signs 7 0x42a686a42154a45282a642a672a5)) = box36647_12_gram193_run16 := by decide +kernel

private theorem box36647_12_gram193_run : box36647_12_gram189_right.bind (run row36647Orientation.signs 23 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a67495a465a265a1657165956461546152) = box36647_12_gram193_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a67495a465a265a1657165956461546152 box36647_12_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a6 box36647_12_gram193_run8_eq (box36647_12_gram193_run16_eq))

private def box36647_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram193_run16 0 0 4 5 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram193_left : Option (Grid 11) := box36647_12_gram193_leftRows.map Grid.ofRows
private theorem box36647_12_gram193_left_eq : splitChild? row36647Orientation.signs box36647_12_gram193_run16 0 0 4 5 (69320980166923) false = box36647_12_gram193_left := by decide +kernel

private def box36647_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram193_run16 0 0 4 5 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram193_right : Option (Grid 11) := box36647_12_gram193_rightRows.map Grid.ofRows
private theorem box36647_12_gram193_right_eq : splitChild? row36647Orientation.signs box36647_12_gram193_run16 0 0 4 5 (69320980166923) true = box36647_12_gram193_right := by decide +kernel

private def box36647_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram193_left.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a4986495648254915461542154a452425140515021))).map Grid.toRows)
private def box36647_12_gram194_run0 : Option (Grid 11) := box36647_12_gram194_run0Rows.map Grid.ofRows
private theorem box36647_12_gram194_run0_eq : (box36647_12_gram193_left.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a4986495648254915461542154a452425140515021)) = box36647_12_gram194_run0 := by decide +kernel

private def box36647_12_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram194_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a498649564))).map Grid.toRows)
private def box36647_12_gram194_run8 : Option (Grid 11) := box36647_12_gram194_run8Rows.map Grid.ofRows
private theorem box36647_12_gram194_run8_eq : (box36647_12_gram194_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a498649564)) = box36647_12_gram194_run8 := by decide +kernel

private def box36647_12_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram194_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a7428742704240518041502181a9))).map Grid.toRows)
private def box36647_12_gram194_run16 : Option (Grid 11) := box36647_12_gram194_run16Rows.map Grid.ofRows
private theorem box36647_12_gram194_run16_eq : (box36647_12_gram194_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a7428742704240518041502181a9)) = box36647_12_gram194_run16 := by decide +kernel

private def box36647_12_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram194_run16.bind (run row36647Orientation.signs 8 0x8742873282703270873072a5805470547083))).map Grid.toRows)
private def box36647_12_gram194_run24 : Option (Grid 11) := box36647_12_gram194_run24Rows.map Grid.ofRows
private theorem box36647_12_gram194_run24_eq : (box36647_12_gram194_run16.bind (run row36647Orientation.signs 8 0x8742873282703270873072a5805470547083)) = box36647_12_gram194_run24 := by decide +kernel

private def box36647_12_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram194_run24.bind (run row36647Orientation.signs 1 0x8742))).map Grid.toRows)
private def box36647_12_gram194_run32 : Option (Grid 11) := box36647_12_gram194_run32Rows.map Grid.ofRows
private theorem box36647_12_gram194_run32_eq : (box36647_12_gram194_run24.bind (run row36647Orientation.signs 1 0x8742)) = box36647_12_gram194_run32 := by decide +kernel

private theorem box36647_12_gram194_run : box36647_12_gram193_left.bind (run row36647Orientation.signs 33 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a4986495648254915461542154a452425140515021) = box36647_12_gram194_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a4986495648254915461542154a452425140515021 box36647_12_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a498649564 box36647_12_gram194_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x8742873282703270873072a58054705470838073a7428742704240518041502181a9 box36647_12_gram194_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x8742873282703270873072a5805470547083 box36647_12_gram194_run24_eq (box36647_12_gram194_run32_eq))))

def box36647_12_gram194 : Tree 11 := .close 33 0x8742873282703270873072a58054705470838073a7428742704240518041502181a985a682a642a67495a16586a4986495648254915461542154a452425140515021
private theorem box36647_12_gram194_checked : box36647_12_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram193_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram194_run (by decide +kernel)

private def box36647_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram193_right.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a498649564825491542154a452425140515021))).map Grid.toRows)
private def box36647_12_gram195_run0 : Option (Grid 11) := box36647_12_gram195_run0Rows.map Grid.ofRows
private theorem box36647_12_gram195_run0_eq : (box36647_12_gram193_right.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a498649564825491542154a452425140515021)) = box36647_12_gram195_run0 := by decide +kernel

private def box36647_12_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram195_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a49864))).map Grid.toRows)
private def box36647_12_gram195_run8 : Option (Grid 11) := box36647_12_gram195_run8Rows.map Grid.ofRows
private theorem box36647_12_gram195_run8_eq : (box36647_12_gram195_run0.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a49864)) = box36647_12_gram195_run8 := by decide +kernel

private def box36647_12_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram195_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a74287428542))).map Grid.toRows)
private def box36647_12_gram195_run16 : Option (Grid 11) := box36647_12_gram195_run16Rows.map Grid.ofRows
private theorem box36647_12_gram195_run16_eq : (box36647_12_gram195_run8.bind (run row36647Orientation.signs 8 0x8742873282703270873072a58054705470838073a74287428542)) = box36647_12_gram195_run16 := by decide +kernel

private def box36647_12_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram195_run16.bind (run row36647Orientation.signs 5 0x87428732827032708730))).map Grid.toRows)
private def box36647_12_gram195_run24 : Option (Grid 11) := box36647_12_gram195_run24Rows.map Grid.ofRows
private theorem box36647_12_gram195_run24_eq : (box36647_12_gram195_run16.bind (run row36647Orientation.signs 5 0x87428732827032708730)) = box36647_12_gram195_run24 := by decide +kernel

private theorem box36647_12_gram195_run : box36647_12_gram193_right.bind (run row36647Orientation.signs 29 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a498649564825491542154a452425140515021) = box36647_12_gram195_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a498649564825491542154a452425140515021 box36647_12_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a49864 box36647_12_gram195_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8742873282703270873072a58054705470838073a74287428542 box36647_12_gram195_run16_eq (box36647_12_gram195_run24_eq)))

def box36647_12_gram195 : Tree 11 := .close 29 0x8742873282703270873072a58054705470838073a74287428542704240518041502181a9749582a498649564825491542154a452425140515021
private theorem box36647_12_gram195_checked : box36647_12_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram193_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram195_run (by decide +kernel)

def box36647_12_gram193 : Tree 11 := .split 23 0x42a686a42154a45282a642a672a5a452a791a96142a691547154a45242a67495a465a265a1657165956461546152 4 5 (69320980166923) box36647_12_gram194 box36647_12_gram195
private theorem box36647_12_gram193_checked : box36647_12_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram193_run box36647_12_gram193_left_eq box36647_12_gram193_right_eq box36647_12_gram194_checked box36647_12_gram195_checked

def box36647_12_gram189 : Tree 11 := .split 1 0x8694 5 6 (87961694398547) box36647_12_gram190 box36647_12_gram193
private theorem box36647_12_gram189_checked : box36647_12_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram188_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram189_run box36647_12_gram189_left_eq box36647_12_gram189_right_eq box36647_12_gram190_checked box36647_12_gram193_checked

private def box36647_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram188_right.bind (run row36647Orientation.signs 6 0x546242515462654242a6a452))).map Grid.toRows)
private def box36647_12_gram196_run0 : Option (Grid 11) := box36647_12_gram196_run0Rows.map Grid.ofRows
private theorem box36647_12_gram196_run0_eq : (box36647_12_gram188_right.bind (run row36647Orientation.signs 6 0x546242515462654242a6a452)) = box36647_12_gram196_run0 := by decide +kernel

private theorem box36647_12_gram196_run : box36647_12_gram188_right.bind (run row36647Orientation.signs 6 0x546242515462654242a6a452) = box36647_12_gram196_run0 :=
  box36647_12_gram196_run0_eq

def box36647_12_gram196 : Tree 11 := .close 6 0x546242515462654242a6a452
private theorem box36647_12_gram196_checked : box36647_12_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram188_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram196_run (by decide +kernel)

def box36647_12_gram188 : Tree 11 := .split 8 0x42a6a452425121a6a465426561949154 4 6 (-187378836967209) box36647_12_gram189 box36647_12_gram196
private theorem box36647_12_gram188_checked : box36647_12_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram176_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram188_run box36647_12_gram188_left_eq box36647_12_gram188_right_eq box36647_12_gram189_checked box36647_12_gram196_checked

def box36647_12_gram176 : Tree 11 := .split 1 0xa265 4 5 (63107408756382) box36647_12_gram177 box36647_12_gram188
theorem box36647_12_gram176_checked : box36647_12_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram156_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram176_run box36647_12_gram176_left_eq box36647_12_gram176_right_eq box36647_12_gram177_checked box36647_12_gram188_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

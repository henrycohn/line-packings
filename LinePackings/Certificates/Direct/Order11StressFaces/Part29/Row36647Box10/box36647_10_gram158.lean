module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram158_run : box36647_10_gram124_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram124_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram124_right

private def box36647_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram124_right 0 0 5 6 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram158_left : Option (Grid 11) := box36647_10_gram158_leftRows.map Grid.ofRows
private theorem box36647_10_gram158_left_eq : splitChild? row36647Orientation.signs box36647_10_gram124_right 0 0 5 6 (73693011649733) false = box36647_10_gram158_left := by decide +kernel

private def box36647_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram124_right 0 0 5 6 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram158_right : Option (Grid 11) := box36647_10_gram158_rightRows.map Grid.ofRows
private theorem box36647_10_gram158_right_eq : splitChild? row36647Orientation.signs box36647_10_gram124_right 0 0 5 6 (73693011649733) true = box36647_10_gram158_right := by decide +kernel

private def box36647_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram158_left.bind (run row36647Orientation.signs 5 0x21a661949154a2659564))).map Grid.toRows)
private def box36647_10_gram159_run0 : Option (Grid 11) := box36647_10_gram159_run0Rows.map Grid.ofRows
private theorem box36647_10_gram159_run0_eq : (box36647_10_gram158_left.bind (run row36647Orientation.signs 5 0x21a661949154a2659564)) = box36647_10_gram159_run0 := by decide +kernel

private theorem box36647_10_gram159_run : box36647_10_gram158_left.bind (run row36647Orientation.signs 5 0x21a661949154a2659564) = box36647_10_gram159_run0 :=
  box36647_10_gram159_run0_eq

private def box36647_10_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram159_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram159_left : Option (Grid 11) := box36647_10_gram159_leftRows.map Grid.ofRows
private theorem box36647_10_gram159_left_eq : splitChild? row36647Orientation.signs box36647_10_gram159_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram159_left := by decide +kernel

private def box36647_10_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram159_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram159_right : Option (Grid 11) := box36647_10_gram159_rightRows.map Grid.ofRows
private theorem box36647_10_gram159_right_eq : splitChild? row36647Orientation.signs box36647_10_gram159_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram159_right := by decide +kernel

private def box36647_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram159_left.bind (run row36647Orientation.signs 8 0x2154425121a6426561949154615242a621a6a496a4658694619495646152))).map Grid.toRows)
private def box36647_10_gram160_run0 : Option (Grid 11) := box36647_10_gram160_run0Rows.map Grid.ofRows
private theorem box36647_10_gram160_run0_eq : (box36647_10_gram159_left.bind (run row36647Orientation.signs 8 0x2154425121a6426561949154615242a621a6a496a4658694619495646152)) = box36647_10_gram160_run0 := by decide +kernel

private def box36647_10_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram160_run0.bind (run row36647Orientation.signs 7 0x2154425121a64265619491546152))).map Grid.toRows)
private def box36647_10_gram160_run8 : Option (Grid 11) := box36647_10_gram160_run8Rows.map Grid.ofRows
private theorem box36647_10_gram160_run8_eq : (box36647_10_gram160_run0.bind (run row36647Orientation.signs 7 0x2154425121a64265619491546152)) = box36647_10_gram160_run8 := by decide +kernel

private theorem box36647_10_gram160_run : box36647_10_gram159_left.bind (run row36647Orientation.signs 15 0x2154425121a6426561949154615242a621a6a496a4658694619495646152) = box36647_10_gram160_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x2154425121a6426561949154615242a621a6a496a4658694619495646152 box36647_10_gram160_run0_eq (box36647_10_gram160_run8_eq)

private def box36647_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram160_run8 0 0 4 5 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram160_left : Option (Grid 11) := box36647_10_gram160_leftRows.map Grid.ofRows
private theorem box36647_10_gram160_left_eq : splitChild? row36647Orientation.signs box36647_10_gram160_run8 0 0 4 5 (86218335450390) false = box36647_10_gram160_left := by decide +kernel

private def box36647_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram160_run8 0 0 4 5 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram160_right : Option (Grid 11) := box36647_10_gram160_rightRows.map Grid.ofRows
private theorem box36647_10_gram160_right_eq : splitChild? row36647Orientation.signs box36647_10_gram160_run8 0 0 4 5 (86218335450390) true = box36647_10_gram160_right := by decide +kernel

private def box36647_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram160_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram161_run0 : Option (Grid 11) := box36647_10_gram161_run0Rows.map Grid.ofRows
private theorem box36647_10_gram161_run0_eq : (box36647_10_gram160_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram161_run0 := by decide +kernel

private theorem box36647_10_gram161_run : box36647_10_gram160_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_10_gram161_run0 :=
  box36647_10_gram161_run0_eq

private def box36647_10_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram161_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram161_left : Option (Grid 11) := box36647_10_gram161_leftRows.map Grid.ofRows
private theorem box36647_10_gram161_left_eq : splitChild? row36647Orientation.signs box36647_10_gram161_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram161_left := by decide +kernel

private def box36647_10_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram161_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram161_right : Option (Grid 11) := box36647_10_gram161_rightRows.map Grid.ofRows
private theorem box36647_10_gram161_right_eq : splitChild? row36647Orientation.signs box36647_10_gram161_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram161_right := by decide +kernel

private def box36647_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram161_left.bind (run row36647Orientation.signs 7 0x9041915440515021216586946154))).map Grid.toRows)
private def box36647_10_gram162_run0 : Option (Grid 11) := box36647_10_gram162_run0Rows.map Grid.ofRows
private theorem box36647_10_gram162_run0_eq : (box36647_10_gram161_left.bind (run row36647Orientation.signs 7 0x9041915440515021216586946154)) = box36647_10_gram162_run0 := by decide +kernel

private theorem box36647_10_gram162_run : box36647_10_gram161_left.bind (run row36647Orientation.signs 7 0x9041915440515021216586946154) = box36647_10_gram162_run0 :=
  box36647_10_gram162_run0_eq

private def box36647_10_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram162_run0 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram162_left : Option (Grid 11) := box36647_10_gram162_leftRows.map Grid.ofRows
private theorem box36647_10_gram162_left_eq : splitChild? row36647Orientation.signs box36647_10_gram162_run0 0 0 5 6 (61167687849076) false = box36647_10_gram162_left := by decide +kernel

private def box36647_10_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram162_run0 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram162_right : Option (Grid 11) := box36647_10_gram162_rightRows.map Grid.ofRows
private theorem box36647_10_gram162_right_eq : splitChild? row36647Orientation.signs box36647_10_gram162_run0 0 0 5 6 (61167687849076) true = box36647_10_gram162_right := by decide +kernel

private def box36647_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram162_left.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a0626052504240515021a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_10_gram163_run0 : Option (Grid 11) := box36647_10_gram163_run0Rows.map Grid.ofRows
private theorem box36647_10_gram163_run0_eq : (box36647_10_gram162_left.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a0626052504240515021a465a2654265a165216595646154)) = box36647_10_gram163_run0 := by decide +kernel

private def box36647_10_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram163_run0.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a062605250424051))).map Grid.toRows)
private def box36647_10_gram163_run8 : Option (Grid 11) := box36647_10_gram163_run8Rows.map Grid.ofRows
private theorem box36647_10_gram163_run8_eq : (box36647_10_gram163_run0.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a062605250424051)) = box36647_10_gram163_run8 := by decide +kernel

private def box36647_10_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram163_run8.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742702182a980a9986472547154749290a1))).map Grid.toRows)
private def box36647_10_gram163_run16 : Option (Grid 11) := box36647_10_gram163_run16Rows.map Grid.ofRows
private theorem box36647_10_gram163_run16_eq : (box36647_10_gram163_run8.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742702182a980a9986472547154749290a1)) = box36647_10_gram163_run16 := by decide +kernel

private def box36647_10_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram163_run16.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742))).map Grid.toRows)
private def box36647_10_gram163_run24 : Option (Grid 11) := box36647_10_gram163_run24Rows.map Grid.ofRows
private theorem box36647_10_gram163_run24_eq : (box36647_10_gram163_run16.bind (run row36647Orientation.signs 8 0x207172512170712072107154708374928742)) = box36647_10_gram163_run24 := by decide +kernel

private def box36647_10_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram163_run24.bind (run row36647Orientation.signs 1 0x2071))).map Grid.toRows)
private def box36647_10_gram163_run32 : Option (Grid 11) := box36647_10_gram163_run32Rows.map Grid.ofRows
private theorem box36647_10_gram163_run32_eq : (box36647_10_gram163_run24.bind (run row36647Orientation.signs 1 0x2071)) = box36647_10_gram163_run32 := by decide +kernel

private theorem box36647_10_gram163_run : box36647_10_gram162_left.bind (run row36647Orientation.signs 33 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a0626052504240515021a465a2654265a165216595646154) = box36647_10_gram163_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a0626052504240515021a465a2654265a165216595646154 box36647_10_gram163_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a062605250424051 box36647_10_gram163_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x207172512170712072107154708374928742702182a980a9986472547154749290a1 box36647_10_gram163_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x207172512170712072107154708374928742 box36647_10_gram163_run24_eq (box36647_10_gram163_run32_eq))))

def box36647_10_gram163 : Tree 11 := .close 33 0x207172512170712072107154708374928742702182a980a9986472547154749290a186a4a96492549154a0626052504240515021a465a2654265a165216595646154
private theorem box36647_10_gram163_checked : box36647_10_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram162_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram163_run (by decide +kernel)

private def box36647_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram162_right.bind (run row36647Orientation.signs 8 0x98647254749282a686a4a9649254502142a67495a465a2652165956461546152))).map Grid.toRows)
private def box36647_10_gram164_run0 : Option (Grid 11) := box36647_10_gram164_run0Rows.map Grid.ofRows
private theorem box36647_10_gram164_run0_eq : (box36647_10_gram162_right.bind (run row36647Orientation.signs 8 0x98647254749282a686a4a9649254502142a67495a465a2652165956461546152)) = box36647_10_gram164_run0 := by decide +kernel

private def box36647_10_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram164_run0.bind (run row36647Orientation.signs 8 0x98647254749282a686a4a96492545021))).map Grid.toRows)
private def box36647_10_gram164_run8 : Option (Grid 11) := box36647_10_gram164_run8Rows.map Grid.ofRows
private theorem box36647_10_gram164_run8_eq : (box36647_10_gram164_run0.bind (run row36647Orientation.signs 8 0x98647254749282a686a4a96492545021)) = box36647_10_gram164_run8 := by decide +kernel

private theorem box36647_10_gram164_run : box36647_10_gram162_right.bind (run row36647Orientation.signs 16 0x98647254749282a686a4a9649254502142a67495a465a2652165956461546152) = box36647_10_gram164_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x98647254749282a686a4a9649254502142a67495a465a2652165956461546152 box36647_10_gram164_run0_eq (box36647_10_gram164_run8_eq)

private def box36647_10_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram164_run8 0 0 4 5 (79955673550061) false).map Grid.toRows)
private def box36647_10_gram164_left : Option (Grid 11) := box36647_10_gram164_leftRows.map Grid.ofRows
private theorem box36647_10_gram164_left_eq : splitChild? row36647Orientation.signs box36647_10_gram164_run8 0 0 4 5 (79955673550061) false = box36647_10_gram164_left := by decide +kernel

private def box36647_10_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram164_run8 0 0 4 5 (79955673550061) true).map Grid.toRows)
private def box36647_10_gram164_right : Option (Grid 11) := box36647_10_gram164_rightRows.map Grid.ofRows
private theorem box36647_10_gram164_right_eq : splitChild? row36647Orientation.signs box36647_10_gram164_run8 0 0 4 5 (79955673550061) true = box36647_10_gram164_right := by decide +kernel

private def box36647_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram164_left.bind (run row36647Orientation.signs 8 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a1652165956492547254915461547492a052504242514051))).map Grid.toRows)
private def box36647_10_gram165_run0 : Option (Grid 11) := box36647_10_gram165_run0Rows.map Grid.ofRows
private theorem box36647_10_gram165_run0_eq : (box36647_10_gram164_left.bind (run row36647Orientation.signs 8 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a1652165956492547254915461547492a052504242514051)) = box36647_10_gram165_run0 := by decide +kernel

private def box36647_10_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram165_run0.bind (run row36647Orientation.signs 8 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a165216595649254))).map Grid.toRows)
private def box36647_10_gram165_run8 : Option (Grid 11) := box36647_10_gram165_run8Rows.map Grid.ofRows
private theorem box36647_10_gram165_run8_eq : (box36647_10_gram165_run0.bind (run row36647Orientation.signs 8 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a165216595649254)) = box36647_10_gram165_run8 := by decide +kernel

private def box36647_10_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram165_run8.bind (run row36647Orientation.signs 8 0x942090a840a892548073a062605287427042504290a140518041502182a9))).map Grid.toRows)
private def box36647_10_gram165_run16 : Option (Grid 11) := box36647_10_gram165_run16Rows.map Grid.ofRows
private theorem box36647_10_gram165_run16_eq : (box36647_10_gram165_run8.bind (run row36647Orientation.signs 8 0x942090a840a892548073a062605287427042504290a140518041502182a9)) = box36647_10_gram165_run16 := by decide +kernel

private def box36647_10_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram165_run16.bind (run row36647Orientation.signs 7 0x942090a840a892548073a0626052))).map Grid.toRows)
private def box36647_10_gram165_run24 : Option (Grid 11) := box36647_10_gram165_run24Rows.map Grid.ofRows
private theorem box36647_10_gram165_run24_eq : (box36647_10_gram165_run16.bind (run row36647Orientation.signs 7 0x942090a840a892548073a0626052)) = box36647_10_gram165_run24 := by decide +kernel

private theorem box36647_10_gram165_run : box36647_10_gram164_left.bind (run row36647Orientation.signs 31 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a1652165956492547254915461547492a052504242514051) = box36647_10_gram165_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a1652165956492547254915461547492a052504242514051 box36647_10_gram165_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a165216595649254 box36647_10_gram165_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x942090a840a892548073a062605287427042504290a140518041502182a9 box36647_10_gram165_run16_eq (box36647_10_gram165_run24_eq)))

def box36647_10_gram165 : Tree 11 := .close 31 0x942090a840a892548073a062605287427042504290a140518041502182a981a67495a4654265a1652165956492547254915461547492a052504242514051
private theorem box36647_10_gram165_checked : box36647_10_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram164_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram165_run (by decide +kernel)

private def box36647_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram164_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a0528742704250424051804181a67495a465426595647254504242514051))).map Grid.toRows)
private def box36647_10_gram166_run0 : Option (Grid 11) := box36647_10_gram166_run0Rows.map Grid.ofRows
private theorem box36647_10_gram166_run0_eq : (box36647_10_gram164_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a0528742704250424051804181a67495a465426595647254504242514051)) = box36647_10_gram166_run0 := by decide +kernel

private def box36647_10_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram166_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a0528742704250424051804181a6))).map Grid.toRows)
private def box36647_10_gram166_run8 : Option (Grid 11) := box36647_10_gram166_run8Rows.map Grid.ofRows
private theorem box36647_10_gram166_run8_eq : (box36647_10_gram166_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a0528742704250424051804181a6)) = box36647_10_gram166_run8 := by decide +kernel

private def box36647_10_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram166_run8.bind (run row36647Orientation.signs 3 0x40a880a4a084))).map Grid.toRows)
private def box36647_10_gram166_run16 : Option (Grid 11) := box36647_10_gram166_run16Rows.map Grid.ofRows
private theorem box36647_10_gram166_run16_eq : (box36647_10_gram166_run8.bind (run row36647Orientation.signs 3 0x40a880a4a084)) = box36647_10_gram166_run16 := by decide +kernel

private theorem box36647_10_gram166_run : box36647_10_gram164_right.bind (run row36647Orientation.signs 19 0x40a880a4a0848073a0528742704250424051804181a67495a465426595647254504242514051) = box36647_10_gram166_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a880a4a0848073a0528742704250424051804181a67495a465426595647254504242514051 box36647_10_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a880a4a0848073a0528742704250424051804181a6 box36647_10_gram166_run8_eq (box36647_10_gram166_run16_eq))

def box36647_10_gram166 : Tree 11 := .close 19 0x40a880a4a0848073a0528742704250424051804181a67495a465426595647254504242514051
private theorem box36647_10_gram166_checked : box36647_10_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram164_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram166_run (by decide +kernel)

def box36647_10_gram164 : Tree 11 := .split 16 0x98647254749282a686a4a9649254502142a67495a465a2652165956461546152 4 5 (79955673550061) box36647_10_gram165 box36647_10_gram166
private theorem box36647_10_gram164_checked : box36647_10_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram162_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram164_run box36647_10_gram164_left_eq box36647_10_gram164_right_eq box36647_10_gram165_checked box36647_10_gram166_checked

def box36647_10_gram162 : Tree 11 := .split 7 0x9041915440515021216586946154 5 6 (61167687849076) box36647_10_gram163 box36647_10_gram164
private theorem box36647_10_gram162_checked : box36647_10_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram161_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram162_run box36647_10_gram162_left_eq box36647_10_gram162_right_eq box36647_10_gram163_checked box36647_10_gram164_checked

private def box36647_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram161_right.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a05265425042405150214265216595646154))).map Grid.toRows)
private def box36647_10_gram167_run0 : Option (Grid 11) := box36647_10_gram167_run0Rows.map Grid.ofRows
private theorem box36647_10_gram167_run0_eq : (box36647_10_gram161_right.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a05265425042405150214265216595646154)) = box36647_10_gram167_run0 := by decide +kernel

private def box36647_10_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run0.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a052))).map Grid.toRows)
private def box36647_10_gram167_run8 : Option (Grid 11) := box36647_10_gram167_run8Rows.map Grid.ofRows
private theorem box36647_10_gram167_run8_eq : (box36647_10_gram167_run0.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a052)) = box36647_10_gram167_run8 := by decide +kernel

private def box36647_10_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run8.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a964))).map Grid.toRows)
private def box36647_10_gram167_run16 : Option (Grid 11) := box36647_10_gram167_run16Rows.map Grid.ofRows
private theorem box36647_10_gram167_run16_eq : (box36647_10_gram167_run8.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a964)) = box36647_10_gram167_run16 := by decide +kernel

private def box36647_10_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run16.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a190514051))).map Grid.toRows)
private def box36647_10_gram167_run24 : Option (Grid 11) := box36647_10_gram167_run24Rows.map Grid.ofRows
private theorem box36647_10_gram167_run24_eq : (box36647_10_gram167_run16.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a190514051)) = box36647_10_gram167_run24 := by decide +kernel

private def box36647_10_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run24.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462))).map Grid.toRows)
private def box36647_10_gram167_run32 : Option (Grid 11) := box36647_10_gram167_run32Rows.map Grid.ofRows
private theorem box36647_10_gram167_run32_eq : (box36647_10_gram167_run24.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462)) = box36647_10_gram167_run32 := by decide +kernel

private def box36647_10_gram167_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run32.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4))).map Grid.toRows)
private def box36647_10_gram167_run40 : Option (Grid 11) := box36647_10_gram167_run40Rows.map Grid.ofRows
private theorem box36647_10_gram167_run40_eq : (box36647_10_gram167_run32.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4)) = box36647_10_gram167_run40 := by decide +kernel

private def box36647_10_gram167_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run40.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a9))).map Grid.toRows)
private def box36647_10_gram167_run48 : Option (Grid 11) := box36647_10_gram167_run48Rows.map Grid.ofRows
private theorem box36647_10_gram167_run48_eq : (box36647_10_gram167_run40.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a9)) = box36647_10_gram167_run48 := by decide +kernel

private def box36647_10_gram167_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run48.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964))).map Grid.toRows)
private def box36647_10_gram167_run56 : Option (Grid 11) := box36647_10_gram167_run56Rows.map Grid.ofRows
private theorem box36647_10_gram167_run56_eq : (box36647_10_gram167_run48.bind (run row36647Orientation.signs 8 0x40737043749243927092409243829082937290729842904240515021327082a9a964)) = box36647_10_gram167_run56 := by decide +kernel

private def box36647_10_gram167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run56.bind (run row36647Orientation.signs 8 0x407370437492439270924092438290829372))).map Grid.toRows)
private def box36647_10_gram167_run64 : Option (Grid 11) := box36647_10_gram167_run64Rows.map Grid.ofRows
private theorem box36647_10_gram167_run64_eq : (box36647_10_gram167_run56.bind (run row36647Orientation.signs 8 0x407370437492439270924092438290829372)) = box36647_10_gram167_run64 := by decide +kernel

private def box36647_10_gram167_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram167_run64.bind (run row36647Orientation.signs 1 0x4073))).map Grid.toRows)
private def box36647_10_gram167_run72 : Option (Grid 11) := box36647_10_gram167_run72Rows.map Grid.ofRows
private theorem box36647_10_gram167_run72_eq : (box36647_10_gram167_run64.bind (run row36647Orientation.signs 1 0x4073)) = box36647_10_gram167_run72 := by decide +kernel

private theorem box36647_10_gram167_run : box36647_10_gram161_right.bind (run row36647Orientation.signs 73 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a05265425042405150214265216595646154) = box36647_10_gram167_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a05265425042405150214265216595646154 box36647_10_gram167_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a052 box36647_10_gram167_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a964 box36647_10_gram167_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a190514051 box36647_10_gram167_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462 box36647_10_gram167_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4 box36647_10_gram167_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a9 box36647_10_gram167_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x40737043749243927092409243829082937290729842904240515021327082a9a964 box36647_10_gram167_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x407370437492439270924092438290829372 box36647_10_gram167_run64_eq (box36647_10_gram167_run72_eq)))))))))

def box36647_10_gram167 : Tree 11 := .close 73 0x40737043749243927092409243829082937290729842904240515021327082a9a964986492649254725470838073874282a980a943a882a6a465a2654265216586a4a964986492547254905470547492a462a062a05260526542504290a1905140515021a465a2654265a165216586a4a9649564925491546154a462a4526152a05265425042405150214265216595646154
private theorem box36647_10_gram167_checked : box36647_10_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram161_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram167_run (by decide +kernel)

def box36647_10_gram161 : Tree 11 := .split 1 0x4251 4 6 (-186420925855644) box36647_10_gram162 box36647_10_gram167
private theorem box36647_10_gram161_checked : box36647_10_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram160_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram161_run box36647_10_gram161_left_eq box36647_10_gram161_right_eq box36647_10_gram162_checked box36647_10_gram167_checked

private def box36647_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram160_right.bind (run row36647Orientation.signs 5 0x90419154405150424251))).map Grid.toRows)
private def box36647_10_gram168_run0 : Option (Grid 11) := box36647_10_gram168_run0Rows.map Grid.ofRows
private theorem box36647_10_gram168_run0_eq : (box36647_10_gram160_right.bind (run row36647Orientation.signs 5 0x90419154405150424251)) = box36647_10_gram168_run0 := by decide +kernel

private theorem box36647_10_gram168_run : box36647_10_gram160_right.bind (run row36647Orientation.signs 5 0x90419154405150424251) = box36647_10_gram168_run0 :=
  box36647_10_gram168_run0_eq

private def box36647_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram168_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram168_left : Option (Grid 11) := box36647_10_gram168_leftRows.map Grid.ofRows
private theorem box36647_10_gram168_left_eq : splitChild? row36647Orientation.signs box36647_10_gram168_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram168_left := by decide +kernel

private def box36647_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram168_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram168_right : Option (Grid 11) := box36647_10_gram168_rightRows.map Grid.ofRows
private theorem box36647_10_gram168_right_eq : splitChild? row36647Orientation.signs box36647_10_gram168_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram168_right := by decide +kernel

private def box36647_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram168_left.bind (run row36647Orientation.signs 5 0xa9647495a46586949564))).map Grid.toRows)
private def box36647_10_gram169_run0 : Option (Grid 11) := box36647_10_gram169_run0Rows.map Grid.ofRows
private theorem box36647_10_gram169_run0_eq : (box36647_10_gram168_left.bind (run row36647Orientation.signs 5 0xa9647495a46586949564)) = box36647_10_gram169_run0 := by decide +kernel

private theorem box36647_10_gram169_run : box36647_10_gram168_left.bind (run row36647Orientation.signs 5 0xa9647495a46586949564) = box36647_10_gram169_run0 :=
  box36647_10_gram169_run0_eq

private def box36647_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram169_run0 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram169_left : Option (Grid 11) := box36647_10_gram169_leftRows.map Grid.ofRows
private theorem box36647_10_gram169_left_eq : splitChild? row36647Orientation.signs box36647_10_gram169_run0 0 0 5 6 (61167687849076) false = box36647_10_gram169_left := by decide +kernel

private def box36647_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram169_run0 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram169_right : Option (Grid 11) := box36647_10_gram169_rightRows.map Grid.ofRows
private theorem box36647_10_gram169_right_eq : splitChild? row36647Orientation.signs box36647_10_gram169_run0 0 0 5 6 (61167687849076) true = box36647_10_gram169_right := by decide +kernel

private def box36647_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram169_left.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_10_gram170_run0 : Option (Grid 11) := box36647_10_gram170_run0Rows.map Grid.ofRows
private theorem box36647_10_gram170_run0_eq : (box36647_10_gram169_left.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021a465a2654265a1652165956461546152)) = box36647_10_gram170_run0 := by decide +kernel

private def box36647_10_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram170_run0.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021))).map Grid.toRows)
private def box36647_10_gram170_run8 : Option (Grid 11) := box36647_10_gram170_run8Rows.map Grid.ofRows
private theorem box36647_10_gram170_run8_eq : (box36647_10_gram170_run0.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021)) = box36647_10_gram170_run8 := by decide +kernel

private def box36647_10_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram170_run8.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a6))).map Grid.toRows)
private def box36647_10_gram170_run16 : Option (Grid 11) := box36647_10_gram170_run16Rows.map Grid.ofRows
private theorem box36647_10_gram170_run16_eq : (box36647_10_gram170_run8.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a6)) = box36647_10_gram170_run16 := by decide +kernel

private def box36647_10_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram170_run16.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a0847083807387427042))).map Grid.toRows)
private def box36647_10_gram170_run24 : Option (Grid 11) := box36647_10_gram170_run24Rows.map Grid.ofRows
private theorem box36647_10_gram170_run24_eq : (box36647_10_gram170_run16.bind (run row36647Orientation.signs 8 0x217071207210716570657694725470837451712080a9a0847083807387427042)) = box36647_10_gram170_run24 := by decide +kernel

private def box36647_10_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram170_run24.bind (run row36647Orientation.signs 8 0x21707120721071657065769472547083))).map Grid.toRows)
private def box36647_10_gram170_run32 : Option (Grid 11) := box36647_10_gram170_run32Rows.map Grid.ofRows
private theorem box36647_10_gram170_run32_eq : (box36647_10_gram170_run24.bind (run row36647Orientation.signs 8 0x21707120721071657065769472547083)) = box36647_10_gram170_run32 := by decide +kernel

private theorem box36647_10_gram170_run : box36647_10_gram169_left.bind (run row36647Orientation.signs 40 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021a465a2654265a1652165956461546152) = box36647_10_gram170_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021a465a2654265a1652165956461546152 box36647_10_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021 box36647_10_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a6 box36647_10_gram170_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x217071207210716570657694725470837451712080a9a0847083807387427042 box36647_10_gram170_run24_eq (box36647_10_gram170_run32_eq))))

def box36647_10_gram170 : Tree 11 := .close 40 0x217071207210716570657694725470837451712080a9a084708380738742704282a980a99864749290a1405192a682a686a4a9649154a0626052504240515021a465a2654265a1652165956461546152
private theorem box36647_10_gram170_checked : box36647_10_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram169_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram170_run (by decide +kernel)

private def box36647_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram169_right.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_10_gram171_run0 : Option (Grid 11) := box36647_10_gram171_run0Rows.map Grid.ofRows
private theorem box36647_10_gram171_run0_eq : (box36647_10_gram169_right.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6a465a2654265a1652165956461546152)) = box36647_10_gram171_run0 := by decide +kernel

private def box36647_10_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram171_run0.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6))).map Grid.toRows)
private def box36647_10_gram171_run8 : Option (Grid 11) := box36647_10_gram171_run8Rows.map Grid.ofRows
private theorem box36647_10_gram171_run8_eq : (box36647_10_gram171_run0.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6)) = box36647_10_gram171_run8 := by decide +kernel

private def box36647_10_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram171_run8.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a476549154))).map Grid.toRows)
private def box36647_10_gram171_run16 : Option (Grid 11) := box36647_10_gram171_run16Rows.map Grid.ofRows
private theorem box36647_10_gram171_run16_eq : (box36647_10_gram171_run8.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a476549154)) = box36647_10_gram171_run16 := by decide +kernel

private def box36647_10_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram171_run16.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1))).map Grid.toRows)
private def box36647_10_gram171_run24 : Option (Grid 11) := box36647_10_gram171_run24Rows.map Grid.ofRows
private theorem box36647_10_gram171_run24_eq : (box36647_10_gram171_run16.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1)) = box36647_10_gram171_run24 := by decide +kernel

private def box36647_10_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram171_run24.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a084708380738742704274928041))).map Grid.toRows)
private def box36647_10_gram171_run32 : Option (Grid 11) := box36647_10_gram171_run32Rows.map Grid.ofRows
private theorem box36647_10_gram171_run32_eq : (box36647_10_gram171_run24.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a084708380738742704274928041)) = box36647_10_gram171_run32 := by decide +kernel

private def box36647_10_gram171_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram171_run32.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a176918210))).map Grid.toRows)
private def box36647_10_gram171_run40 : Option (Grid 11) := box36647_10_gram171_run40Rows.map Grid.ofRows
private theorem box36647_10_gram171_run40_eq : (box36647_10_gram171_run32.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a176918210)) = box36647_10_gram171_run40 := by decide +kernel

private def box36647_10_gram171_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram171_run40.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084))).map Grid.toRows)
private def box36647_10_gram171_run48 : Option (Grid 11) := box36647_10_gram171_run48Rows.map Grid.ofRows
private theorem box36647_10_gram171_run48_eq : (box36647_10_gram171_run40.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084)) = box36647_10_gram171_run48 := by decide +kernel

private def box36647_10_gram171_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram171_run48.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732))).map Grid.toRows)
private def box36647_10_gram171_run56 : Option (Grid 11) := box36647_10_gram171_run56Rows.map Grid.ofRows
private theorem box36647_10_gram171_run56_eq : (box36647_10_gram171_run48.bind (run row36647Orientation.signs 8 0x40737482438270824372807240728732)) = box36647_10_gram171_run56 := by decide +kernel

private theorem box36647_10_gram171_run : box36647_10_gram169_right.bind (run row36647Orientation.signs 64 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6a465a2654265a1652165956461546152) = box36647_10_gram171_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6a465a2654265a1652165956461546152 box36647_10_gram171_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6 box36647_10_gram171_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a476549154 box36647_10_gram171_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1 box36647_10_gram171_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a084708380738742704274928041 box36647_10_gram171_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a176918210 box36647_10_gram171_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x40737482438270824372807240728732827032708730821080a970a5a765a084 box36647_10_gram171_run48_eq (box36647_10_gram171_run56_eq)))))))

def box36647_10_gram171 : Tree 11 := .close 64 0x40737482438270824372807240728732827032708730821080a970a5a765a084708380739072a062874260a17691821080a9a08470838073874270427492804182a981a992a672a5a7657165986490a1a7917691a961405182a686a47654915471547492a062605250424051502192a6a465a2654265a1652165956461546152
private theorem box36647_10_gram171_checked : box36647_10_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram169_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram171_run (by decide +kernel)

def box36647_10_gram169 : Tree 11 := .split 5 0xa9647495a46586949564 5 6 (61167687849076) box36647_10_gram170 box36647_10_gram171
private theorem box36647_10_gram169_checked : box36647_10_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram168_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram169_run box36647_10_gram169_left_eq box36647_10_gram169_right_eq box36647_10_gram170_checked box36647_10_gram171_checked

private def box36647_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram168_right.bind (run row36647Orientation.signs 2 0x54624265))).map Grid.toRows)
private def box36647_10_gram172_run0 : Option (Grid 11) := box36647_10_gram172_run0Rows.map Grid.ofRows
private theorem box36647_10_gram172_run0_eq : (box36647_10_gram168_right.bind (run row36647Orientation.signs 2 0x54624265)) = box36647_10_gram172_run0 := by decide +kernel

private theorem box36647_10_gram172_run : box36647_10_gram168_right.bind (run row36647Orientation.signs 2 0x54624265) = box36647_10_gram172_run0 :=
  box36647_10_gram172_run0_eq

def box36647_10_gram172 : Tree 11 := .close 2 0x54624265
private theorem box36647_10_gram172_checked : box36647_10_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram168_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram172_run (by decide +kernel)

def box36647_10_gram168 : Tree 11 := .split 5 0x90419154405150424251 4 6 (-186420925855644) box36647_10_gram169 box36647_10_gram172
private theorem box36647_10_gram168_checked : box36647_10_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram160_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram168_run box36647_10_gram168_left_eq box36647_10_gram168_right_eq box36647_10_gram169_checked box36647_10_gram172_checked

def box36647_10_gram160 : Tree 11 := .split 15 0x2154425121a6426561949154615242a621a6a496a4658694619495646152 4 5 (86218335450390) box36647_10_gram161 box36647_10_gram168
private theorem box36647_10_gram160_checked : box36647_10_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram159_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram160_run box36647_10_gram160_left_eq box36647_10_gram160_right_eq box36647_10_gram161_checked box36647_10_gram168_checked

private def box36647_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram159_right.bind (run row36647Orientation.signs 7 0x5462425121a64265615442a66194))).map Grid.toRows)
private def box36647_10_gram173_run0 : Option (Grid 11) := box36647_10_gram173_run0Rows.map Grid.ofRows
private theorem box36647_10_gram173_run0_eq : (box36647_10_gram159_right.bind (run row36647Orientation.signs 7 0x5462425121a64265615442a66194)) = box36647_10_gram173_run0 := by decide +kernel

private theorem box36647_10_gram173_run : box36647_10_gram159_right.bind (run row36647Orientation.signs 7 0x5462425121a64265615442a66194) = box36647_10_gram173_run0 :=
  box36647_10_gram173_run0_eq

def box36647_10_gram173 : Tree 11 := .close 7 0x5462425121a64265615442a66194
private theorem box36647_10_gram173_checked : box36647_10_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram159_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram173_run (by decide +kernel)

def box36647_10_gram159 : Tree 11 := .split 5 0x21a661949154a2659564 4 6 (-173895602054987) box36647_10_gram160 box36647_10_gram173
private theorem box36647_10_gram159_checked : box36647_10_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram158_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram159_run box36647_10_gram159_left_eq box36647_10_gram159_right_eq box36647_10_gram160_checked box36647_10_gram173_checked

private def box36647_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram158_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_10_gram174_run0 : Option (Grid 11) := box36647_10_gram174_run0Rows.map Grid.ofRows
private theorem box36647_10_gram174_run0_eq : (box36647_10_gram158_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_10_gram174_run0 := by decide +kernel

private theorem box36647_10_gram174_run : box36647_10_gram158_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_10_gram174_run0 :=
  box36647_10_gram174_run0_eq

private def box36647_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram174_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram174_left : Option (Grid 11) := box36647_10_gram174_leftRows.map Grid.ofRows
private theorem box36647_10_gram174_left_eq : splitChild? row36647Orientation.signs box36647_10_gram174_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram174_left := by decide +kernel

private def box36647_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram174_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram174_right : Option (Grid 11) := box36647_10_gram174_rightRows.map Grid.ofRows
private theorem box36647_10_gram174_right_eq : splitChild? row36647Orientation.signs box36647_10_gram174_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram174_right := by decide +kernel

private def box36647_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram174_left.bind (run row36647Orientation.signs 3 0xa49695648654))).map Grid.toRows)
private def box36647_10_gram175_run0 : Option (Grid 11) := box36647_10_gram175_run0Rows.map Grid.ofRows
private theorem box36647_10_gram175_run0_eq : (box36647_10_gram174_left.bind (run row36647Orientation.signs 3 0xa49695648654)) = box36647_10_gram175_run0 := by decide +kernel

private theorem box36647_10_gram175_run : box36647_10_gram174_left.bind (run row36647Orientation.signs 3 0xa49695648654) = box36647_10_gram175_run0 :=
  box36647_10_gram175_run0_eq

private def box36647_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram175_run0 0 0 4 5 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram175_left : Option (Grid 11) := box36647_10_gram175_leftRows.map Grid.ofRows
private theorem box36647_10_gram175_left_eq : splitChild? row36647Orientation.signs box36647_10_gram175_run0 0 0 4 5 (86218335450390) false = box36647_10_gram175_left := by decide +kernel

private def box36647_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram175_run0 0 0 4 5 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram175_right : Option (Grid 11) := box36647_10_gram175_rightRows.map Grid.ofRows
private theorem box36647_10_gram175_right_eq : splitChild? row36647Orientation.signs box36647_10_gram175_run0 0 0 4 5 (86218335450390) true = box36647_10_gram175_right := by decide +kernel

private def box36647_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram175_left.bind (run row36647Orientation.signs 8 0x82544251a05150212154425142a621a6a46561949154))).map Grid.toRows)
private def box36647_10_gram176_run0 : Option (Grid 11) := box36647_10_gram176_run0Rows.map Grid.ofRows
private theorem box36647_10_gram176_run0_eq : (box36647_10_gram175_left.bind (run row36647Orientation.signs 8 0x82544251a05150212154425142a621a6a46561949154)) = box36647_10_gram176_run0 := by decide +kernel

private def box36647_10_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram176_run0.bind (run row36647Orientation.signs 3 0x82544251a051))).map Grid.toRows)
private def box36647_10_gram176_run8 : Option (Grid 11) := box36647_10_gram176_run8Rows.map Grid.ofRows
private theorem box36647_10_gram176_run8_eq : (box36647_10_gram176_run0.bind (run row36647Orientation.signs 3 0x82544251a051)) = box36647_10_gram176_run8 := by decide +kernel

private theorem box36647_10_gram176_run : box36647_10_gram175_left.bind (run row36647Orientation.signs 11 0x82544251a05150212154425142a621a6a46561949154) = box36647_10_gram176_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x82544251a05150212154425142a621a6a46561949154 box36647_10_gram176_run0_eq (box36647_10_gram176_run8_eq)

private def box36647_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram176_run8 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram176_left : Option (Grid 11) := box36647_10_gram176_leftRows.map Grid.ofRows
private theorem box36647_10_gram176_left_eq : splitChild? row36647Orientation.signs box36647_10_gram176_run8 0 0 5 6 (86218335450390) false = box36647_10_gram176_left := by decide +kernel

private def box36647_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram176_run8 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram176_right : Option (Grid 11) := box36647_10_gram176_rightRows.map Grid.ofRows
private theorem box36647_10_gram176_right_eq : splitChild? row36647Orientation.signs box36647_10_gram176_run8 0 0 5 6 (86218335450390) true = box36647_10_gram176_right := by decide +kernel

private def box36647_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram176_left.bind (run row36647Orientation.signs 3 0xa26561546152))).map Grid.toRows)
private def box36647_10_gram177_run0 : Option (Grid 11) := box36647_10_gram177_run0Rows.map Grid.ofRows
private theorem box36647_10_gram177_run0_eq : (box36647_10_gram176_left.bind (run row36647Orientation.signs 3 0xa26561546152)) = box36647_10_gram177_run0 := by decide +kernel

private theorem box36647_10_gram177_run : box36647_10_gram176_left.bind (run row36647Orientation.signs 3 0xa26561546152) = box36647_10_gram177_run0 :=
  box36647_10_gram177_run0_eq

private def box36647_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram177_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram177_left : Option (Grid 11) := box36647_10_gram177_leftRows.map Grid.ofRows
private theorem box36647_10_gram177_left_eq : splitChild? row36647Orientation.signs box36647_10_gram177_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram177_left := by decide +kernel

private def box36647_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram177_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram177_right : Option (Grid 11) := box36647_10_gram177_rightRows.map Grid.ofRows
private theorem box36647_10_gram177_right_eq : splitChild? row36647Orientation.signs box36647_10_gram177_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram177_right := by decide +kernel

private def box36647_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram177_left.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154a45242a67495a465a165869495646154))).map Grid.toRows)
private def box36647_10_gram178_run0 : Option (Grid 11) := box36647_10_gram178_run0Rows.map Grid.ofRows
private theorem box36647_10_gram178_run0_eq : (box36647_10_gram177_left.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154a45242a67495a465a165869495646154)) = box36647_10_gram178_run0 := by decide +kernel

private def box36647_10_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram178_run0.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154))).map Grid.toRows)
private def box36647_10_gram178_run8 : Option (Grid 11) := box36647_10_gram178_run8Rows.map Grid.ofRows
private theorem box36647_10_gram178_run8_eq : (box36647_10_gram178_run0.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154)) = box36647_10_gram178_run8 := by decide +kernel

private def box36647_10_gram178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram178_run8.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a961))).map Grid.toRows)
private def box36647_10_gram178_run16 : Option (Grid 11) := box36647_10_gram178_run16Rows.map Grid.ofRows
private theorem box36647_10_gram178_run16_eq : (box36647_10_gram178_run8.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a961)) = box36647_10_gram178_run16 := by decide +kernel

private def box36647_10_gram178_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram178_run16.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a9))).map Grid.toRows)
private def box36647_10_gram178_run24 : Option (Grid 11) := box36647_10_gram178_run24Rows.map Grid.ofRows
private theorem box36647_10_gram178_run24_eq : (box36647_10_gram178_run16.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a9)) = box36647_10_gram178_run24 := by decide +kernel

private def box36647_10_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram178_run24.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083))).map Grid.toRows)
private def box36647_10_gram178_run32 : Option (Grid 11) := box36647_10_gram178_run32Rows.map Grid.ofRows
private theorem box36647_10_gram178_run32_eq : (box36647_10_gram178_run24.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083)) = box36647_10_gram178_run32 := by decide +kernel

private def box36647_10_gram178_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram178_run32.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a062))).map Grid.toRows)
private def box36647_10_gram178_run40 : Option (Grid 11) := box36647_10_gram178_run40Rows.map Grid.ofRows
private theorem box36647_10_gram178_run40_eq : (box36647_10_gram178_run32.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a062)) = box36647_10_gram178_run40 := by decide +kernel

private def box36647_10_gram178_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram178_run40.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8))).map Grid.toRows)
private def box36647_10_gram178_run48 : Option (Grid 11) := box36647_10_gram178_run48Rows.map Grid.ofRows
private theorem box36647_10_gram178_run48_eq : (box36647_10_gram178_run40.bind (run row36647Orientation.signs 8 0x704374824382708243728072407287428732827032708730821080a990a8)) = box36647_10_gram178_run48 := by decide +kernel

private def box36647_10_gram178_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram178_run48.bind (run row36647Orientation.signs 7 0x7043748243827082437280724072))).map Grid.toRows)
private def box36647_10_gram178_run56 : Option (Grid 11) := box36647_10_gram178_run56Rows.map Grid.ofRows
private theorem box36647_10_gram178_run56_eq : (box36647_10_gram178_run48.bind (run row36647Orientation.signs 7 0x7043748243827082437280724072)) = box36647_10_gram178_run56 := by decide +kernel

private theorem box36647_10_gram178_run : box36647_10_gram177_left.bind (run row36647Orientation.signs 63 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154a45242a67495a465a165869495646154) = box36647_10_gram178_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154a45242a67495a465a165869495646154 box36647_10_gram178_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154 box36647_10_gram178_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a961 box36647_10_gram178_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a9 box36647_10_gram178_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083 box36647_10_gram178_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a062 box36647_10_gram178_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x704374824382708243728072407287428732827032708730821080a990a8 box36647_10_gram178_run48_eq (box36647_10_gram178_run56_eq)))))))

def box36647_10_gram178 : Tree 11 := .close 63 0x704374824382708243728072407287428732827032708730821080a990a8a098a08490547083807374929072a0626052874270424051804172a5a7657083749287425042a76140518041502181a982a672a5986492542154a7917691a9614051502142a686a47654915471542154a45242a67495a465a165869495646154
private theorem box36647_10_gram178_checked : box36647_10_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram177_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram178_run (by decide +kernel)

private def box36647_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram177_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_10_gram179_run0 : Option (Grid 11) := box36647_10_gram179_run0Rows.map Grid.ofRows
private theorem box36647_10_gram179_run0_eq : (box36647_10_gram177_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_10_gram179_run0 := by decide +kernel

private theorem box36647_10_gram179_run : box36647_10_gram177_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_10_gram179_run0 :=
  box36647_10_gram179_run0_eq

def box36647_10_gram179 : Tree 11 := .close 1 0x6541
private theorem box36647_10_gram179_checked : box36647_10_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram177_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram179_run (by decide +kernel)

def box36647_10_gram177 : Tree 11 := .split 3 0xa26561546152 4 6 (-186420925855644) box36647_10_gram178 box36647_10_gram179
private theorem box36647_10_gram177_checked : box36647_10_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram176_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram177_run box36647_10_gram177_left_eq box36647_10_gram177_right_eq box36647_10_gram178_checked box36647_10_gram179_checked

private def box36647_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram176_right.bind (run row36647Orientation.signs 8 0x42a69564a452645242a6a45242a6a45242a62154a45282a642a6a465a26561546152))).map Grid.toRows)
private def box36647_10_gram180_run0 : Option (Grid 11) := box36647_10_gram180_run0Rows.map Grid.ofRows
private theorem box36647_10_gram180_run0_eq : (box36647_10_gram176_right.bind (run row36647Orientation.signs 8 0x42a69564a452645242a6a45242a6a45242a62154a45282a642a6a465a26561546152)) = box36647_10_gram180_run0 := by decide +kernel

private def box36647_10_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram180_run0.bind (run row36647Orientation.signs 8 0x42a69564a452645242a6a45242a6a45242a6))).map Grid.toRows)
private def box36647_10_gram180_run8 : Option (Grid 11) := box36647_10_gram180_run8Rows.map Grid.ofRows
private theorem box36647_10_gram180_run8_eq : (box36647_10_gram180_run0.bind (run row36647Orientation.signs 8 0x42a69564a452645242a6a45242a6a45242a6)) = box36647_10_gram180_run8 := by decide +kernel

private def box36647_10_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram180_run8.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_10_gram180_run16 : Option (Grid 11) := box36647_10_gram180_run16Rows.map Grid.ofRows
private theorem box36647_10_gram180_run16_eq : (box36647_10_gram180_run8.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_10_gram180_run16 := by decide +kernel

private theorem box36647_10_gram180_run : box36647_10_gram176_right.bind (run row36647Orientation.signs 17 0x42a69564a452645242a6a45242a6a45242a62154a45282a642a6a465a26561546152) = box36647_10_gram180_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x42a69564a452645242a6a45242a6a45242a62154a45282a642a6a465a26561546152 box36647_10_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x42a69564a452645242a6a45242a6a45242a6 box36647_10_gram180_run8_eq (box36647_10_gram180_run16_eq))

private def box36647_10_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram180_run16 0 0 4 6 (-187656566169213) false).map Grid.toRows)
private def box36647_10_gram180_left : Option (Grid 11) := box36647_10_gram180_leftRows.map Grid.ofRows
private theorem box36647_10_gram180_left_eq : splitChild? row36647Orientation.signs box36647_10_gram180_run16 0 0 4 6 (-187656566169213) false = box36647_10_gram180_left := by decide +kernel

private def box36647_10_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram180_run16 0 0 4 6 (-187656566169213) true).map Grid.toRows)
private def box36647_10_gram180_right : Option (Grid 11) := box36647_10_gram180_rightRows.map Grid.ofRows
private theorem box36647_10_gram180_right_eq : splitChild? row36647Orientation.signs box36647_10_gram180_run16 0 0 4 6 (-187656566169213) true = box36647_10_gram180_right := by decide +kernel

private def box36647_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram180_left.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a486949564915461542154a45260525021))).map Grid.toRows)
private def box36647_10_gram181_run0 : Option (Grid 11) := box36647_10_gram181_run0Rows.map Grid.ofRows
private theorem box36647_10_gram181_run0_eq : (box36647_10_gram180_left.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a486949564915461542154a45260525021)) = box36647_10_gram181_run0 := by decide +kernel

private def box36647_10_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram181_run0.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a4))).map Grid.toRows)
private def box36647_10_gram181_run8 : Option (Grid 11) := box36647_10_gram181_run8Rows.map Grid.ofRows
private theorem box36647_10_gram181_run8_eq : (box36647_10_gram181_run0.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a4)) = box36647_10_gram181_run8 := by decide +kernel

private def box36647_10_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram181_run8.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742))).map Grid.toRows)
private def box36647_10_gram181_run16 : Option (Grid 11) := box36647_10_gram181_run16Rows.map Grid.ofRows
private theorem box36647_10_gram181_run16_eq : (box36647_10_gram181_run8.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742)) = box36647_10_gram181_run16 := by decide +kernel

private def box36647_10_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram181_run16.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a69276))).map Grid.toRows)
private def box36647_10_gram181_run24 : Option (Grid 11) := box36647_10_gram181_run24Rows.map Grid.ofRows
private theorem box36647_10_gram181_run24_eq : (box36647_10_gram181_run16.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a69276)) = box36647_10_gram181_run24 := by decide +kernel

private def box36647_10_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram181_run24.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a4528742))).map Grid.toRows)
private def box36647_10_gram181_run32 : Option (Grid 11) := box36647_10_gram181_run32Rows.map Grid.ofRows
private theorem box36647_10_gram181_run32_eq : (box36647_10_gram181_run24.bind (run row36647Orientation.signs 8 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a4528742)) = box36647_10_gram181_run32 := by decide +kernel

private def box36647_10_gram181_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram181_run32.bind (run row36647Orientation.signs 8 0x10a66075a0657694a08450747083807374928072607240728742704274514051502171209276))).map Grid.toRows)
private def box36647_10_gram181_run40 : Option (Grid 11) := box36647_10_gram181_run40Rows.map Grid.ofRows
private theorem box36647_10_gram181_run40_eq : (box36647_10_gram181_run32.bind (run row36647Orientation.signs 8 0x10a66075a0657694a08450747083807374928072607240728742704274514051502171209276)) = box36647_10_gram181_run40 := by decide +kernel

private def box36647_10_gram181_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram181_run40.bind (run row36647Orientation.signs 8 0x10a66075a0657694a084507470838073749280726072))).map Grid.toRows)
private def box36647_10_gram181_run48 : Option (Grid 11) := box36647_10_gram181_run48Rows.map Grid.ofRows
private theorem box36647_10_gram181_run48_eq : (box36647_10_gram181_run40.bind (run row36647Orientation.signs 8 0x10a66075a0657694a084507470838073749280726072)) = box36647_10_gram181_run48 := by decide +kernel

private def box36647_10_gram181_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram181_run48.bind (run row36647Orientation.signs 3 0x10a66075a065))).map Grid.toRows)
private def box36647_10_gram181_run56 : Option (Grid 11) := box36647_10_gram181_run56Rows.map Grid.ofRows
private theorem box36647_10_gram181_run56_eq : (box36647_10_gram181_run48.bind (run row36647Orientation.signs 3 0x10a66075a065)) = box36647_10_gram181_run56 := by decide +kernel

private theorem box36647_10_gram181_run : box36647_10_gram180_left.bind (run row36647Orientation.signs 59 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a486949564915461542154a45260525021) = box36647_10_gram181_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a486949564915461542154a45260525021 box36647_10_gram181_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a4 box36647_10_gram181_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742 box36647_10_gram181_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a69276 box36647_10_gram181_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a4528742 box36647_10_gram181_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x10a66075a0657694a08450747083807374928072607240728742704274514051502171209276 box36647_10_gram181_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x10a66075a0657694a084507470838073749280726072 box36647_10_gram181_run48_eq (box36647_10_gram181_run56_eq)))))))

def box36647_10_gram181 : Tree 11 := .close 59 0x10a66075a0657694a0845074708380737492807260724072874270427451405150217120927672a5a76582a4215470837492a45287427042769150614051804181a942a6927672a59864765491547154a4526052a742a96150614051502142a67495a16586a486949564915461542154a45260525021
private theorem box36647_10_gram181_checked : box36647_10_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram180_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram181_run (by decide +kernel)

private def box36647_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram180_right.bind (run row36647Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36647_10_gram182_run0 : Option (Grid 11) := box36647_10_gram182_run0Rows.map Grid.ofRows
private theorem box36647_10_gram182_run0_eq : (box36647_10_gram180_right.bind (run row36647Orientation.signs 1 0x5461)) = box36647_10_gram182_run0 := by decide +kernel

private theorem box36647_10_gram182_run : box36647_10_gram180_right.bind (run row36647Orientation.signs 1 0x5461) = box36647_10_gram182_run0 :=
  box36647_10_gram182_run0_eq

def box36647_10_gram182 : Tree 11 := .close 1 0x5461
private theorem box36647_10_gram182_checked : box36647_10_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram180_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram182_run (by decide +kernel)

def box36647_10_gram180 : Tree 11 := .split 17 0x42a69564a452645242a6a45242a6a45242a62154a45282a642a6a465a26561546152 4 6 (-187656566169213) box36647_10_gram181 box36647_10_gram182
private theorem box36647_10_gram180_checked : box36647_10_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram176_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram180_run box36647_10_gram180_left_eq box36647_10_gram180_right_eq box36647_10_gram181_checked box36647_10_gram182_checked

def box36647_10_gram176 : Tree 11 := .split 11 0x82544251a05150212154425142a621a6a46561949154 5 6 (86218335450390) box36647_10_gram177 box36647_10_gram180
private theorem box36647_10_gram176_checked : box36647_10_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram175_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram176_run box36647_10_gram176_left_eq box36647_10_gram176_right_eq box36647_10_gram177_checked box36647_10_gram180_checked

private def box36647_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram175_right.bind (run row36647Orientation.signs 8 0x42512154425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_10_gram183_run0 : Option (Grid 11) := box36647_10_gram183_run0Rows.map Grid.ofRows
private theorem box36647_10_gram183_run0_eq : (box36647_10_gram175_right.bind (run row36647Orientation.signs 8 0x42512154425121a66194915442a6a4659564)) = box36647_10_gram183_run0 := by decide +kernel

private def box36647_10_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram183_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_10_gram183_run8 : Option (Grid 11) := box36647_10_gram183_run8Rows.map Grid.ofRows
private theorem box36647_10_gram183_run8_eq : (box36647_10_gram183_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_10_gram183_run8 := by decide +kernel

private theorem box36647_10_gram183_run : box36647_10_gram175_right.bind (run row36647Orientation.signs 9 0x42512154425121a66194915442a6a4659564) = box36647_10_gram183_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x42512154425121a66194915442a6a4659564 box36647_10_gram183_run0_eq (box36647_10_gram183_run8_eq)

private def box36647_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram183_run8 0 0 5 6 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram183_left : Option (Grid 11) := box36647_10_gram183_leftRows.map Grid.ofRows
private theorem box36647_10_gram183_left_eq : splitChild? row36647Orientation.signs box36647_10_gram183_run8 0 0 5 6 (86218335450390) false = box36647_10_gram183_left := by decide +kernel

private def box36647_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram183_run8 0 0 5 6 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram183_right : Option (Grid 11) := box36647_10_gram183_rightRows.map Grid.ofRows
private theorem box36647_10_gram183_right_eq : splitChild? row36647Orientation.signs box36647_10_gram183_run8 0 0 5 6 (86218335450390) true = box36647_10_gram183_right := by decide +kernel

private def box36647_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram183_left.bind (run row36647Orientation.signs 3 0xa26561546152))).map Grid.toRows)
private def box36647_10_gram184_run0 : Option (Grid 11) := box36647_10_gram184_run0Rows.map Grid.ofRows
private theorem box36647_10_gram184_run0_eq : (box36647_10_gram183_left.bind (run row36647Orientation.signs 3 0xa26561546152)) = box36647_10_gram184_run0 := by decide +kernel

private theorem box36647_10_gram184_run : box36647_10_gram183_left.bind (run row36647Orientation.signs 3 0xa26561546152) = box36647_10_gram184_run0 :=
  box36647_10_gram184_run0_eq

private def box36647_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram184_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram184_left : Option (Grid 11) := box36647_10_gram184_leftRows.map Grid.ofRows
private theorem box36647_10_gram184_left_eq : splitChild? row36647Orientation.signs box36647_10_gram184_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram184_left := by decide +kernel

private def box36647_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram184_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram184_right : Option (Grid 11) := box36647_10_gram184_rightRows.map Grid.ofRows
private theorem box36647_10_gram184_right_eq : splitChild? row36647Orientation.signs box36647_10_gram184_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram184_right := by decide +kernel

private def box36647_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram184_left.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052502182a67495a465a165216586949564))).map Grid.toRows)
private def box36647_10_gram185_run0 : Option (Grid 11) := box36647_10_gram185_run0Rows.map Grid.ofRows
private theorem box36647_10_gram185_run0_eq : (box36647_10_gram184_left.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052502182a67495a465a165216586949564)) = box36647_10_gram185_run0 := by decide +kernel

private def box36647_10_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram185_run0.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052))).map Grid.toRows)
private def box36647_10_gram185_run8 : Option (Grid 11) := box36647_10_gram185_run8Rows.map Grid.ofRows
private theorem box36647_10_gram185_run8_eq : (box36647_10_gram185_run0.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052)) = box36647_10_gram185_run8 := by decide +kernel

private def box36647_10_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram185_run8.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691))).map Grid.toRows)
private def box36647_10_gram185_run16 : Option (Grid 11) := box36647_10_gram185_run16Rows.map Grid.ofRows
private theorem box36647_10_gram185_run16_eq : (box36647_10_gram185_run8.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691)) = box36647_10_gram185_run16 := by decide +kernel

private def box36647_10_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram185_run16.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a6))).map Grid.toRows)
private def box36647_10_gram185_run24 : Option (Grid 11) := box36647_10_gram185_run24Rows.map Grid.ofRows
private theorem box36647_10_gram185_run24_eq : (box36647_10_gram185_run16.bind (run row36647Orientation.signs 8 0x742040a8a084708380738742a042704274924051804182a981a992a6)) = box36647_10_gram185_run24 := by decide +kernel

private def box36647_10_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram185_run24.bind (run row36647Orientation.signs 6 0x742040a8a084708380738742))).map Grid.toRows)
private def box36647_10_gram185_run32 : Option (Grid 11) := box36647_10_gram185_run32Rows.map Grid.ofRows
private theorem box36647_10_gram185_run32_eq : (box36647_10_gram185_run24.bind (run row36647Orientation.signs 6 0x742040a8a084708380738742)) = box36647_10_gram185_run32 := by decide +kernel

private theorem box36647_10_gram185_run : box36647_10_gram184_left.bind (run row36647Orientation.signs 38 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052502182a67495a465a165216586949564) = box36647_10_gram185_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052502182a67495a465a165216586949564 box36647_10_gram185_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052 box36647_10_gram185_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691 box36647_10_gram185_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x742040a8a084708380738742a042704274924051804182a981a992a6 box36647_10_gram185_run24_eq (box36647_10_gram185_run32_eq))))

def box36647_10_gram185 : Tree 11 := .close 38 0x742040a8a084708380738742a042704274924051804182a981a992a642a672a5a7659864a4525042a7917691a961405142a686a4765491547154a052502182a67495a465a165216586949564
private theorem box36647_10_gram185_checked : box36647_10_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram184_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram185_run (by decide +kernel)

private def box36647_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram184_right.bind (run row36647Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36647_10_gram186_run0 : Option (Grid 11) := box36647_10_gram186_run0Rows.map Grid.ofRows
private theorem box36647_10_gram186_run0_eq : (box36647_10_gram184_right.bind (run row36647Orientation.signs 1 0x5461)) = box36647_10_gram186_run0 := by decide +kernel

private theorem box36647_10_gram186_run : box36647_10_gram184_right.bind (run row36647Orientation.signs 1 0x5461) = box36647_10_gram186_run0 :=
  box36647_10_gram186_run0_eq

def box36647_10_gram186 : Tree 11 := .close 1 0x5461
private theorem box36647_10_gram186_checked : box36647_10_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram184_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram186_run (by decide +kernel)

def box36647_10_gram184 : Tree 11 := .split 3 0xa26561546152 4 6 (-186420925855644) box36647_10_gram185 box36647_10_gram186
private theorem box36647_10_gram184_checked : box36647_10_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram183_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram184_run box36647_10_gram184_left_eq box36647_10_gram184_right_eq box36647_10_gram185_checked box36647_10_gram186_checked

private def box36647_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram183_right.bind (run row36647Orientation.signs 7 0xa052504242a6a465a26571656152))).map Grid.toRows)
private def box36647_10_gram187_run0 : Option (Grid 11) := box36647_10_gram187_run0Rows.map Grid.ofRows
private theorem box36647_10_gram187_run0_eq : (box36647_10_gram183_right.bind (run row36647Orientation.signs 7 0xa052504242a6a465a26571656152)) = box36647_10_gram187_run0 := by decide +kernel

private theorem box36647_10_gram187_run : box36647_10_gram183_right.bind (run row36647Orientation.signs 7 0xa052504242a6a465a26571656152) = box36647_10_gram187_run0 :=
  box36647_10_gram187_run0_eq

private def box36647_10_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram187_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram187_left : Option (Grid 11) := box36647_10_gram187_leftRows.map Grid.ofRows
private theorem box36647_10_gram187_left_eq : splitChild? row36647Orientation.signs box36647_10_gram187_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram187_left := by decide +kernel

private def box36647_10_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram187_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram187_right : Option (Grid 11) := box36647_10_gram187_rightRows.map Grid.ofRows
private theorem box36647_10_gram187_right_eq : splitChild? row36647Orientation.signs box36647_10_gram187_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram187_right := by decide +kernel

private def box36647_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram187_left.bind (run row36647Orientation.signs 8 0x72a59864a791a961765171959154502182a642a6a465a1652165869495646154))).map Grid.toRows)
private def box36647_10_gram188_run0 : Option (Grid 11) := box36647_10_gram188_run0Rows.map Grid.ofRows
private theorem box36647_10_gram188_run0_eq : (box36647_10_gram187_left.bind (run row36647Orientation.signs 8 0x72a59864a791a961765171959154502182a642a6a465a1652165869495646154)) = box36647_10_gram188_run0 := by decide +kernel

private def box36647_10_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram188_run0.bind (run row36647Orientation.signs 8 0x72a59864a791a9617651719591545021))).map Grid.toRows)
private def box36647_10_gram188_run8 : Option (Grid 11) := box36647_10_gram188_run8Rows.map Grid.ofRows
private theorem box36647_10_gram188_run8_eq : (box36647_10_gram188_run0.bind (run row36647Orientation.signs 8 0x72a59864a791a9617651719591545021)) = box36647_10_gram188_run8 := by decide +kernel

private theorem box36647_10_gram188_run : box36647_10_gram187_left.bind (run row36647Orientation.signs 16 0x72a59864a791a961765171959154502182a642a6a465a1652165869495646154) = box36647_10_gram188_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x72a59864a791a961765171959154502182a642a6a465a1652165869495646154 box36647_10_gram188_run0_eq (box36647_10_gram188_run8_eq)

private def box36647_10_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram188_run8 0 0 4 5 (92480997350718) false).map Grid.toRows)
private def box36647_10_gram188_left : Option (Grid 11) := box36647_10_gram188_leftRows.map Grid.ofRows
private theorem box36647_10_gram188_left_eq : splitChild? row36647Orientation.signs box36647_10_gram188_run8 0 0 4 5 (92480997350718) false = box36647_10_gram188_left := by decide +kernel

private def box36647_10_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram188_run8 0 0 4 5 (92480997350718) true).map Grid.toRows)
private def box36647_10_gram188_right : Option (Grid 11) := box36647_10_gram188_rightRows.map Grid.ofRows
private theorem box36647_10_gram188_right_eq : splitChild? row36647Orientation.signs box36647_10_gram188_run8 0 0 4 5 (92480997350718) true = box36647_10_gram188_right := by decide +kernel

private def box36647_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram188_left.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465a1659564825491546154504242514051))).map Grid.toRows)
private def box36647_10_gram189_run0 : Option (Grid 11) := box36647_10_gram189_run0Rows.map Grid.ofRows
private theorem box36647_10_gram189_run0_eq : (box36647_10_gram188_left.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465a1659564825491546154504242514051)) = box36647_10_gram189_run0 := by decide +kernel

private def box36647_10_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram189_run0.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465))).map Grid.toRows)
private def box36647_10_gram189_run8 : Option (Grid 11) := box36647_10_gram189_run8Rows.map Grid.ofRows
private theorem box36647_10_gram189_run8_eq : (box36647_10_gram189_run0.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465)) = box36647_10_gram189_run8 := by decide +kernel

private def box36647_10_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram189_run8.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a791769140518541))).map Grid.toRows)
private def box36647_10_gram189_run16 : Option (Grid 11) := box36647_10_gram189_run16Rows.map Grid.ofRows
private theorem box36647_10_gram189_run16_eq : (box36647_10_gram189_run8.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a791769140518541)) = box36647_10_gram189_run16 := by decide +kernel

private def box36647_10_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram189_run16.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a452))).map Grid.toRows)
private def box36647_10_gram189_run24 : Option (Grid 11) := box36647_10_gram189_run24Rows.map Grid.ofRows
private theorem box36647_10_gram189_run24_eq : (box36647_10_gram189_run16.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a452)) = box36647_10_gram189_run24 := by decide +kernel

private def box36647_10_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram189_run24.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9))).map Grid.toRows)
private def box36647_10_gram189_run32 : Option (Grid 11) := box36647_10_gram189_run32Rows.map Grid.ofRows
private theorem box36647_10_gram189_run32_eq : (box36647_10_gram189_run24.bind (run row36647Orientation.signs 8 0x7054708340838073749274824372807287427042873232708730821081a9)) = box36647_10_gram189_run32 := by decide +kernel

private def box36647_10_gram189_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram189_run32.bind (run row36647Orientation.signs 7 0x7054708340838073749274824372))).map Grid.toRows)
private def box36647_10_gram189_run40 : Option (Grid 11) := box36647_10_gram189_run40Rows.map Grid.ofRows
private theorem box36647_10_gram189_run40_eq : (box36647_10_gram189_run32.bind (run row36647Orientation.signs 7 0x7054708340838073749274824372)) = box36647_10_gram189_run40 := by decide +kernel

private theorem box36647_10_gram189_run : box36647_10_gram188_left.bind (run row36647Orientation.signs 47 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465a1659564825491546154504242514051) = box36647_10_gram189_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465a1659564825491546154504242514051 box36647_10_gram189_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465 box36647_10_gram189_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a791769140518541 box36647_10_gram189_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a452 box36647_10_gram189_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x7054708340838073749274824372807287427042873232708730821081a9 box36647_10_gram189_run32_eq (box36647_10_gram189_run40_eq)))))

def box36647_10_gram189 : Tree 11 := .close 47 0x7054708340838073749274824372807287427042873232708730821081a9927672a5706582a4985470838073a4526052874270425042a7917691405185418041502181a942a621a674957195a465a1659564825491546154504242514051
private theorem box36647_10_gram189_checked : box36647_10_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram188_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram189_run (by decide +kernel)

private def box36647_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram188_right.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a16598649564865482549154615421545042745142514051))).map Grid.toRows)
private def box36647_10_gram190_run0 : Option (Grid 11) := box36647_10_gram190_run0Rows.map Grid.ofRows
private theorem box36647_10_gram190_run0_eq : (box36647_10_gram188_right.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a16598649564865482549154615421545042745142514051)) = box36647_10_gram190_run0 := by decide +kernel

private def box36647_10_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram190_run0.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a165986495648654))).map Grid.toRows)
private def box36647_10_gram190_run8 : Option (Grid 11) := box36647_10_gram190_run8Rows.map Grid.ofRows
private theorem box36647_10_gram190_run8_eq : (box36647_10_gram190_run0.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a165986495648654)) = box36647_10_gram190_run8 := by decide +kernel

private def box36647_10_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram190_run8.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6))).map Grid.toRows)
private def box36647_10_gram190_run16 : Option (Grid 11) := box36647_10_gram190_run16Rows.map Grid.ofRows
private theorem box36647_10_gram190_run16_eq : (box36647_10_gram190_run8.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6)) = box36647_10_gram190_run16 := by decide +kernel

private def box36647_10_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram190_run16.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a452874280425042))).map Grid.toRows)
private def box36647_10_gram190_run24 : Option (Grid 11) := box36647_10_gram190_run24Rows.map Grid.ofRows
private theorem box36647_10_gram190_run24_eq : (box36647_10_gram190_run16.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a452874280425042)) = box36647_10_gram190_run24 := by decide +kernel

private def box36647_10_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram190_run24.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a765985491547154))).map Grid.toRows)
private def box36647_10_gram190_run32 : Option (Grid 11) := box36647_10_gram190_run32Rows.map Grid.ofRows
private theorem box36647_10_gram190_run32_eq : (box36647_10_gram190_run24.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a765985491547154)) = box36647_10_gram190_run32 := by decide +kernel

private def box36647_10_gram190_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram190_run32.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021))).map Grid.toRows)
private def box36647_10_gram190_run40 : Option (Grid 11) := box36647_10_gram190_run40Rows.map Grid.ofRows
private theorem box36647_10_gram190_run40_eq : (box36647_10_gram190_run32.bind (run row36647Orientation.signs 8 0x10a660a56075a084708380736072874280427042769140515021)) = box36647_10_gram190_run40 := by decide +kernel

private def box36647_10_gram190_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram190_run40.bind (run row36647Orientation.signs 5 0x10a660a56075a0847083))).map Grid.toRows)
private def box36647_10_gram190_run48 : Option (Grid 11) := box36647_10_gram190_run48Rows.map Grid.ofRows
private theorem box36647_10_gram190_run48_eq : (box36647_10_gram190_run40.bind (run row36647Orientation.signs 5 0x10a660a56075a0847083)) = box36647_10_gram190_run48 := by decide +kernel

private theorem box36647_10_gram190_run : box36647_10_gram188_right.bind (run row36647Orientation.signs 53 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a16598649564865482549154615421545042745142514051) = box36647_10_gram190_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a16598649564865482549154615421545042745142514051 box36647_10_gram190_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a165986495648654 box36647_10_gram190_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6 box36647_10_gram190_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a452874280425042 box36647_10_gram190_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a765985491547154 box36647_10_gram190_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x10a660a56075a084708380736072874280427042769140515021 box36647_10_gram190_run40_eq (box36647_10_gram190_run48_eq))))))

def box36647_10_gram190 : Tree 11 := .close 53 0x10a660a56075a084708380736072874280427042769140515021712082a9927672a5a7659854915471542154705470837492a4528742804250427691405185418041502182a981a942a6927674957195a465a16598649564865482549154615421545042745142514051
private theorem box36647_10_gram190_checked : box36647_10_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram188_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram190_run (by decide +kernel)

def box36647_10_gram188 : Tree 11 := .split 16 0x72a59864a791a961765171959154502182a642a6a465a1652165869495646154 4 5 (92480997350718) box36647_10_gram189 box36647_10_gram190
private theorem box36647_10_gram188_checked : box36647_10_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram187_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram188_run box36647_10_gram188_left_eq box36647_10_gram188_right_eq box36647_10_gram189_checked box36647_10_gram190_checked

private def box36647_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram187_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656542))).map Grid.toRows)
private def box36647_10_gram191_run0 : Option (Grid 11) := box36647_10_gram191_run0Rows.map Grid.ofRows
private theorem box36647_10_gram191_run0_eq : (box36647_10_gram187_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656542)) = box36647_10_gram191_run0 := by decide +kernel

private theorem box36647_10_gram191_run : box36647_10_gram187_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656542) = box36647_10_gram191_run0 :=
  box36647_10_gram191_run0_eq

def box36647_10_gram191 : Tree 11 := .close 4 0x42a6a465a2656542
private theorem box36647_10_gram191_checked : box36647_10_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram187_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram191_run (by decide +kernel)

def box36647_10_gram187 : Tree 11 := .split 7 0xa052504242a6a465a26571656152 4 6 (-186420925855644) box36647_10_gram188 box36647_10_gram191
private theorem box36647_10_gram187_checked : box36647_10_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram183_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram187_run box36647_10_gram187_left_eq box36647_10_gram187_right_eq box36647_10_gram188_checked box36647_10_gram191_checked

def box36647_10_gram183 : Tree 11 := .split 9 0x42512154425121a66194915442a6a4659564 5 6 (86218335450390) box36647_10_gram184 box36647_10_gram187
private theorem box36647_10_gram183_checked : box36647_10_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram175_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram183_run box36647_10_gram183_left_eq box36647_10_gram183_right_eq box36647_10_gram184_checked box36647_10_gram187_checked

def box36647_10_gram175 : Tree 11 := .split 3 0xa49695648654 4 5 (86218335450390) box36647_10_gram176 box36647_10_gram183
private theorem box36647_10_gram175_checked : box36647_10_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram174_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram175_run box36647_10_gram175_left_eq box36647_10_gram175_right_eq box36647_10_gram176_checked box36647_10_gram183_checked

private def box36647_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram174_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_10_gram192_run0 : Option (Grid 11) := box36647_10_gram192_run0Rows.map Grid.ofRows
private theorem box36647_10_gram192_run0_eq : (box36647_10_gram174_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564)) = box36647_10_gram192_run0 := by decide +kernel

private theorem box36647_10_gram192_run : box36647_10_gram174_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564) = box36647_10_gram192_run0 :=
  box36647_10_gram192_run0_eq

def box36647_10_gram192 : Tree 11 := .close 8 0x6542425121a642656194915442a69564
private theorem box36647_10_gram192_checked : box36647_10_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram174_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram192_run (by decide +kernel)

def box36647_10_gram174 : Tree 11 := .split 1 0xa265 4 6 (-173895602054987) box36647_10_gram175 box36647_10_gram192
private theorem box36647_10_gram174_checked : box36647_10_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram158_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram174_run box36647_10_gram174_left_eq box36647_10_gram174_right_eq box36647_10_gram175_checked box36647_10_gram192_checked

def box36647_10_gram158 : Tree 11 := .split 0 0x0 5 6 (73693011649733) box36647_10_gram159 box36647_10_gram174
theorem box36647_10_gram158_checked : box36647_10_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram124_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram158_run box36647_10_gram158_left_eq box36647_10_gram158_right_eq box36647_10_gram159_checked box36647_10_gram174_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

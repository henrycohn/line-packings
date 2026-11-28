module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_7_gram54_run0 : Option (Grid 11) := box36647_7_gram54_run0Rows.map Grid.ofRows
private theorem box36647_7_gram54_run0_eq : (box36647_7_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_7_gram54_run0 := by decide +kernel

private theorem box36647_7_gram54_run : box36647_7_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_7_gram54_run0 :=
  box36647_7_gram54_run0_eq

private def box36647_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram54_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram54_left : Option (Grid 11) := box36647_7_gram54_leftRows.map Grid.ofRows
private theorem box36647_7_gram54_left_eq : splitChild? row36647Orientation.signs box36647_7_gram54_run0 0 0 5 6 (45600282120599) false = box36647_7_gram54_left := by decide +kernel

private def box36647_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram54_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram54_right : Option (Grid 11) := box36647_7_gram54_rightRows.map Grid.ofRows
private theorem box36647_7_gram54_right_eq : splitChild? row36647Orientation.signs box36647_7_gram54_run0 0 0 5 6 (45600282120599) true = box36647_7_gram54_right := by decide +kernel

private def box36647_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram54_left.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5a2656194915465a261a5a26595648564))).map Grid.toRows)
private def box36647_7_gram55_run0 : Option (Grid 11) := box36647_7_gram55_run0Rows.map Grid.ofRows
private theorem box36647_7_gram55_run0_eq : (box36647_7_gram54_left.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5a2656194915465a261a5a26595648564)) = box36647_7_gram55_run0 := by decide +kernel

private def box36647_7_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram55_run0.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5))).map Grid.toRows)
private def box36647_7_gram55_run8 : Option (Grid 11) := box36647_7_gram55_run8Rows.map Grid.ofRows
private theorem box36647_7_gram55_run8_eq : (box36647_7_gram55_run0.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5)) = box36647_7_gram55_run8 := by decide +kernel

private def box36647_7_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram55_run8.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1))).map Grid.toRows)
private def box36647_7_gram55_run16 : Option (Grid 11) := box36647_7_gram55_run16Rows.map Grid.ofRows
private theorem box36647_7_gram55_run16_eq : (box36647_7_gram55_run8.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1)) = box36647_7_gram55_run16 := by decide +kernel

private def box36647_7_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram55_run16.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5))).map Grid.toRows)
private def box36647_7_gram55_run24 : Option (Grid 11) := box36647_7_gram55_run24Rows.map Grid.ofRows
private theorem box36647_7_gram55_run24_eq : (box36647_7_gram55_run16.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5)) = box36647_7_gram55_run24 := by decide +kernel

private def box36647_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram55_run24.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a26521657654))).map Grid.toRows)
private def box36647_7_gram55_run32 : Option (Grid 11) := box36647_7_gram55_run32Rows.map Grid.ofRows
private theorem box36647_7_gram55_run32_eq : (box36647_7_gram55_run24.bind (run row36647Orientation.signs 8 0x749642652165765465a2405150217496928682a5a26521657654)) = box36647_7_gram55_run32 := by decide +kernel

private def box36647_7_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram55_run32.bind (run row36647Orientation.signs 5 0x749642652165765465a2))).map Grid.toRows)
private def box36647_7_gram55_run40 : Option (Grid 11) := box36647_7_gram55_run40Rows.map Grid.ofRows
private theorem box36647_7_gram55_run40_eq : (box36647_7_gram55_run32.bind (run row36647Orientation.signs 5 0x749642652165765465a2)) = box36647_7_gram55_run40 := by decide +kernel

private theorem box36647_7_gram55_run : box36647_7_gram54_left.bind (run row36647Orientation.signs 45 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5a2656194915465a261a5a26595648564) = box36647_7_gram55_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5a2656194915465a261a5a26595648564 box36647_7_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5 box36647_7_gram55_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1 box36647_7_gram55_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5 box36647_7_gram55_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x749642652165765465a2405150217496928682a5a26521657654 box36647_7_gram55_run32_eq (box36647_7_gram55_run40_eq)))))

private def box36647_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram55_run40 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram55_left : Option (Grid 11) := box36647_7_gram55_leftRows.map Grid.ofRows
private theorem box36647_7_gram55_left_eq : splitChild? row36647Orientation.signs box36647_7_gram55_run40 0 0 4 5 (20257553397646) false = box36647_7_gram55_left := by decide +kernel

private def box36647_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram55_run40 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram55_right : Option (Grid 11) := box36647_7_gram55_rightRows.map Grid.ofRows
private theorem box36647_7_gram55_right_eq : splitChild? row36647Orientation.signs box36647_7_gram55_run40 0 0 4 5 (20257553397646) true = box36647_7_gram55_right := by decide +kernel

private def box36647_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram55_left.bind (run row36647Orientation.signs 8 0x9062605192705097907550747083809290728742725470838092874290417496928682a542659564856476544051))).map Grid.toRows)
private def box36647_7_gram56_run0 : Option (Grid 11) := box36647_7_gram56_run0Rows.map Grid.ofRows
private theorem box36647_7_gram56_run0_eq : (box36647_7_gram55_left.bind (run row36647Orientation.signs 8 0x9062605192705097907550747083809290728742725470838092874290417496928682a542659564856476544051)) = box36647_7_gram56_run0 := by decide +kernel

private def box36647_7_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram56_run0.bind (run row36647Orientation.signs 8 0x906260519270509790755074708380929072874272547083809287429041))).map Grid.toRows)
private def box36647_7_gram56_run8 : Option (Grid 11) := box36647_7_gram56_run8Rows.map Grid.ofRows
private theorem box36647_7_gram56_run8_eq : (box36647_7_gram56_run0.bind (run row36647Orientation.signs 8 0x906260519270509790755074708380929072874272547083809287429041)) = box36647_7_gram56_run8 := by decide +kernel

private def box36647_7_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram56_run8.bind (run row36647Orientation.signs 7 0x9062605192705097907550747083))).map Grid.toRows)
private def box36647_7_gram56_run16 : Option (Grid 11) := box36647_7_gram56_run16Rows.map Grid.ofRows
private theorem box36647_7_gram56_run16_eq : (box36647_7_gram56_run8.bind (run row36647Orientation.signs 7 0x9062605192705097907550747083)) = box36647_7_gram56_run16 := by decide +kernel

private theorem box36647_7_gram56_run : box36647_7_gram55_left.bind (run row36647Orientation.signs 23 0x9062605192705097907550747083809290728742725470838092874290417496928682a542659564856476544051) = box36647_7_gram56_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x9062605192705097907550747083809290728742725470838092874290417496928682a542659564856476544051 box36647_7_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x906260519270509790755074708380929072874272547083809287429041 box36647_7_gram56_run8_eq (box36647_7_gram56_run16_eq))

def box36647_7_gram56 : Tree 11 := .close 23 0x9062605192705097907550747083809290728742725470838092874290417496928682a542659564856476544051
private theorem box36647_7_gram56_checked : box36647_7_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram56_run (by decide +kernel)

private def box36647_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram55_right.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a06260529842874254616451425190415021))).map Grid.toRows)
private def box36647_7_gram57_run0 : Option (Grid 11) := box36647_7_gram57_run0Rows.map Grid.ofRows
private theorem box36647_7_gram57_run0_eq : (box36647_7_gram55_right.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a06260529842874254616451425190415021)) = box36647_7_gram57_run0 := by decide +kernel

private def box36647_7_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram57_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a062))).map Grid.toRows)
private def box36647_7_gram57_run8 : Option (Grid 11) := box36647_7_gram57_run8Rows.map Grid.ofRows
private theorem box36647_7_gram57_run8_eq : (box36647_7_gram57_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a062)) = box36647_7_gram57_run8 := by decide +kernel

private def box36647_7_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram57_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a02171207496a7654265a1652165926491647654))).map Grid.toRows)
private def box36647_7_gram57_run16 : Option (Grid 11) := box36647_7_gram57_run16Rows.map Grid.ofRows
private theorem box36647_7_gram57_run16_eq : (box36647_7_gram57_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a02171207496a7654265a1652165926491647654)) = box36647_7_gram57_run16 := by decide +kernel

private def box36647_7_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram57_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a0217120))).map Grid.toRows)
private def box36647_7_gram57_run24 : Option (Grid 11) := box36647_7_gram57_run24Rows.map Grid.ofRows
private theorem box36647_7_gram57_run24_eq : (box36647_7_gram57_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874270a142519041a0217120)) = box36647_7_gram57_run24 := by decide +kernel

private def box36647_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram57_run24.bind (run row36647Orientation.signs 2 0x80738092))).map Grid.toRows)
private def box36647_7_gram57_run32 : Option (Grid 11) := box36647_7_gram57_run32Rows.map Grid.ofRows
private theorem box36647_7_gram57_run32_eq : (box36647_7_gram57_run24.bind (run row36647Orientation.signs 2 0x80738092)) = box36647_7_gram57_run32 := by decide +kernel

private theorem box36647_7_gram57_run : box36647_7_gram55_right.bind (run row36647Orientation.signs 34 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a06260529842874254616451425190415021) = box36647_7_gram57_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a06260529842874254616451425190415021 box36647_7_gram57_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a062 box36647_7_gram57_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8073809290729842874270a142519041a02171207496a7654265a1652165926491647654 box36647_7_gram57_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8073809290729842874270a142519041a0217120 box36647_7_gram57_run24_eq (box36647_7_gram57_run32_eq))))

def box36647_7_gram57 : Tree 11 := .close 34 0x8073809290729842874270a142519041a02171207496a7654265a16521659264916476547254715461547054708374928092a06260529842874254616451425190415021
private theorem box36647_7_gram57_checked : box36647_7_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram57_run (by decide +kernel)

def box36647_7_gram55 : Tree 11 := .split 45 0x749642652165765465a2405150217496928682a5a2652165765465a27692928682a574928561928682a5a2654265986465a286a18561816486a1a2658194619498649164925465a286a5a2656194915465a261a5a26595648564 4 5 (20257553397646) box36647_7_gram56 box36647_7_gram57
private theorem box36647_7_gram55_checked : box36647_7_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram55_run box36647_7_gram55_left_eq box36647_7_gram55_right_eq box36647_7_gram56_checked box36647_7_gram57_checked

private def box36647_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram54_right.bind (run row36647Orientation.signs 2 0x42656152))).map Grid.toRows)
private def box36647_7_gram58_run0 : Option (Grid 11) := box36647_7_gram58_run0Rows.map Grid.ofRows
private theorem box36647_7_gram58_run0_eq : (box36647_7_gram54_right.bind (run row36647Orientation.signs 2 0x42656152)) = box36647_7_gram58_run0 := by decide +kernel

private theorem box36647_7_gram58_run : box36647_7_gram54_right.bind (run row36647Orientation.signs 2 0x42656152) = box36647_7_gram58_run0 :=
  box36647_7_gram58_run0_eq

private def box36647_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram58_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram58_left : Option (Grid 11) := box36647_7_gram58_leftRows.map Grid.ofRows
private theorem box36647_7_gram58_left_eq : splitChild? row36647Orientation.signs box36647_7_gram58_run0 0 0 4 5 (20257553397646) false = box36647_7_gram58_left := by decide +kernel

private def box36647_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram58_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram58_right : Option (Grid 11) := box36647_7_gram58_rightRows.map Grid.ofRows
private theorem box36647_7_gram58_right_eq : splitChild? row36647Orientation.signs box36647_7_gram58_run0 0 0 4 5 (20257553397646) true = box36647_7_gram58_right := by decide +kernel

private def box36647_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram58_left.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856486a58564312086a5216581946194856491649154))).map Grid.toRows)
private def box36647_7_gram59_run0 : Option (Grid 11) := box36647_7_gram59_run0Rows.map Grid.ofRows
private theorem box36647_7_gram59_run0_eq : (box36647_7_gram58_left.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856486a58564312086a5216581946194856491649154)) = box36647_7_gram59_run0 := by decide +kernel

private def box36647_7_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram59_run0.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856486a58564))).map Grid.toRows)
private def box36647_7_gram59_run8 : Option (Grid 11) := box36647_7_gram59_run8Rows.map Grid.ofRows
private theorem box36647_7_gram59_run8_eq : (box36647_7_gram59_run0.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856486a58564)) = box36647_7_gram59_run8 := by decide +kernel

private theorem box36647_7_gram59_run : box36647_7_gram58_left.bind (run row36647Orientation.signs 16 0x86a5856486a5856486a5856486a58564312086a5216581946194856491649154) = box36647_7_gram59_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x86a5856486a5856486a5856486a58564312086a5216581946194856491649154 box36647_7_gram59_run0_eq (box36647_7_gram59_run8_eq)

private def box36647_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram59_run8 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram59_left : Option (Grid 11) := box36647_7_gram59_leftRows.map Grid.ofRows
private theorem box36647_7_gram59_left_eq : splitChild? row36647Orientation.signs box36647_7_gram59_run8 0 0 4 6 (-121628468289458) false = box36647_7_gram59_left := by decide +kernel

private def box36647_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram59_run8 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram59_right : Option (Grid 11) := box36647_7_gram59_rightRows.map Grid.ofRows
private theorem box36647_7_gram59_right_eq : splitChild? row36647Orientation.signs box36647_7_gram59_run8 0 0 4 6 (-121628468289458) true = box36647_7_gram59_right := by decide +kernel

private def box36647_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram59_left.bind (run row36647Orientation.signs 8 0x32109864925486a1816495413120321021a686a58194619498648564))).map Grid.toRows)
private def box36647_7_gram60_run0 : Option (Grid 11) := box36647_7_gram60_run0Rows.map Grid.ofRows
private theorem box36647_7_gram60_run0_eq : (box36647_7_gram59_left.bind (run row36647Orientation.signs 8 0x32109864925486a1816495413120321021a686a58194619498648564)) = box36647_7_gram60_run0 := by decide +kernel

private def box36647_7_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram60_run0.bind (run row36647Orientation.signs 6 0x32109864925486a181649541))).map Grid.toRows)
private def box36647_7_gram60_run8 : Option (Grid 11) := box36647_7_gram60_run8Rows.map Grid.ofRows
private theorem box36647_7_gram60_run8_eq : (box36647_7_gram60_run0.bind (run row36647Orientation.signs 6 0x32109864925486a181649541)) = box36647_7_gram60_run8 := by decide +kernel

private theorem box36647_7_gram60_run : box36647_7_gram59_left.bind (run row36647Orientation.signs 14 0x32109864925486a1816495413120321021a686a58194619498648564) = box36647_7_gram60_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x32109864925486a1816495413120321021a686a58194619498648564 box36647_7_gram60_run0_eq (box36647_7_gram60_run8_eq)

private def box36647_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram60_run8 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram60_left : Option (Grid 11) := box36647_7_gram60_leftRows.map Grid.ofRows
private theorem box36647_7_gram60_left_eq : splitChild? row36647Orientation.signs box36647_7_gram60_run8 0 0 5 6 (70943010843551) false = box36647_7_gram60_left := by decide +kernel

private def box36647_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram60_run8 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram60_right : Option (Grid 11) := box36647_7_gram60_rightRows.map Grid.ofRows
private theorem box36647_7_gram60_right_eq : splitChild? row36647Orientation.signs box36647_7_gram60_run8 0 0 5 6 (70943010843551) true = box36647_7_gram60_right := by decide +kernel

private def box36647_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram60_left.bind (run row36647Orientation.signs 8 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495a2654265216595648564916481646152))).map Grid.toRows)
private def box36647_7_gram61_run0 : Option (Grid 11) := box36647_7_gram61_run0Rows.map Grid.ofRows
private theorem box36647_7_gram61_run0_eq : (box36647_7_gram60_left.bind (run row36647Orientation.signs 8 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495a2654265216595648564916481646152)) = box36647_7_gram61_run0 := by decide +kernel

private def box36647_7_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram61_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495))).map Grid.toRows)
private def box36647_7_gram61_run8 : Option (Grid 11) := box36647_7_gram61_run8Rows.map Grid.ofRows
private theorem box36647_7_gram61_run8_eq : (box36647_7_gram61_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495)) = box36647_7_gram61_run8 := by decide +kernel

private def box36647_7_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram61_run8.bind (run row36647Orientation.signs 8 0x907550747083807387928092907250626051829050977496928676547254708382738792769280929072749692867654725470838273874274967654725474967654769280929041749692869864))).map Grid.toRows)
private def box36647_7_gram61_run16 : Option (Grid 11) := box36647_7_gram61_run16Rows.map Grid.ofRows
private theorem box36647_7_gram61_run16_eq : (box36647_7_gram61_run8.bind (run row36647Orientation.signs 8 0x907550747083807387928092907250626051829050977496928676547254708382738792769280929072749692867654725470838273874274967654725474967654769280929041749692869864)) = box36647_7_gram61_run16 := by decide +kernel

private def box36647_7_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram61_run16.bind (run row36647Orientation.signs 8 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254))).map Grid.toRows)
private def box36647_7_gram61_run24 : Option (Grid 11) := box36647_7_gram61_run24Rows.map Grid.ofRows
private theorem box36647_7_gram61_run24_eq : (box36647_7_gram61_run16.bind (run row36647Orientation.signs 8 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254)) = box36647_7_gram61_run24 := by decide +kernel

private def box36647_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram61_run24.bind (run row36647Orientation.signs 8 0x90755074708380738792809290725062605182905097749692867654725470838273879276928092907274969286))).map Grid.toRows)
private def box36647_7_gram61_run32 : Option (Grid 11) := box36647_7_gram61_run32Rows.map Grid.ofRows
private theorem box36647_7_gram61_run32_eq : (box36647_7_gram61_run24.bind (run row36647Orientation.signs 8 0x90755074708380738792809290725062605182905097749692867654725470838273879276928092907274969286)) = box36647_7_gram61_run32 := by decide +kernel

private def box36647_7_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram61_run32.bind (run row36647Orientation.signs 8 0x907550747083807387928092907250626051829050977496928676547254))).map Grid.toRows)
private def box36647_7_gram61_run40 : Option (Grid 11) := box36647_7_gram61_run40Rows.map Grid.ofRows
private theorem box36647_7_gram61_run40_eq : (box36647_7_gram61_run32.bind (run row36647Orientation.signs 8 0x907550747083807387928092907250626051829050977496928676547254)) = box36647_7_gram61_run40 := by decide +kernel

private def box36647_7_gram61_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram61_run40.bind (run row36647Orientation.signs 7 0x9075507470838073879280929072))).map Grid.toRows)
private def box36647_7_gram61_run48 : Option (Grid 11) := box36647_7_gram61_run48Rows.map Grid.ofRows
private theorem box36647_7_gram61_run48_eq : (box36647_7_gram61_run40.bind (run row36647Orientation.signs 7 0x9075507470838073879280929072)) = box36647_7_gram61_run48 := by decide +kernel

private theorem box36647_7_gram61_run : box36647_7_gram60_left.bind (run row36647Orientation.signs 55 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495a2654265216595648564916481646152) = box36647_7_gram61_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495a2654265216595648564916481646152 box36647_7_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495 box36647_7_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x907550747083807387928092907250626051829050977496928676547254708382738792769280929072749692867654725470838273874274967654725474967654769280929041749692869864 box36647_7_gram61_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254 box36647_7_gram61_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x90755074708380738792809290725062605182905097749692867654725470838273879276928092907274969286 box36647_7_gram61_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x907550747083807387928092907250626051829050977496928676547254 box36647_7_gram61_run40_eq (box36647_7_gram61_run48_eq))))))

def box36647_7_gram61 : Tree 11 := .close 55 0x9075507470838073879280929072506260518290509774969286765472547083827387927692809290727496928676547254708382738742749676547254749676547692809290417496928698647654769286a140515021928682a57495a2654265216595648564916481646152
private theorem box36647_7_gram61_checked : box36647_7_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram61_run (by decide +kernel)

private def box36647_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram60_right.bind (run row36647Orientation.signs 4 0x4051502121a6a265))).map Grid.toRows)
private def box36647_7_gram62_run0 : Option (Grid 11) := box36647_7_gram62_run0Rows.map Grid.ofRows
private theorem box36647_7_gram62_run0_eq : (box36647_7_gram60_right.bind (run row36647Orientation.signs 4 0x4051502121a6a265)) = box36647_7_gram62_run0 := by decide +kernel

private theorem box36647_7_gram62_run : box36647_7_gram60_right.bind (run row36647Orientation.signs 4 0x4051502121a6a265) = box36647_7_gram62_run0 :=
  box36647_7_gram62_run0_eq

private def box36647_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram62_run0 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram62_left : Option (Grid 11) := box36647_7_gram62_leftRows.map Grid.ofRows
private theorem box36647_7_gram62_left_eq : splitChild? row36647Orientation.signs box36647_7_gram62_run0 0 0 5 6 (83614375205027) false = box36647_7_gram62_left := by decide +kernel

private def box36647_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram62_run0 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram62_right : Option (Grid 11) := box36647_7_gram62_rightRows.map Grid.ofRows
private theorem box36647_7_gram62_right_eq : splitChild? row36647Orientation.signs box36647_7_gram62_run0 0 0 5 6 (83614375205027) true = box36647_7_gram62_right := by decide +kernel

private def box36647_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram62_left.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a2654265a165216595648564916481646152))).map Grid.toRows)
private def box36647_7_gram63_run0 : Option (Grid 11) := box36647_7_gram63_run0Rows.map Grid.ofRows
private theorem box36647_7_gram63_run0_eq : (box36647_7_gram62_left.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a2654265a165216595648564916481646152)) = box36647_7_gram63_run0 := by decide +kernel

private def box36647_7_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram63_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a265))).map Grid.toRows)
private def box36647_7_gram63_run8 : Option (Grid 11) := box36647_7_gram63_run8Rows.map Grid.ofRows
private theorem box36647_7_gram63_run8_eq : (box36647_7_gram63_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a265)) = box36647_7_gram63_run8 := by decide +kernel

private def box36647_7_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram63_run8.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092829080a9928682a5a9649864))).map Grid.toRows)
private def box36647_7_gram63_run16 : Option (Grid 11) := box36647_7_gram63_run16Rows.map Grid.ofRows
private theorem box36647_7_gram63_run16_eq : (box36647_7_gram63_run8.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092829080a9928682a5a9649864)) = box36647_7_gram63_run16 := by decide +kernel

private def box36647_7_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram63_run16.bind (run row36647Orientation.signs 5 0x90755074708380738792))).map Grid.toRows)
private def box36647_7_gram63_run24 : Option (Grid 11) := box36647_7_gram63_run24Rows.map Grid.ofRows
private theorem box36647_7_gram63_run24_eq : (box36647_7_gram63_run16.bind (run row36647Orientation.signs 5 0x90755074708380738792)) = box36647_7_gram63_run24 := by decide +kernel

private theorem box36647_7_gram63_run : box36647_7_gram62_left.bind (run row36647Orientation.signs 29 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a2654265a165216595648564916481646152) = box36647_7_gram63_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a2654265a165216595648564916481646152 box36647_7_gram63_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a265 box36647_7_gram63_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x9075507470838073879274928092829080a9928682a5a9649864 box36647_7_gram63_run16_eq (box36647_7_gram63_run24_eq)))

def box36647_7_gram63 : Tree 11 := .close 29 0x9075507470838073879274928092829080a9928682a5a9649864a06286a19041604150214021a465a2654265a165216595648564916481646152
private theorem box36647_7_gram63_checked : box36647_7_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram63_run (by decide +kernel)

private def box36647_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram62_right.bind (run row36647Orientation.signs 8 0x907570838073879280925062829092a6908682a58065a9649864605286a1506190416041a465a265a1659564916481646152))).map Grid.toRows)
private def box36647_7_gram64_run0 : Option (Grid 11) := box36647_7_gram64_run0Rows.map Grid.ofRows
private theorem box36647_7_gram64_run0_eq : (box36647_7_gram62_right.bind (run row36647Orientation.signs 8 0x907570838073879280925062829092a6908682a58065a9649864605286a1506190416041a465a265a1659564916481646152)) = box36647_7_gram64_run0 := by decide +kernel

private def box36647_7_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram64_run0.bind (run row36647Orientation.signs 8 0x907570838073879280925062829092a6908682a58065a9649864605286a150619041))).map Grid.toRows)
private def box36647_7_gram64_run8 : Option (Grid 11) := box36647_7_gram64_run8Rows.map Grid.ofRows
private theorem box36647_7_gram64_run8_eq : (box36647_7_gram64_run0.bind (run row36647Orientation.signs 8 0x907570838073879280925062829092a6908682a58065a9649864605286a150619041)) = box36647_7_gram64_run8 := by decide +kernel

private def box36647_7_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram64_run8.bind (run row36647Orientation.signs 8 0x907570838073879280925062829092a69086))).map Grid.toRows)
private def box36647_7_gram64_run16 : Option (Grid 11) := box36647_7_gram64_run16Rows.map Grid.ofRows
private theorem box36647_7_gram64_run16_eq : (box36647_7_gram64_run8.bind (run row36647Orientation.signs 8 0x907570838073879280925062829092a69086)) = box36647_7_gram64_run16 := by decide +kernel

private def box36647_7_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram64_run16.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_7_gram64_run24 : Option (Grid 11) := box36647_7_gram64_run24Rows.map Grid.ofRows
private theorem box36647_7_gram64_run24_eq : (box36647_7_gram64_run16.bind (run row36647Orientation.signs 1 0x9075)) = box36647_7_gram64_run24 := by decide +kernel

private theorem box36647_7_gram64_run : box36647_7_gram62_right.bind (run row36647Orientation.signs 25 0x907570838073879280925062829092a6908682a58065a9649864605286a1506190416041a465a265a1659564916481646152) = box36647_7_gram64_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x907570838073879280925062829092a6908682a58065a9649864605286a1506190416041a465a265a1659564916481646152 box36647_7_gram64_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x907570838073879280925062829092a6908682a58065a9649864605286a150619041 box36647_7_gram64_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x907570838073879280925062829092a69086 box36647_7_gram64_run16_eq (box36647_7_gram64_run24_eq)))

def box36647_7_gram64 : Tree 11 := .close 25 0x907570838073879280925062829092a6908682a58065a9649864605286a1506190416041a465a265a1659564916481646152
private theorem box36647_7_gram64_checked : box36647_7_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram64_run (by decide +kernel)

def box36647_7_gram62 : Tree 11 := .split 4 0x4051502121a6a265 5 6 (83614375205027) box36647_7_gram63 box36647_7_gram64
private theorem box36647_7_gram62_checked : box36647_7_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram62_run box36647_7_gram62_left_eq box36647_7_gram62_right_eq box36647_7_gram63_checked box36647_7_gram64_checked

def box36647_7_gram60 : Tree 11 := .split 14 0x32109864925486a1816495413120321021a686a58194619498648564 5 6 (70943010843551) box36647_7_gram61 box36647_7_gram62
private theorem box36647_7_gram60_checked : box36647_7_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram60_run box36647_7_gram60_left_eq box36647_7_gram60_right_eq box36647_7_gram61_checked box36647_7_gram62_checked

private def box36647_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram59_right.bind (run row36647Orientation.signs 8 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1405150213120321021a6619491648164))).map Grid.toRows)
private def box36647_7_gram65_run0 : Option (Grid 11) := box36647_7_gram65_run0Rows.map Grid.ofRows
private theorem box36647_7_gram65_run0_eq : (box36647_7_gram59_right.bind (run row36647Orientation.signs 8 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1405150213120321021a6619491648164)) = box36647_7_gram65_run0 := by decide +kernel

private def box36647_7_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram65_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1))).map Grid.toRows)
private def box36647_7_gram65_run8 : Option (Grid 11) := box36647_7_gram65_run8Rows.map Grid.ofRows
private theorem box36647_7_gram65_run8_eq : (box36647_7_gram65_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1)) = box36647_7_gram65_run8 := by decide +kernel

private def box36647_7_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram65_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072829082969286708382738792809286a1))).map Grid.toRows)
private def box36647_7_gram65_run16 : Option (Grid 11) := box36647_7_gram65_run16Rows.map Grid.ofRows
private theorem box36647_7_gram65_run16_eq : (box36647_7_gram65_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072829082969286708382738792809286a1)) = box36647_7_gram65_run16 := by decide +kernel

private def box36647_7_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram65_run16.bind (run row36647Orientation.signs 5 0x80738792809270929072))).map Grid.toRows)
private def box36647_7_gram65_run24 : Option (Grid 11) := box36647_7_gram65_run24Rows.map Grid.ofRows
private theorem box36647_7_gram65_run24_eq : (box36647_7_gram65_run16.bind (run row36647Orientation.signs 5 0x80738792809270929072)) = box36647_7_gram65_run24 := by decide +kernel

private theorem box36647_7_gram65_run : box36647_7_gram59_right.bind (run row36647Orientation.signs 29 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1405150213120321021a6619491648164) = box36647_7_gram65_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1405150213120321021a6619491648164 box36647_7_gram65_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1 box36647_7_gram65_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x80738792809270929072829082969286708382738792809286a1 box36647_7_gram65_run16_eq (box36647_7_gram65_run24_eq)))

def box36647_7_gram65 : Tree 11 := .close 29 0x80738792809270929072829082969286708382738792809286a190413210928682a598648564816486a1405150213120321021a6619491648164
private theorem box36647_7_gram65_checked : box36647_7_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram65_run (by decide +kernel)

def box36647_7_gram59 : Tree 11 := .split 16 0x86a5856486a5856486a5856486a58564312086a5216581946194856491649154 4 6 (-121628468289458) box36647_7_gram60 box36647_7_gram65
private theorem box36647_7_gram59_checked : box36647_7_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram59_run box36647_7_gram59_left_eq box36647_7_gram59_right_eq box36647_7_gram60_checked box36647_7_gram65_checked

private def box36647_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram58_right.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194986491646154a4526452615265424251))).map Grid.toRows)
private def box36647_7_gram66_run0 : Option (Grid 11) := box36647_7_gram66_run0Rows.map Grid.ofRows
private theorem box36647_7_gram66_run0_eq : (box36647_7_gram58_right.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194986491646154a4526452615265424251)) = box36647_7_gram66_run0 := by decide +kernel

private def box36647_7_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram66_run0.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194))).map Grid.toRows)
private def box36647_7_gram66_run8 : Option (Grid 11) := box36647_7_gram66_run8Rows.map Grid.ofRows
private theorem box36647_7_gram66_run8_eq : (box36647_7_gram66_run0.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194)) = box36647_7_gram66_run8 := by decide +kernel

private def box36647_7_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram66_run8.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a461))).map Grid.toRows)
private def box36647_7_gram66_run16 : Option (Grid 11) := box36647_7_gram66_run16Rows.map Grid.ofRows
private theorem box36647_7_gram66_run16_eq : (box36647_7_gram66_run8.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a461)) = box36647_7_gram66_run16 := by decide +kernel

private def box36647_7_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram66_run16.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a964986485649264))).map Grid.toRows)
private def box36647_7_gram66_run24 : Option (Grid 11) := box36647_7_gram66_run24Rows.map Grid.ofRows
private theorem box36647_7_gram66_run24_eq : (box36647_7_gram66_run16.bind (run row36647Orientation.signs 8 0x7083807387928092709298424251904182a982a5a265a964986485649264)) = box36647_7_gram66_run24 := by decide +kernel

private def box36647_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram66_run24.bind (run row36647Orientation.signs 7 0x7083807387928092709298424251))).map Grid.toRows)
private def box36647_7_gram66_run32 : Option (Grid 11) := box36647_7_gram66_run32Rows.map Grid.ofRows
private theorem box36647_7_gram66_run32_eq : (box36647_7_gram66_run24.bind (run row36647Orientation.signs 7 0x7083807387928092709298424251)) = box36647_7_gram66_run32 := by decide +kernel

private theorem box36647_7_gram66_run : box36647_7_gram58_right.bind (run row36647Orientation.signs 39 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194986491646154a4526452615265424251) = box36647_7_gram66_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194986491646154a4526452615265424251 box36647_7_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194 box36647_7_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a461 box36647_7_gram66_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x7083807387928092709298424251904182a982a5a265a964986485649264 box36647_7_gram66_run24_eq (box36647_7_gram66_run32_eq))))

def box36647_7_gram66 : Tree 11 := .close 39 0x7083807387928092709298424251904182a982a5a265a96498648564926491647254749264526152654286a1a46154619251405195415021426521658194986491646154a4526452615265424251
private theorem box36647_7_gram66_checked : box36647_7_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram66_run (by decide +kernel)

def box36647_7_gram58 : Tree 11 := .split 2 0x42656152 4 5 (20257553397646) box36647_7_gram59 box36647_7_gram66
private theorem box36647_7_gram58_checked : box36647_7_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram58_run box36647_7_gram58_left_eq box36647_7_gram58_right_eq box36647_7_gram59_checked box36647_7_gram66_checked

def box36647_7_gram54 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (45600282120599) box36647_7_gram55 box36647_7_gram58
theorem box36647_7_gram54_checked : box36647_7_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram54_run box36647_7_gram54_left_eq box36647_7_gram54_right_eq box36647_7_gram55_checked box36647_7_gram58_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

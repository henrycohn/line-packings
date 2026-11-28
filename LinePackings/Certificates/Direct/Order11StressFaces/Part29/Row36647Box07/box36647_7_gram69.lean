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
private def box36647_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram68_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_7_gram69_run0 : Option (Grid 11) := box36647_7_gram69_run0Rows.map Grid.ofRows
private theorem box36647_7_gram69_run0_eq : (box36647_7_gram68_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a261a5a2659564)) = box36647_7_gram69_run0 := by decide +kernel

private def box36647_7_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram69_run0.bind (run row36647Orientation.signs 2 0x65a2a265))).map Grid.toRows)
private def box36647_7_gram69_run8 : Option (Grid 11) := box36647_7_gram69_run8Rows.map Grid.ofRows
private theorem box36647_7_gram69_run8_eq : (box36647_7_gram69_run0.bind (run row36647Orientation.signs 2 0x65a2a265)) = box36647_7_gram69_run8 := by decide +kernel

private theorem box36647_7_gram69_run : box36647_7_gram68_left.bind (run row36647Orientation.signs 10 0x65a2a26565a2a26565a2a26565a261a5a2659564) = box36647_7_gram69_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65a2a26565a2a26565a2a26565a261a5a2659564 box36647_7_gram69_run0_eq (box36647_7_gram69_run8_eq)

private def box36647_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram69_run8 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram69_left : Option (Grid 11) := box36647_7_gram69_leftRows.map Grid.ofRows
private theorem box36647_7_gram69_left_eq : splitChild? row36647Orientation.signs box36647_7_gram69_run8 0 0 4 5 (70943010843551) false = box36647_7_gram69_left := by decide +kernel

private def box36647_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram69_run8 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram69_right : Option (Grid 11) := box36647_7_gram69_rightRows.map Grid.ofRows
private theorem box36647_7_gram69_right_eq : splitChild? row36647Orientation.signs box36647_7_gram69_run8 0 0 4 5 (70943010843551) true = box36647_7_gram69_right := by decide +kernel

private def box36647_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram69_left.bind (run row36647Orientation.signs 8 0x32103120a452426542512165615421a6619495649154))).map Grid.toRows)
private def box36647_7_gram70_run0 : Option (Grid 11) := box36647_7_gram70_run0Rows.map Grid.ofRows
private theorem box36647_7_gram70_run0_eq : (box36647_7_gram69_left.bind (run row36647Orientation.signs 8 0x32103120a452426542512165615421a6619495649154)) = box36647_7_gram70_run0 := by decide +kernel

private def box36647_7_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram70_run0.bind (run row36647Orientation.signs 3 0x32103120a452))).map Grid.toRows)
private def box36647_7_gram70_run8 : Option (Grid 11) := box36647_7_gram70_run8Rows.map Grid.ofRows
private theorem box36647_7_gram70_run8_eq : (box36647_7_gram70_run0.bind (run row36647Orientation.signs 3 0x32103120a452)) = box36647_7_gram70_run8 := by decide +kernel

private theorem box36647_7_gram70_run : box36647_7_gram69_left.bind (run row36647Orientation.signs 11 0x32103120a452426542512165615421a6619495649154) = box36647_7_gram70_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x32103120a452426542512165615421a6619495649154 box36647_7_gram70_run0_eq (box36647_7_gram70_run8_eq)

private def box36647_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram70_run8 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram70_left : Option (Grid 11) := box36647_7_gram70_leftRows.map Grid.ofRows
private theorem box36647_7_gram70_left_eq : splitChild? row36647Orientation.signs box36647_7_gram70_run8 0 0 4 6 (-172313925735363) false = box36647_7_gram70_left := by decide +kernel

private def box36647_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram70_run8 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram70_right : Option (Grid 11) := box36647_7_gram70_rightRows.map Grid.ofRows
private theorem box36647_7_gram70_right_eq : splitChild? row36647Orientation.signs box36647_7_gram70_run8 0 0 4 6 (-172313925735363) true = box36647_7_gram70_right := by decide +kernel

private def box36647_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram70_left.bind (run row36647Orientation.signs 8 0x904192a6a96498649154a0626052405150217495a46586949564))).map Grid.toRows)
private def box36647_7_gram71_run0 : Option (Grid 11) := box36647_7_gram71_run0Rows.map Grid.ofRows
private theorem box36647_7_gram71_run0_eq : (box36647_7_gram70_left.bind (run row36647Orientation.signs 8 0x904192a6a96498649154a0626052405150217495a46586949564)) = box36647_7_gram71_run0 := by decide +kernel

private def box36647_7_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram71_run0.bind (run row36647Orientation.signs 5 0x904192a6a96498649154))).map Grid.toRows)
private def box36647_7_gram71_run8 : Option (Grid 11) := box36647_7_gram71_run8Rows.map Grid.ofRows
private theorem box36647_7_gram71_run8_eq : (box36647_7_gram71_run0.bind (run row36647Orientation.signs 5 0x904192a6a96498649154)) = box36647_7_gram71_run8 := by decide +kernel

private theorem box36647_7_gram71_run : box36647_7_gram70_left.bind (run row36647Orientation.signs 13 0x904192a6a96498649154a0626052405150217495a46586949564) = box36647_7_gram71_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x904192a6a96498649154a0626052405150217495a46586949564 box36647_7_gram71_run0_eq (box36647_7_gram71_run8_eq)

private def box36647_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram71_run8 0 0 4 5 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram71_left : Option (Grid 11) := box36647_7_gram71_leftRows.map Grid.ofRows
private theorem box36647_7_gram71_left_eq : splitChild? row36647Orientation.signs box36647_7_gram71_run8 0 0 4 5 (58271646482075) false = box36647_7_gram71_left := by decide +kernel

private def box36647_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram71_run8 0 0 4 5 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram71_right : Option (Grid 11) := box36647_7_gram71_rightRows.map Grid.ofRows
private theorem box36647_7_gram71_right_eq : splitChild? row36647Orientation.signs box36647_7_gram71_run8 0 0 4 5 (58271646482075) true = box36647_7_gram71_right := by decide +kernel

private def box36647_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram71_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165216586a4956492547254615474924251))).map Grid.toRows)
private def box36647_7_gram72_run0 : Option (Grid 11) := box36647_7_gram72_run0Rows.map Grid.ofRows
private theorem box36647_7_gram72_run0_eq : (box36647_7_gram71_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165216586a4956492547254615474924251)) = box36647_7_gram72_run0 := by decide +kernel

private def box36647_7_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram72_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165))).map Grid.toRows)
private def box36647_7_gram72_run8 : Option (Grid 11) := box36647_7_gram72_run8Rows.map Grid.ofRows
private theorem box36647_7_gram72_run8_eq : (box36647_7_gram72_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165)) = box36647_7_gram72_run8 := by decide +kernel

private def box36647_7_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram72_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a9649864925472549154))).map Grid.toRows)
private def box36647_7_gram72_run16 : Option (Grid 11) := box36647_7_gram72_run16Rows.map Grid.ofRows
private theorem box36647_7_gram72_run16_eq : (box36647_7_gram72_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a9649864925472549154)) = box36647_7_gram72_run16 := by decide +kernel

private def box36647_7_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram72_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a1))).map Grid.toRows)
private def box36647_7_gram72_run24 : Option (Grid 11) := box36647_7_gram72_run24Rows.map Grid.ofRows
private theorem box36647_7_gram72_run24_eq : (box36647_7_gram72_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a1)) = box36647_7_gram72_run24 := by decide +kernel

private def box36647_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram72_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154))).map Grid.toRows)
private def box36647_7_gram72_run32 : Option (Grid 11) := box36647_7_gram72_run32Rows.map Grid.ofRows
private theorem box36647_7_gram72_run32_eq : (box36647_7_gram72_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154)) = box36647_7_gram72_run32 := by decide +kernel

private def box36647_7_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram72_run32.bind (run row36647Orientation.signs 7 0x40a990a840a8a0988073a0629842))).map Grid.toRows)
private def box36647_7_gram72_run40 : Option (Grid 11) := box36647_7_gram72_run40Rows.map Grid.ofRows
private theorem box36647_7_gram72_run40_eq : (box36647_7_gram72_run32.bind (run row36647Orientation.signs 7 0x40a990a840a8a0988073a0629842)) = box36647_7_gram72_run40 := by decide +kernel

private theorem box36647_7_gram72_run : box36647_7_gram71_left.bind (run row36647Orientation.signs 47 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165216586a4956492547254615474924251) = box36647_7_gram72_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165216586a4956492547254615474924251 box36647_7_gram72_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165 box36647_7_gram72_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a9649864925472549154 box36647_7_gram72_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a1 box36647_7_gram72_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154 box36647_7_gram72_run32_eq (box36647_7_gram72_run40_eq)))))

def box36647_7_gram72 : Tree 11 := .close 47 0x40a990a840a8a0988073a0629842874270a160a1a75180a9a76576547154708382737492a0629842874290a160a182a982a686a4a96498649254725491547492a062605260515021a4654265a165216586a4956492547254615474924251
private theorem box36647_7_gram72_checked : box36647_7_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram72_run (by decide +kernel)

private def box36647_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram71_right.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265a1652165956472549154615474924251))).map Grid.toRows)
private def box36647_7_gram73_run0 : Option (Grid 11) := box36647_7_gram73_run0Rows.map Grid.ofRows
private theorem box36647_7_gram73_run0_eq : (box36647_7_gram71_right.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265a1652165956472549154615474924251)) = box36647_7_gram73_run0 := by decide +kernel

private def box36647_7_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram73_run0.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265))).map Grid.toRows)
private def box36647_7_gram73_run8 : Option (Grid 11) := box36647_7_gram73_run8Rows.map Grid.ofRows
private theorem box36647_7_gram73_run8_eq : (box36647_7_gram73_run0.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265)) = box36647_7_gram73_run8 := by decide +kernel

private def box36647_7_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram73_run8.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492))).map Grid.toRows)
private def box36647_7_gram73_run16 : Option (Grid 11) := box36647_7_gram73_run16Rows.map Grid.ofRows
private theorem box36647_7_gram73_run16_eq : (box36647_7_gram73_run8.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492)) = box36647_7_gram73_run16 := by decide +kernel

private def box36647_7_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram73_run16.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6))).map Grid.toRows)
private def box36647_7_gram73_run24 : Option (Grid 11) := box36647_7_gram73_run24Rows.map Grid.ofRows
private theorem box36647_7_gram73_run24_eq : (box36647_7_gram73_run16.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6)) = box36647_7_gram73_run24 := by decide +kernel

private def box36647_7_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram73_run24.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062))).map Grid.toRows)
private def box36647_7_gram73_run32 : Option (Grid 11) := box36647_7_gram73_run32Rows.map Grid.ofRows
private theorem box36647_7_gram73_run32_eq : (box36647_7_gram73_run24.bind (run row36647Orientation.signs 8 0x807387428041704140a87254715480737492a062)) = box36647_7_gram73_run32 := by decide +kernel

private def box36647_7_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram73_run32.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_7_gram73_run40 : Option (Grid 11) := box36647_7_gram73_run40Rows.map Grid.ofRows
private theorem box36647_7_gram73_run40_eq : (box36647_7_gram73_run32.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_7_gram73_run40 := by decide +kernel

private theorem box36647_7_gram73_run : box36647_7_gram71_right.bind (run row36647Orientation.signs 42 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265a1652165956472549154615474924251) = box36647_7_gram73_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265a1652165956472549154615474924251 box36647_7_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265 box36647_7_gram73_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492 box36647_7_gram73_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6 box36647_7_gram73_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x807387428041704140a87254715480737492a062 box36647_7_gram73_run32_eq (box36647_7_gram73_run40_eq)))))

def box36647_7_gram73 : Tree 11 := .close 42 0x807387428041704140a87254715480737492a062874270a160a1a75182a980a982a681a6a76586a4a96476549254725471547492a062605290a160515021a46592654265a1652165956472549154615474924251
private theorem box36647_7_gram73_checked : box36647_7_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram73_run (by decide +kernel)

def box36647_7_gram71 : Tree 11 := .split 13 0x904192a6a96498649154a0626052405150217495a46586949564 4 5 (58271646482075) box36647_7_gram72 box36647_7_gram73
private theorem box36647_7_gram71_checked : box36647_7_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram71_run box36647_7_gram71_left_eq box36647_7_gram71_right_eq box36647_7_gram72_checked box36647_7_gram73_checked

private def box36647_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram70_right.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a46542652165819498649164915461545461))).map Grid.toRows)
private def box36647_7_gram74_run0 : Option (Grid 11) := box36647_7_gram74_run0Rows.map Grid.ofRows
private theorem box36647_7_gram74_run0_eq : (box36647_7_gram70_right.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a46542652165819498649164915461545461)) = box36647_7_gram74_run0 := by decide +kernel

private def box36647_7_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram74_run0.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a465))).map Grid.toRows)
private def box36647_7_gram74_run8 : Option (Grid 11) := box36647_7_gram74_run8Rows.map Grid.ofRows
private theorem box36647_7_gram74_run8_eq : (box36647_7_gram74_run0.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a465)) = box36647_7_gram74_run8 := by decide +kernel

private def box36647_7_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram74_run8.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a461))).map Grid.toRows)
private def box36647_7_gram74_run16 : Option (Grid 11) := box36647_7_gram74_run16Rows.map Grid.ofRows
private theorem box36647_7_gram74_run16_eq : (box36647_7_gram74_run8.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a461)) = box36647_7_gram74_run16 := by decide +kernel

private def box36647_7_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram74_run16.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a964))).map Grid.toRows)
private def box36647_7_gram74_run24 : Option (Grid 11) := box36647_7_gram74_run24Rows.map Grid.ofRows
private theorem box36647_7_gram74_run24_eq : (box36647_7_gram74_run16.bind (run row36647Orientation.signs 8 0x70437492439243829372425140517021327082a943a8a964)) = box36647_7_gram74_run24 := by decide +kernel

private def box36647_7_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram74_run24.bind (run row36647Orientation.signs 4 0x7043749243924382))).map Grid.toRows)
private def box36647_7_gram74_run32 : Option (Grid 11) := box36647_7_gram74_run32Rows.map Grid.ofRows
private theorem box36647_7_gram74_run32_eq : (box36647_7_gram74_run24.bind (run row36647Orientation.signs 4 0x7043749243924382)) = box36647_7_gram74_run32 := by decide +kernel

private theorem box36647_7_gram74_run : box36647_7_gram70_right.bind (run row36647Orientation.signs 36 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a46542652165819498649164915461545461) = box36647_7_gram74_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a46542652165819498649164915461545461 box36647_7_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a465 box36647_7_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a461 box36647_7_gram74_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x70437492439243829372425140517021327082a943a8a964 box36647_7_gram74_run24_eq (box36647_7_gram74_run32_eq))))

def box36647_7_gram74 : Tree 11 := .close 36 0x70437492439243829372425140517021327082a943a8a96498649264725471547054749286a1a4615461645192514251405195415021a46542652165819498649164915461545461
private theorem box36647_7_gram74_checked : box36647_7_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram74_run (by decide +kernel)

def box36647_7_gram70 : Tree 11 := .split 11 0x32103120a452426542512165615421a6619495649154 4 6 (-172313925735363) box36647_7_gram71 box36647_7_gram74
private theorem box36647_7_gram70_checked : box36647_7_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram70_run box36647_7_gram70_left_eq box36647_7_gram70_right_eq box36647_7_gram71_checked box36647_7_gram74_checked

private def box36647_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram69_right.bind (run row36647Orientation.signs 8 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a452605264514251605150212165615421a661949154))).map Grid.toRows)
private def box36647_7_gram75_run0 : Option (Grid 11) := box36647_7_gram75_run0Rows.map Grid.ofRows
private theorem box36647_7_gram75_run0_eq : (box36647_7_gram69_right.bind (run row36647Orientation.signs 8 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a452605264514251605150212165615421a661949154)) = box36647_7_gram75_run0 := by decide +kernel

private def box36647_7_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram75_run0.bind (run row36647Orientation.signs 8 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a45260526451))).map Grid.toRows)
private def box36647_7_gram75_run8 : Option (Grid 11) := box36647_7_gram75_run8Rows.map Grid.ofRows
private theorem box36647_7_gram75_run8_eq : (box36647_7_gram75_run0.bind (run row36647Orientation.signs 8 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a45260526451)) = box36647_7_gram75_run8 := by decide +kernel

private def box36647_7_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram75_run8.bind (run row36647Orientation.signs 8 0xa465a062605260a1645150219154a06260a1a165))).map Grid.toRows)
private def box36647_7_gram75_run16 : Option (Grid 11) := box36647_7_gram75_run16Rows.map Grid.ofRows
private theorem box36647_7_gram75_run16_eq : (box36647_7_gram75_run8.bind (run row36647Orientation.signs 8 0xa465a062605260a1645150219154a06260a1a165)) = box36647_7_gram75_run16 := by decide +kernel

private def box36647_7_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram75_run16.bind (run row36647Orientation.signs 2 0xa465a062))).map Grid.toRows)
private def box36647_7_gram75_run24 : Option (Grid 11) := box36647_7_gram75_run24Rows.map Grid.ofRows
private theorem box36647_7_gram75_run24_eq : (box36647_7_gram75_run16.bind (run row36647Orientation.signs 2 0xa465a062)) = box36647_7_gram75_run24 := by decide +kernel

private theorem box36647_7_gram75_run : box36647_7_gram69_right.bind (run row36647Orientation.signs 26 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a452605264514251605150212165615421a661949154) = box36647_7_gram75_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a452605264514251605150212165615421a661949154 box36647_7_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a45260526451 box36647_7_gram75_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa465a062605260a1645150219154a06260a1a165 box36647_7_gram75_run16_eq (box36647_7_gram75_run24_eq)))

private def box36647_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram75_run24 0 0 4 6 (-182258252882169) false).map Grid.toRows)
private def box36647_7_gram75_left : Option (Grid 11) := box36647_7_gram75_leftRows.map Grid.ofRows
private theorem box36647_7_gram75_left_eq : splitChild? row36647Orientation.signs box36647_7_gram75_run24 0 0 4 6 (-182258252882169) false = box36647_7_gram75_left := by decide +kernel

private def box36647_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram75_run24 0 0 4 6 (-182258252882169) true).map Grid.toRows)
private def box36647_7_gram75_right : Option (Grid 11) := box36647_7_gram75_rightRows.map Grid.ofRows
private theorem box36647_7_gram75_right_eq : splitChild? row36647Orientation.signs box36647_7_gram75_run24 0 0 4 6 (-182258252882169) true = box36647_7_gram75_right := by decide +kernel

private def box36647_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram75_left.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465a16521658694a96495646154a06260a1))).map Grid.toRows)
private def box36647_7_gram76_run0 : Option (Grid 11) := box36647_7_gram76_run0Rows.map Grid.ofRows
private theorem box36647_7_gram76_run0_eq : (box36647_7_gram75_left.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465a16521658694a96495646154a06260a1)) = box36647_7_gram76_run0 := by decide +kernel

private def box36647_7_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram76_run0.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465))).map Grid.toRows)
private def box36647_7_gram76_run8 : Option (Grid 11) := box36647_7_gram76_run8Rows.map Grid.ofRows
private theorem box36647_7_gram76_run8_eq : (box36647_7_gram76_run0.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465)) = box36647_7_gram76_run8 := by decide +kernel

private def box36647_7_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram76_run8.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492))).map Grid.toRows)
private def box36647_7_gram76_run16 : Option (Grid 11) := box36647_7_gram76_run16Rows.map Grid.ofRows
private theorem box36647_7_gram76_run16_eq : (box36647_7_gram76_run8.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492)) = box36647_7_gram76_run16 := by decide +kernel

private def box36647_7_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram76_run16.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a9))).map Grid.toRows)
private def box36647_7_gram76_run24 : Option (Grid 11) := box36647_7_gram76_run24Rows.map Grid.ofRows
private theorem box36647_7_gram76_run24_eq : (box36647_7_gram76_run16.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a9)) = box36647_7_gram76_run24 := by decide +kernel

private def box36647_7_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram76_run24.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a8986471547083))).map Grid.toRows)
private def box36647_7_gram76_run32 : Option (Grid 11) := box36647_7_gram76_run32Rows.map Grid.ofRows
private theorem box36647_7_gram76_run32_eq : (box36647_7_gram76_run24.bind (run row36647Orientation.signs 8 0x7210716576947083874274517021712082a980a990a8986471547083)) = box36647_7_gram76_run32 := by decide +kernel

private def box36647_7_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram76_run32.bind (run row36647Orientation.signs 6 0x721071657694708387427451))).map Grid.toRows)
private def box36647_7_gram76_run40 : Option (Grid 11) := box36647_7_gram76_run40Rows.map Grid.ofRows
private theorem box36647_7_gram76_run40_eq : (box36647_7_gram76_run32.bind (run row36647Orientation.signs 6 0x721071657694708387427451)) = box36647_7_gram76_run40 := by decide +kernel

private theorem box36647_7_gram76_run : box36647_7_gram75_left.bind (run row36647Orientation.signs 46 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465a16521658694a96495646154a06260a1) = box36647_7_gram76_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465a16521658694a96495646154a06260a1 box36647_7_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465 box36647_7_gram76_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492 box36647_7_gram76_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a9 box36647_7_gram76_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x7210716576947083874274517021712082a980a990a8986471547083 box36647_7_gram76_run32_eq (box36647_7_gram76_run40_eq)))))

def box36647_7_gram76 : Tree 11 := .close 46 0x7210716576947083874274517021712082a980a990a898647154708380737492a062874290a160a1702182a980a992a686a4a9649864915471547492a062605290a160a1502192a642a6a465a16521658694a96495646154a06260a1
private theorem box36647_7_gram76_checked : box36647_7_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram76_run (by decide +kernel)

private def box36647_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram75_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_7_gram77_run0 : Option (Grid 11) := box36647_7_gram77_run0Rows.map Grid.ofRows
private theorem box36647_7_gram77_run0_eq : (box36647_7_gram75_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_7_gram77_run0 := by decide +kernel

private theorem box36647_7_gram77_run : box36647_7_gram75_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_7_gram77_run0 :=
  box36647_7_gram77_run0_eq

def box36647_7_gram77 : Tree 11 := .close 1 0x6541
private theorem box36647_7_gram77_checked : box36647_7_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram77_run (by decide +kernel)

def box36647_7_gram75 : Tree 11 := .split 26 0xa465a062605260a1645150219154a06260a1a165216595646154a0629062a452605264514251605150212165615421a661949154 4 6 (-182258252882169) box36647_7_gram76 box36647_7_gram77
private theorem box36647_7_gram75_checked : box36647_7_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram75_run box36647_7_gram75_left_eq box36647_7_gram75_right_eq box36647_7_gram76_checked box36647_7_gram77_checked

def box36647_7_gram69 : Tree 11 := .split 10 0x65a2a26565a2a26565a2a26565a261a5a2659564 4 5 (70943010843551) box36647_7_gram70 box36647_7_gram75
theorem box36647_7_gram69_checked : box36647_7_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram68_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram69_run box36647_7_gram69_left_eq box36647_7_gram69_right_eq box36647_7_gram70_checked box36647_7_gram75_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

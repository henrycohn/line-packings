module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram176_left.bind (run row36647Orientation.signs 3 0x216521a66154))).map Grid.toRows)
private def box36647_13_gram177_run0 : Option (Grid 11) := box36647_13_gram177_run0Rows.map Grid.ofRows
private theorem box36647_13_gram177_run0_eq : (box36647_13_gram176_left.bind (run row36647Orientation.signs 3 0x216521a66154)) = box36647_13_gram177_run0 := by decide +kernel

private theorem box36647_13_gram177_run : box36647_13_gram176_left.bind (run row36647Orientation.signs 3 0x216521a66154) = box36647_13_gram177_run0 :=
  box36647_13_gram177_run0_eq

private def box36647_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram177_run0 0 0 4 5 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram177_left : Option (Grid 11) := box36647_13_gram177_leftRows.map Grid.ofRows
private theorem box36647_13_gram177_left_eq : splitChild? row36647Orientation.signs box36647_13_gram177_run0 0 0 4 5 (64079977208826) false = box36647_13_gram177_left := by decide +kernel

private def box36647_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram177_run0 0 0 4 5 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram177_right : Option (Grid 11) := box36647_13_gram177_rightRows.map Grid.ofRows
private theorem box36647_13_gram177_right_eq : splitChild? row36647Orientation.signs box36647_13_gram177_run0 0 0 4 5 (64079977208826) true = box36647_13_gram177_right := by decide +kernel

private def box36647_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram177_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram178_run0 : Option (Grid 11) := box36647_13_gram178_run0Rows.map Grid.ofRows
private theorem box36647_13_gram178_run0_eq : (box36647_13_gram177_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram178_run0 := by decide +kernel

private theorem box36647_13_gram178_run : box36647_13_gram177_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_13_gram178_run0 :=
  box36647_13_gram178_run0_eq

private def box36647_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram178_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram178_left : Option (Grid 11) := box36647_13_gram178_leftRows.map Grid.ofRows
private theorem box36647_13_gram178_left_eq : splitChild? row36647Orientation.signs box36647_13_gram178_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram178_left := by decide +kernel

private def box36647_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram178_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram178_right : Option (Grid 11) := box36647_13_gram178_rightRows.map Grid.ofRows
private theorem box36647_13_gram178_right_eq : splitChild? row36647Orientation.signs box36647_13_gram178_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram178_right := by decide +kernel

private def box36647_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram178_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_13_gram179_run0 : Option (Grid 11) := box36647_13_gram179_run0Rows.map Grid.ofRows
private theorem box36647_13_gram179_run0_eq : (box36647_13_gram178_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_13_gram179_run0 := by decide +kernel

private theorem box36647_13_gram179_run : box36647_13_gram178_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_13_gram179_run0 :=
  box36647_13_gram179_run0_eq

private def box36647_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram179_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram179_left : Option (Grid 11) := box36647_13_gram179_leftRows.map Grid.ofRows
private theorem box36647_13_gram179_left_eq : splitChild? row36647Orientation.signs box36647_13_gram179_run0 0 0 5 6 (64079977208826) false = box36647_13_gram179_left := by decide +kernel

private def box36647_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram179_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram179_right : Option (Grid 11) := box36647_13_gram179_rightRows.map Grid.ofRows
private theorem box36647_13_gram179_right_eq : splitChild? row36647Orientation.signs box36647_13_gram179_run0 0 0 5 6 (64079977208826) true = box36647_13_gram179_right := by decide +kernel

private def box36647_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram179_left.bind (run row36647Orientation.signs 8 0x72549864749290a1904186a4a96492549154a0626052405150217495a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_13_gram180_run0 : Option (Grid 11) := box36647_13_gram180_run0Rows.map Grid.ofRows
private theorem box36647_13_gram180_run0_eq : (box36647_13_gram179_left.bind (run row36647Orientation.signs 8 0x72549864749290a1904186a4a96492549154a0626052405150217495a465a2654265a165216595646154)) = box36647_13_gram180_run0 := by decide +kernel

private def box36647_13_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram180_run0.bind (run row36647Orientation.signs 8 0x72549864749290a1904186a4a96492549154a062605240515021))).map Grid.toRows)
private def box36647_13_gram180_run8 : Option (Grid 11) := box36647_13_gram180_run8Rows.map Grid.ofRows
private theorem box36647_13_gram180_run8_eq : (box36647_13_gram180_run0.bind (run row36647Orientation.signs 8 0x72549864749290a1904186a4a96492549154a062605240515021)) = box36647_13_gram180_run8 := by decide +kernel

private def box36647_13_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram180_run8.bind (run row36647Orientation.signs 5 0x72549864749290a19041))).map Grid.toRows)
private def box36647_13_gram180_run16 : Option (Grid 11) := box36647_13_gram180_run16Rows.map Grid.ofRows
private theorem box36647_13_gram180_run16_eq : (box36647_13_gram180_run8.bind (run row36647Orientation.signs 5 0x72549864749290a19041)) = box36647_13_gram180_run16 := by decide +kernel

private theorem box36647_13_gram180_run : box36647_13_gram179_left.bind (run row36647Orientation.signs 21 0x72549864749290a1904186a4a96492549154a0626052405150217495a465a2654265a165216595646154) = box36647_13_gram180_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x72549864749290a1904186a4a96492549154a0626052405150217495a465a2654265a165216595646154 box36647_13_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x72549864749290a1904186a4a96492549154a062605240515021 box36647_13_gram180_run8_eq (box36647_13_gram180_run16_eq))

private def box36647_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram180_run16 0 0 4 5 (57891074134032) false).map Grid.toRows)
private def box36647_13_gram180_left : Option (Grid 11) := box36647_13_gram180_leftRows.map Grid.ofRows
private theorem box36647_13_gram180_left_eq : splitChild? row36647Orientation.signs box36647_13_gram180_run16 0 0 4 5 (57891074134032) false = box36647_13_gram180_left := by decide +kernel

private def box36647_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram180_run16 0 0 4 5 (57891074134032) true).map Grid.toRows)
private def box36647_13_gram180_right : Option (Grid 11) := box36647_13_gram180_rightRows.map Grid.ofRows
private theorem box36647_13_gram180_right_eq : splitChild? row36647Orientation.signs box36647_13_gram180_run16 0 0 4 5 (57891074134032) true = box36647_13_gram180_right := by decide +kernel

private def box36647_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram180_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a46542659564925472546154749242514051))).map Grid.toRows)
private def box36647_13_gram181_run0 : Option (Grid 11) := box36647_13_gram181_run0Rows.map Grid.ofRows
private theorem box36647_13_gram181_run0_eq : (box36647_13_gram180_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a46542659564925472546154749242514051)) = box36647_13_gram181_run0 := by decide +kernel

private def box36647_13_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram181_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a465))).map Grid.toRows)
private def box36647_13_gram181_run8 : Option (Grid 11) := box36647_13_gram181_run8Rows.map Grid.ofRows
private theorem box36647_13_gram181_run8_eq : (box36647_13_gram181_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a465)) = box36647_13_gram181_run8 := by decide +kernel

private def box36647_13_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram181_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929072874290a182a9a96492547254))).map Grid.toRows)
private def box36647_13_gram181_run16 : Option (Grid 11) := box36647_13_gram181_run16Rows.map Grid.ofRows
private theorem box36647_13_gram181_run16_eq : (box36647_13_gram181_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280929072874290a182a9a96492547254)) = box36647_13_gram181_run16 := by decide +kernel

private def box36647_13_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram181_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492))).map Grid.toRows)
private def box36647_13_gram181_run24 : Option (Grid 11) := box36647_13_gram181_run24Rows.map Grid.ofRows
private theorem box36647_13_gram181_run24_eq : (box36647_13_gram181_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492)) = box36647_13_gram181_run24 := by decide +kernel

private theorem box36647_13_gram181_run : box36647_13_gram180_left.bind (run row36647Orientation.signs 29 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a46542659564925472546154749242514051) = box36647_13_gram181_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a46542659564925472546154749242514051 box36647_13_gram181_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a465 box36647_13_gram181_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x7210725471547083749280929072874290a182a9a96492547254 box36647_13_gram181_run16_eq (box36647_13_gram181_run24_eq)))

def box36647_13_gram181 : Tree 11 := .close 29 0x7210725471547083749280929072874290a182a9a964925472549154708374928742804182a981a6a46542659564925472546154749242514051
private theorem box36647_13_gram181_checked : box36647_13_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram180_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram181_run (by decide +kernel)

private def box36647_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram180_right.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a46542659564925472547492a062605250424251))).map Grid.toRows)
private def box36647_13_gram182_run0 : Option (Grid 11) := box36647_13_gram182_run0Rows.map Grid.ofRows
private theorem box36647_13_gram182_run0_eq : (box36647_13_gram180_right.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a46542659564925472547492a062605250424251)) = box36647_13_gram182_run0 := by decide +kernel

private def box36647_13_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram182_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a4654265))).map Grid.toRows)
private def box36647_13_gram182_run8 : Option (Grid 11) := box36647_13_gram182_run8Rows.map Grid.ofRows
private theorem box36647_13_gram182_run8_eq : (box36647_13_gram182_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a4654265)) = box36647_13_gram182_run8 := by decide +kernel

private def box36647_13_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram182_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a182a9a96492547254))).map Grid.toRows)
private def box36647_13_gram182_run16 : Option (Grid 11) := box36647_13_gram182_run16Rows.map Grid.ofRows
private theorem box36647_13_gram182_run16_eq : (box36647_13_gram182_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a182a9a96492547254)) = box36647_13_gram182_run16 := by decide +kernel

private def box36647_13_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram182_run16.bind (run row36647Orientation.signs 4 0x7210715470837492))).map Grid.toRows)
private def box36647_13_gram182_run24 : Option (Grid 11) := box36647_13_gram182_run24Rows.map Grid.ofRows
private theorem box36647_13_gram182_run24_eq : (box36647_13_gram182_run16.bind (run row36647Orientation.signs 4 0x7210715470837492)) = box36647_13_gram182_run24 := by decide +kernel

private theorem box36647_13_gram182_run : box36647_13_gram180_right.bind (run row36647Orientation.signs 28 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a46542659564925472547492a062605250424251) = box36647_13_gram182_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a46542659564925472547492a062605250424251 box36647_13_gram182_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a4654265 box36647_13_gram182_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x721071547083749280929072874290a182a9a96492547254 box36647_13_gram182_run16_eq (box36647_13_gram182_run24_eq)))

def box36647_13_gram182 : Tree 11 := .close 28 0x721071547083749280929072874290a182a9a96492547254915470837492874282a980a9a46542659564925472547492a062605250424251
private theorem box36647_13_gram182_checked : box36647_13_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram180_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram182_run (by decide +kernel)

def box36647_13_gram180 : Tree 11 := .split 21 0x72549864749290a1904186a4a96492549154a0626052405150217495a465a2654265a165216595646154 4 5 (57891074134032) box36647_13_gram181 box36647_13_gram182
private theorem box36647_13_gram180_checked : box36647_13_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram179_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram180_run box36647_13_gram180_left_eq box36647_13_gram180_right_eq box36647_13_gram181_checked box36647_13_gram182_checked

private def box36647_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram179_right.bind (run row36647Orientation.signs 8 0x725474927254749285a686a492547495a465a265426595646152))).map Grid.toRows)
private def box36647_13_gram183_run0 : Option (Grid 11) := box36647_13_gram183_run0Rows.map Grid.ofRows
private theorem box36647_13_gram183_run0_eq : (box36647_13_gram179_right.bind (run row36647Orientation.signs 8 0x725474927254749285a686a492547495a465a265426595646152)) = box36647_13_gram183_run0 := by decide +kernel

private def box36647_13_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram183_run0.bind (run row36647Orientation.signs 5 0x725474927254749285a6))).map Grid.toRows)
private def box36647_13_gram183_run8 : Option (Grid 11) := box36647_13_gram183_run8Rows.map Grid.ofRows
private theorem box36647_13_gram183_run8_eq : (box36647_13_gram183_run0.bind (run row36647Orientation.signs 5 0x725474927254749285a6)) = box36647_13_gram183_run8 := by decide +kernel

private theorem box36647_13_gram183_run : box36647_13_gram179_right.bind (run row36647Orientation.signs 13 0x725474927254749285a686a492547495a465a265426595646152) = box36647_13_gram183_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x725474927254749285a686a492547495a465a265426595646152 box36647_13_gram183_run0_eq (box36647_13_gram183_run8_eq)

private def box36647_13_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram183_run8 0 0 4 5 (57891074134032) false).map Grid.toRows)
private def box36647_13_gram183_left : Option (Grid 11) := box36647_13_gram183_leftRows.map Grid.ofRows
private theorem box36647_13_gram183_left_eq : splitChild? row36647Orientation.signs box36647_13_gram183_run8 0 0 4 5 (57891074134032) false = box36647_13_gram183_left := by decide +kernel

private def box36647_13_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram183_run8 0 0 4 5 (57891074134032) true).map Grid.toRows)
private def box36647_13_gram183_right : Option (Grid 11) := box36647_13_gram183_rightRows.map Grid.ofRows
private theorem box36647_13_gram183_right_eq : splitChild? row36647Orientation.signs box36647_13_gram183_run8 0 0 4 5 (57891074134032) true = box36647_13_gram183_right := by decide +kernel

private def box36647_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram183_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a681a67495426521659564856486546154))).map Grid.toRows)
private def box36647_13_gram184_run0 : Option (Grid 11) := box36647_13_gram184_run0Rows.map Grid.ofRows
private theorem box36647_13_gram184_run0_eq : (box36647_13_gram183_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a681a67495426521659564856486546154)) = box36647_13_gram184_run0 := by decide +kernel

private def box36647_13_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram184_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a6))).map Grid.toRows)
private def box36647_13_gram184_run8 : Option (Grid 11) := box36647_13_gram184_run8Rows.map Grid.ofRows
private theorem box36647_13_gram184_run8_eq : (box36647_13_gram184_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a6)) = box36647_13_gram184_run8 := by decide +kernel

private def box36647_13_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram184_run8.bind (run row36647Orientation.signs 6 0x721072547154708374928742))).map Grid.toRows)
private def box36647_13_gram184_run16 : Option (Grid 11) := box36647_13_gram184_run16Rows.map Grid.ofRows
private theorem box36647_13_gram184_run16_eq : (box36647_13_gram184_run8.bind (run row36647Orientation.signs 6 0x721072547154708374928742)) = box36647_13_gram184_run16 := by decide +kernel

private theorem box36647_13_gram184_run : box36647_13_gram183_left.bind (run row36647Orientation.signs 22 0x72107254715470837492874280419254725481544051502185a682a681a67495426521659564856486546154) = box36647_13_gram184_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x72107254715470837492874280419254725481544051502185a682a681a67495426521659564856486546154 box36647_13_gram184_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x72107254715470837492874280419254725481544051502185a682a6 box36647_13_gram184_run8_eq (box36647_13_gram184_run16_eq))

def box36647_13_gram184 : Tree 11 := .close 22 0x72107254715470837492874280419254725481544051502185a682a681a67495426521659564856486546154
private theorem box36647_13_gram184_checked : box36647_13_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram183_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram184_run (by decide +kernel)

private def box36647_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram183_right.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a46542652165956492547254615474924251))).map Grid.toRows)
private def box36647_13_gram185_run0 : Option (Grid 11) := box36647_13_gram185_run0Rows.map Grid.ofRows
private theorem box36647_13_gram185_run0_eq : (box36647_13_gram183_right.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a46542652165956492547254615474924251)) = box36647_13_gram185_run0 := by decide +kernel

private def box36647_13_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram185_run0.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a465))).map Grid.toRows)
private def box36647_13_gram185_run8 : Option (Grid 11) := box36647_13_gram185_run8Rows.map Grid.ofRows
private theorem box36647_13_gram185_run8_eq : (box36647_13_gram185_run0.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a465)) = box36647_13_gram185_run8 := by decide +kernel

private def box36647_13_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram185_run8.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254))).map Grid.toRows)
private def box36647_13_gram185_run16 : Option (Grid 11) := box36647_13_gram185_run16Rows.map Grid.ofRows
private theorem box36647_13_gram185_run16_eq : (box36647_13_gram185_run8.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254)) = box36647_13_gram185_run16 := by decide +kernel

private def box36647_13_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram185_run16.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a9986476547254715470547083827374928742))).map Grid.toRows)
private def box36647_13_gram185_run24 : Option (Grid 11) := box36647_13_gram185_run24Rows.map Grid.ofRows
private theorem box36647_13_gram185_run24_eq : (box36647_13_gram185_run16.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a9986476547254715470547083827374928742)) = box36647_13_gram185_run24 := by decide +kernel

private def box36647_13_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram185_run24.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864))).map Grid.toRows)
private def box36647_13_gram185_run32 : Option (Grid 11) := box36647_13_gram185_run32Rows.map Grid.ofRows
private theorem box36647_13_gram185_run32_eq : (box36647_13_gram185_run24.bind (run row36647Orientation.signs 8 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864)) = box36647_13_gram185_run32 := by decide +kernel

private def box36647_13_gram185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram185_run32.bind (run row36647Orientation.signs 8 0xa098a075a7657694508450747654708380737492809290724072))).map Grid.toRows)
private def box36647_13_gram185_run40 : Option (Grid 11) := box36647_13_gram185_run40Rows.map Grid.ofRows
private theorem box36647_13_gram185_run40_eq : (box36647_13_gram185_run32.bind (run row36647Orientation.signs 8 0xa098a075a7657694508450747654708380737492809290724072)) = box36647_13_gram185_run40 := by decide +kernel

private def box36647_13_gram185_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram185_run40.bind (run row36647Orientation.signs 5 0xa098a075a76576945084))).map Grid.toRows)
private def box36647_13_gram185_run48 : Option (Grid 11) := box36647_13_gram185_run48Rows.map Grid.ofRows
private theorem box36647_13_gram185_run48_eq : (box36647_13_gram185_run40.bind (run row36647Orientation.signs 5 0xa098a075a76576945084)) = box36647_13_gram185_run48 := by decide +kernel

private theorem box36647_13_gram185_run : box36647_13_gram183_right.bind (run row36647Orientation.signs 53 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a46542652165956492547254615474924251) = box36647_13_gram185_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a46542652165956492547254615474924251 box36647_13_gram185_run0_eq (run_from_eq row36647Orientation.signs 8 37 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a465 box36647_13_gram185_run8_eq (run_from_eq row36647Orientation.signs 8 29 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254 box36647_13_gram185_run16_eq (run_from_eq row36647Orientation.signs 8 21 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a9986476547254715470547083827374928742 box36647_13_gram185_run24_eq (run_from_eq row36647Orientation.signs 8 13 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864 box36647_13_gram185_run32_eq (run_from_eq row36647Orientation.signs 8 5 0xa098a075a7657694508450747654708380737492809290724072 box36647_13_gram185_run40_eq (box36647_13_gram185_run48_eq))))))

def box36647_13_gram185 : Tree 11 := .close 53 0xa098a075a76576945084507476547083807374928092907240728742a761745190417021712082a99864765472547154705470838273749287424051804185a682a681a686a4a9649254725491547492a052504240515021a46542652165956492547254615474924251
private theorem box36647_13_gram185_checked : box36647_13_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram183_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram185_run (by decide +kernel)

def box36647_13_gram183 : Tree 11 := .split 13 0x725474927254749285a686a492547495a465a265426595646152 4 5 (57891074134032) box36647_13_gram184 box36647_13_gram185
private theorem box36647_13_gram183_checked : box36647_13_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram179_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram183_run box36647_13_gram183_left_eq box36647_13_gram183_right_eq box36647_13_gram184_checked box36647_13_gram185_checked

def box36647_13_gram179 : Tree 11 := .split 1 0x8694 5 6 (64079977208826) box36647_13_gram180 box36647_13_gram183
private theorem box36647_13_gram179_checked : box36647_13_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram178_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram179_run box36647_13_gram179_left_eq box36647_13_gram179_right_eq box36647_13_gram180_checked box36647_13_gram183_checked

private def box36647_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram178_right.bind (run row36647Orientation.signs 7 0x7254749292547495426598649564))).map Grid.toRows)
private def box36647_13_gram186_run0 : Option (Grid 11) := box36647_13_gram186_run0Rows.map Grid.ofRows
private theorem box36647_13_gram186_run0_eq : (box36647_13_gram178_right.bind (run row36647Orientation.signs 7 0x7254749292547495426598649564)) = box36647_13_gram186_run0 := by decide +kernel

private theorem box36647_13_gram186_run : box36647_13_gram178_right.bind (run row36647Orientation.signs 7 0x7254749292547495426598649564) = box36647_13_gram186_run0 :=
  box36647_13_gram186_run0_eq

private def box36647_13_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram186_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram186_left : Option (Grid 11) := box36647_13_gram186_leftRows.map Grid.ofRows
private theorem box36647_13_gram186_left_eq : splitChild? row36647Orientation.signs box36647_13_gram186_run0 0 0 5 6 (64079977208826) false = box36647_13_gram186_left := by decide +kernel

private def box36647_13_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram186_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram186_right : Option (Grid 11) := box36647_13_gram186_rightRows.map Grid.ofRows
private theorem box36647_13_gram186_right_eq : splitChild? row36647Orientation.signs box36647_13_gram186_run0 0 0 5 6 (64079977208826) true = box36647_13_gram186_right := by decide +kernel

private def box36647_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram186_left.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_13_gram187_run0 : Option (Grid 11) := box36647_13_gram187_run0Rows.map Grid.ofRows
private theorem box36647_13_gram187_run0_eq : (box36647_13_gram186_left.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021a465a2654265a165216595646154)) = box36647_13_gram187_run0 := by decide +kernel

private def box36647_13_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram187_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a062605250424051))).map Grid.toRows)
private def box36647_13_gram187_run8 : Option (Grid 11) := box36647_13_gram187_run8Rows.map Grid.ofRows
private theorem box36647_13_gram187_run8_eq : (box36647_13_gram187_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a062605250424051)) = box36647_13_gram187_run8 := by decide +kernel

private def box36647_13_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram187_run8.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4))).map Grid.toRows)
private def box36647_13_gram187_run16 : Option (Grid 11) := box36647_13_gram187_run16Rows.map Grid.ofRows
private theorem box36647_13_gram187_run16_eq : (box36647_13_gram187_run8.bind (run row36647Orientation.signs 8 0x7210715470837492874282a980a998647254749290a1904186a4)) = box36647_13_gram187_run16 := by decide +kernel

private def box36647_13_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram187_run16.bind (run row36647Orientation.signs 5 0x72107154708374928742))).map Grid.toRows)
private def box36647_13_gram187_run24 : Option (Grid 11) := box36647_13_gram187_run24Rows.map Grid.ofRows
private theorem box36647_13_gram187_run24_eq : (box36647_13_gram187_run16.bind (run row36647Orientation.signs 5 0x72107154708374928742)) = box36647_13_gram187_run24 := by decide +kernel

private theorem box36647_13_gram187_run : box36647_13_gram186_left.bind (run row36647Orientation.signs 29 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021a465a2654265a165216595646154) = box36647_13_gram187_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021a465a2654265a165216595646154 box36647_13_gram187_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a062605250424051 box36647_13_gram187_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x7210715470837492874282a980a998647254749290a1904186a4 box36647_13_gram187_run16_eq (box36647_13_gram187_run24_eq)))

def box36647_13_gram187 : Tree 11 := .close 29 0x7210715470837492874282a980a998647254749290a1904186a4a964925472549154a0626052504240515021a465a2654265a165216595646154
private theorem box36647_13_gram187_checked : box36647_13_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram186_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram187_run (by decide +kernel)

private def box36647_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram186_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465a2654265a16521657254615474926152))).map Grid.toRows)
private def box36647_13_gram188_run0 : Option (Grid 11) := box36647_13_gram188_run0Rows.map Grid.ofRows
private theorem box36647_13_gram188_run0_eq : (box36647_13_gram186_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465a2654265a16521657254615474926152)) = box36647_13_gram188_run0 := by decide +kernel

private def box36647_13_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram188_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465))).map Grid.toRows)
private def box36647_13_gram188_run8 : Option (Grid 11) := box36647_13_gram188_run8Rows.map Grid.ofRows
private theorem box36647_13_gram188_run8_eq : (box36647_13_gram188_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465)) = box36647_13_gram188_run8 := by decide +kernel

private def box36647_13_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram188_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254))).map Grid.toRows)
private def box36647_13_gram188_run16 : Option (Grid 11) := box36647_13_gram188_run16Rows.map Grid.ofRows
private theorem box36647_13_gram188_run16_eq : (box36647_13_gram188_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254)) = box36647_13_gram188_run16 := by decide +kernel

private def box36647_13_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram188_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a15061))).map Grid.toRows)
private def box36647_13_gram188_run24 : Option (Grid 11) := box36647_13_gram188_run24Rows.map Grid.ofRows
private theorem box36647_13_gram188_run24_eq : (box36647_13_gram188_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a15061)) = box36647_13_gram188_run24 := by decide +kernel

private def box36647_13_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram188_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154))).map Grid.toRows)
private def box36647_13_gram188_run32 : Option (Grid 11) := box36647_13_gram188_run32Rows.map Grid.ofRows
private theorem box36647_13_gram188_run32_eq : (box36647_13_gram188_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807390728742702180a971659864765472547154)) = box36647_13_gram188_run32 := by decide +kernel

private def box36647_13_gram188_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram188_run32.bind (run row36647Orientation.signs 6 0x40a990a840a8a09880739072))).map Grid.toRows)
private def box36647_13_gram188_run40 : Option (Grid 11) := box36647_13_gram188_run40Rows.map Grid.ofRows
private theorem box36647_13_gram188_run40_eq : (box36647_13_gram188_run32.bind (run row36647Orientation.signs 6 0x40a990a840a8a09880739072)) = box36647_13_gram188_run40 := by decide +kernel

private theorem box36647_13_gram188_run : box36647_13_gram186_right.bind (run row36647Orientation.signs 46 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465a2654265a16521657254615474926152) = box36647_13_gram188_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465a2654265a16521657254615474926152 box36647_13_gram188_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465 box36647_13_gram188_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254 box36647_13_gram188_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a15061 box36647_13_gram188_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x40a990a840a8a098807390728742702180a971659864765472547154 box36647_13_gram188_run32_eq (box36647_13_gram188_run40_eq)))))

def box36647_13_gram188 : Tree 11 := .close 46 0x40a990a840a8a098807390728742702180a971659864765472547154708382737492a0626052874290a150619041804182a982a681a686a4a9649254725491547492a062605240515021a465a2654265a16521657254615474926152
private theorem box36647_13_gram188_checked : box36647_13_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram186_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram188_run (by decide +kernel)

def box36647_13_gram186 : Tree 11 := .split 7 0x7254749292547495426598649564 5 6 (64079977208826) box36647_13_gram187 box36647_13_gram188
private theorem box36647_13_gram186_checked : box36647_13_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram178_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram186_run box36647_13_gram186_left_eq box36647_13_gram186_right_eq box36647_13_gram187_checked box36647_13_gram188_checked

def box36647_13_gram178 : Tree 11 := .split 1 0x4251 4 6 (-187858038704700) box36647_13_gram179 box36647_13_gram186
private theorem box36647_13_gram178_checked : box36647_13_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram177_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram178_run box36647_13_gram178_left_eq box36647_13_gram178_right_eq box36647_13_gram179_checked box36647_13_gram186_checked

private def box36647_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram177_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram189_run0 : Option (Grid 11) := box36647_13_gram189_run0Rows.map Grid.ofRows
private theorem box36647_13_gram189_run0_eq : (box36647_13_gram177_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram189_run0 := by decide +kernel

private theorem box36647_13_gram189_run : box36647_13_gram177_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_13_gram189_run0 :=
  box36647_13_gram189_run0_eq

private def box36647_13_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram189_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram189_left : Option (Grid 11) := box36647_13_gram189_leftRows.map Grid.ofRows
private theorem box36647_13_gram189_left_eq : splitChild? row36647Orientation.signs box36647_13_gram189_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram189_left := by decide +kernel

private def box36647_13_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram189_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram189_right : Option (Grid 11) := box36647_13_gram189_rightRows.map Grid.ofRows
private theorem box36647_13_gram189_right_eq : splitChild? row36647Orientation.signs box36647_13_gram189_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram189_right := by decide +kernel

private def box36647_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram189_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_13_gram190_run0 : Option (Grid 11) := box36647_13_gram190_run0Rows.map Grid.ofRows
private theorem box36647_13_gram190_run0_eq : (box36647_13_gram189_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_13_gram190_run0 := by decide +kernel

private theorem box36647_13_gram190_run : box36647_13_gram189_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_13_gram190_run0 :=
  box36647_13_gram190_run0_eq

private def box36647_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram190_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram190_left : Option (Grid 11) := box36647_13_gram190_leftRows.map Grid.ofRows
private theorem box36647_13_gram190_left_eq : splitChild? row36647Orientation.signs box36647_13_gram190_run0 0 0 5 6 (64079977208826) false = box36647_13_gram190_left := by decide +kernel

private def box36647_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram190_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram190_right : Option (Grid 11) := box36647_13_gram190_rightRows.map Grid.ofRows
private theorem box36647_13_gram190_right_eq : splitChild? row36647Orientation.signs box36647_13_gram190_run0 0 0 5 6 (64079977208826) true = box36647_13_gram190_right := by decide +kernel

private def box36647_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram190_left.bind (run row36647Orientation.signs 8 0x725474929864904186a4a96492549154405150217495a465a2654265216595646154))).map Grid.toRows)
private def box36647_13_gram191_run0 : Option (Grid 11) := box36647_13_gram191_run0Rows.map Grid.ofRows
private theorem box36647_13_gram191_run0_eq : (box36647_13_gram190_left.bind (run row36647Orientation.signs 8 0x725474929864904186a4a96492549154405150217495a465a2654265216595646154)) = box36647_13_gram191_run0 := by decide +kernel

private def box36647_13_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram191_run0.bind (run row36647Orientation.signs 8 0x725474929864904186a4a964925491544051))).map Grid.toRows)
private def box36647_13_gram191_run8 : Option (Grid 11) := box36647_13_gram191_run8Rows.map Grid.ofRows
private theorem box36647_13_gram191_run8_eq : (box36647_13_gram191_run0.bind (run row36647Orientation.signs 8 0x725474929864904186a4a964925491544051)) = box36647_13_gram191_run8 := by decide +kernel

private def box36647_13_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram191_run8.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_13_gram191_run16 : Option (Grid 11) := box36647_13_gram191_run16Rows.map Grid.ofRows
private theorem box36647_13_gram191_run16_eq : (box36647_13_gram191_run8.bind (run row36647Orientation.signs 1 0x7254)) = box36647_13_gram191_run16 := by decide +kernel

private theorem box36647_13_gram191_run : box36647_13_gram190_left.bind (run row36647Orientation.signs 17 0x725474929864904186a4a96492549154405150217495a465a2654265216595646154) = box36647_13_gram191_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x725474929864904186a4a96492549154405150217495a465a2654265216595646154 box36647_13_gram191_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x725474929864904186a4a964925491544051 box36647_13_gram191_run8_eq (box36647_13_gram191_run16_eq))

private def box36647_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram191_run16 0 0 4 5 (70268880283619) false).map Grid.toRows)
private def box36647_13_gram191_left : Option (Grid 11) := box36647_13_gram191_leftRows.map Grid.ofRows
private theorem box36647_13_gram191_left_eq : splitChild? row36647Orientation.signs box36647_13_gram191_run16 0 0 4 5 (70268880283619) false = box36647_13_gram191_left := by decide +kernel

private def box36647_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram191_run16 0 0 4 5 (70268880283619) true).map Grid.toRows)
private def box36647_13_gram191_right : Option (Grid 11) := box36647_13_gram191_rightRows.map Grid.ofRows
private theorem box36647_13_gram191_right_eq : splitChild? row36647Orientation.signs box36647_13_gram191_run16 0 0 4 5 (70268880283619) true = box36647_13_gram191_right := by decide +kernel

private def box36647_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram191_left.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251))).map Grid.toRows)
private def box36647_13_gram192_run0 : Option (Grid 11) := box36647_13_gram192_run0Rows.map Grid.ofRows
private theorem box36647_13_gram192_run0_eq : (box36647_13_gram191_left.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251)) = box36647_13_gram192_run0 := by decide +kernel

private def box36647_13_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram192_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a165216595649254))).map Grid.toRows)
private def box36647_13_gram192_run8 : Option (Grid 11) := box36647_13_gram192_run8Rows.map Grid.ofRows
private theorem box36647_13_gram192_run8_eq : (box36647_13_gram192_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a165216595649254)) = box36647_13_gram192_run8 := by decide +kernel

private def box36647_13_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram192_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a1))).map Grid.toRows)
private def box36647_13_gram192_run16 : Option (Grid 11) := box36647_13_gram192_run16Rows.map Grid.ofRows
private theorem box36647_13_gram192_run16_eq : (box36647_13_gram192_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a1)) = box36647_13_gram192_run16 := by decide +kernel

private def box36647_13_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram192_run16.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a964))).map Grid.toRows)
private def box36647_13_gram192_run24 : Option (Grid 11) := box36647_13_gram192_run24Rows.map Grid.ofRows
private theorem box36647_13_gram192_run24_eq : (box36647_13_gram192_run16.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9a964)) = box36647_13_gram192_run24 := by decide +kernel

private def box36647_13_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram192_run24.bind (run row36647Orientation.signs 3 0x217071207210))).map Grid.toRows)
private def box36647_13_gram192_run32 : Option (Grid 11) := box36647_13_gram192_run32Rows.map Grid.ofRows
private theorem box36647_13_gram192_run32_eq : (box36647_13_gram192_run24.bind (run row36647Orientation.signs 3 0x217071207210)) = box36647_13_gram192_run32 := by decide +kernel

private theorem box36647_13_gram192_run : box36647_13_gram191_left.bind (run row36647Orientation.signs 35 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251) = box36647_13_gram192_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251 box36647_13_gram192_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a165216595649254 box36647_13_gram192_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a1 box36647_13_gram192_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x2170712072107154708374928742702182a980a9a964 box36647_13_gram192_run24_eq (box36647_13_gram192_run32_eq))))

def box36647_13_gram192 : Tree 11 := .close 35 0x2170712072107154708374928742702182a980a9a9649254725471547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251
private theorem box36647_13_gram192_checked : box36647_13_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram191_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram192_run (by decide +kernel)

private def box36647_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram191_right.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251))).map Grid.toRows)
private def box36647_13_gram193_run0 : Option (Grid 11) := box36647_13_gram193_run0Rows.map Grid.ofRows
private theorem box36647_13_gram193_run0_eq : (box36647_13_gram191_right.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251)) = box36647_13_gram193_run0 := by decide +kernel

private def box36647_13_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram193_run0.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a165216595649254))).map Grid.toRows)
private def box36647_13_gram193_run8 : Option (Grid 11) := box36647_13_gram193_run8Rows.map Grid.ofRows
private theorem box36647_13_gram193_run8_eq : (box36647_13_gram193_run0.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a165216595649254)) = box36647_13_gram193_run8 := by decide +kernel

private def box36647_13_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram193_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a1))).map Grid.toRows)
private def box36647_13_gram193_run16 : Option (Grid 11) := box36647_13_gram193_run16Rows.map Grid.ofRows
private theorem box36647_13_gram193_run16_eq : (box36647_13_gram193_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a1)) = box36647_13_gram193_run16 := by decide +kernel

private def box36647_13_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram193_run16.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9))).map Grid.toRows)
private def box36647_13_gram193_run24 : Option (Grid 11) := box36647_13_gram193_run24Rows.map Grid.ofRows
private theorem box36647_13_gram193_run24_eq : (box36647_13_gram193_run16.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742405182a980a9)) = box36647_13_gram193_run24 := by decide +kernel

private def box36647_13_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram193_run24.bind (run row36647Orientation.signs 3 0x217071207210))).map Grid.toRows)
private def box36647_13_gram193_run32 : Option (Grid 11) := box36647_13_gram193_run32Rows.map Grid.ofRows
private theorem box36647_13_gram193_run32_eq : (box36647_13_gram193_run24.bind (run row36647Orientation.signs 3 0x217071207210)) = box36647_13_gram193_run32 := by decide +kernel

private theorem box36647_13_gram193_run : box36647_13_gram191_right.bind (run row36647Orientation.signs 35 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251) = box36647_13_gram193_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251 box36647_13_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a165216595649254 box36647_13_gram193_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a1 box36647_13_gram193_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x21707120721071547054708374928742405182a980a9 box36647_13_gram193_run24_eq (box36647_13_gram193_run32_eq))))

def box36647_13_gram193 : Tree 11 := .close 35 0x21707120721071547054708374928742405182a980a9a964925472547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251
private theorem box36647_13_gram193_checked : box36647_13_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram191_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram193_run (by decide +kernel)

def box36647_13_gram191 : Tree 11 := .split 17 0x725474929864904186a4a96492549154405150217495a465a2654265216595646154 4 5 (70268880283619) box36647_13_gram192 box36647_13_gram193
private theorem box36647_13_gram191_checked : box36647_13_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram190_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram191_run box36647_13_gram191_left_eq box36647_13_gram191_right_eq box36647_13_gram192_checked box36647_13_gram193_checked

private def box36647_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram190_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_13_gram194_run0 : Option (Grid 11) := box36647_13_gram194_run0Rows.map Grid.ofRows
private theorem box36647_13_gram194_run0_eq : (box36647_13_gram190_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_13_gram194_run0 := by decide +kernel

private theorem box36647_13_gram194_run : box36647_13_gram190_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_13_gram194_run0 :=
  box36647_13_gram194_run0_eq

private def box36647_13_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram194_run0 0 0 4 5 (70268880283619) false).map Grid.toRows)
private def box36647_13_gram194_left : Option (Grid 11) := box36647_13_gram194_leftRows.map Grid.ofRows
private theorem box36647_13_gram194_left_eq : splitChild? row36647Orientation.signs box36647_13_gram194_run0 0 0 4 5 (70268880283619) false = box36647_13_gram194_left := by decide +kernel

private def box36647_13_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram194_run0 0 0 4 5 (70268880283619) true).map Grid.toRows)
private def box36647_13_gram194_right : Option (Grid 11) := box36647_13_gram194_rightRows.map Grid.ofRows
private theorem box36647_13_gram194_right_eq : splitChild? row36647Orientation.signs box36647_13_gram194_run0 0 0 4 5 (70268880283619) true = box36647_13_gram194_right := by decide +kernel

private def box36647_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram194_left.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_13_gram195_run0 : Option (Grid 11) := box36647_13_gram195_run0Rows.map Grid.ofRows
private theorem box36647_13_gram195_run0_eq : (box36647_13_gram194_left.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251)) = box36647_13_gram195_run0 := by decide +kernel

private def box36647_13_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram195_run0.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a062605250424051))).map Grid.toRows)
private def box36647_13_gram195_run8 : Option (Grid 11) := box36647_13_gram195_run8Rows.map Grid.ofRows
private theorem box36647_13_gram195_run8_eq : (box36647_13_gram195_run0.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a062605250424051)) = box36647_13_gram195_run8 := by decide +kernel

private def box36647_13_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram195_run8.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4))).map Grid.toRows)
private def box36647_13_gram195_run16 : Option (Grid 11) := box36647_13_gram195_run16Rows.map Grid.ofRows
private theorem box36647_13_gram195_run16_eq : (box36647_13_gram195_run8.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4)) = box36647_13_gram195_run16 := by decide +kernel

private def box36647_13_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram195_run16.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a99864725471547083))).map Grid.toRows)
private def box36647_13_gram195_run24 : Option (Grid 11) := box36647_13_gram195_run24Rows.map Grid.ofRows
private theorem box36647_13_gram195_run24_eq : (box36647_13_gram195_run16.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a0987083807390728742702182a980a99864725471547083)) = box36647_13_gram195_run24 := by decide +kernel

private def box36647_13_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram195_run24.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a098708380739072))).map Grid.toRows)
private def box36647_13_gram195_run32 : Option (Grid 11) := box36647_13_gram195_run32Rows.map Grid.ofRows
private theorem box36647_13_gram195_run32_eq : (box36647_13_gram195_run24.bind (run row36647Orientation.signs 8 0x7280827087308720821080a990a8a098708380739072)) = box36647_13_gram195_run32 := by decide +kernel

private def box36647_13_gram195_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram195_run32.bind (run row36647Orientation.signs 3 0x728082708730))).map Grid.toRows)
private def box36647_13_gram195_run40 : Option (Grid 11) := box36647_13_gram195_run40Rows.map Grid.ofRows
private theorem box36647_13_gram195_run40_eq : (box36647_13_gram195_run32.bind (run row36647Orientation.signs 3 0x728082708730)) = box36647_13_gram195_run40 := by decide +kernel

private theorem box36647_13_gram195_run : box36647_13_gram194_left.bind (run row36647Orientation.signs 43 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251) = box36647_13_gram195_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251 box36647_13_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a062605250424051 box36647_13_gram195_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4 box36647_13_gram195_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7280827087308720821080a990a8a0987083807390728742702182a980a99864725471547083 box36647_13_gram195_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x7280827087308720821080a990a8a098708380739072 box36647_13_gram195_run32_eq (box36647_13_gram195_run40_eq)))))

def box36647_13_gram195 : Tree 11 := .close 43 0x7280827087308720821080a990a8a0987083807390728742702182a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251
private theorem box36647_13_gram195_checked : box36647_13_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram194_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram195_run (by decide +kernel)

private def box36647_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram194_right.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a06260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_13_gram196_run0 : Option (Grid 11) := box36647_13_gram196_run0Rows.map Grid.ofRows
private theorem box36647_13_gram196_run0_eq : (box36647_13_gram194_right.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a06260525042405150217495a4654265a1652165956461544251)) = box36647_13_gram196_run0 := by decide +kernel

private def box36647_13_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram196_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_13_gram196_run8 : Option (Grid 11) := box36647_13_gram196_run8Rows.map Grid.ofRows
private theorem box36647_13_gram196_run8_eq : (box36647_13_gram196_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a0626052504240515021)) = box36647_13_gram196_run8 := by decide +kernel

private def box36647_13_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram196_run8.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964))).map Grid.toRows)
private def box36647_13_gram196_run16 : Option (Grid 11) := box36647_13_gram196_run16Rows.map Grid.ofRows
private theorem box36647_13_gram196_run16_eq : (box36647_13_gram196_run8.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964)) = box36647_13_gram196_run16 := by decide +kernel

private def box36647_13_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram196_run16.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a9))).map Grid.toRows)
private def box36647_13_gram196_run24 : Option (Grid 11) := box36647_13_gram196_run24Rows.map Grid.ofRows
private theorem box36647_13_gram196_run24_eq : (box36647_13_gram196_run16.bind (run row36647Orientation.signs 8 0x6594957474517120725470547083874282a980a9)) = box36647_13_gram196_run24 := by decide +kernel

private def box36647_13_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram196_run24.bind (run row36647Orientation.signs 2 0x65949574))).map Grid.toRows)
private def box36647_13_gram196_run32 : Option (Grid 11) := box36647_13_gram196_run32Rows.map Grid.ofRows
private theorem box36647_13_gram196_run32_eq : (box36647_13_gram196_run24.bind (run row36647Orientation.signs 2 0x65949574)) = box36647_13_gram196_run32 := by decide +kernel

private theorem box36647_13_gram196_run : box36647_13_gram194_right.bind (run row36647Orientation.signs 34 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a06260525042405150217495a4654265a1652165956461544251) = box36647_13_gram196_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a06260525042405150217495a4654265a1652165956461544251 box36647_13_gram196_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a0626052504240515021 box36647_13_gram196_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964 box36647_13_gram196_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x6594957474517120725470547083874282a980a9 box36647_13_gram196_run24_eq (box36647_13_gram196_run32_eq))))

def box36647_13_gram196 : Tree 11 := .close 34 0x6594957474517120725470547083874282a980a99864749290a14051904182a686a4a964925472549154a06260525042405150217495a4654265a1652165956461544251
private theorem box36647_13_gram196_checked : box36647_13_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram194_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram196_run (by decide +kernel)

def box36647_13_gram194 : Tree 11 := .split 2 0xa2656152 4 5 (70268880283619) box36647_13_gram195 box36647_13_gram196
private theorem box36647_13_gram194_checked : box36647_13_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram190_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram194_run box36647_13_gram194_left_eq box36647_13_gram194_right_eq box36647_13_gram195_checked box36647_13_gram196_checked

def box36647_13_gram190 : Tree 11 := .split 1 0x8694 5 6 (64079977208826) box36647_13_gram191 box36647_13_gram194
private theorem box36647_13_gram190_checked : box36647_13_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram190_run box36647_13_gram190_left_eq box36647_13_gram190_right_eq box36647_13_gram191_checked box36647_13_gram194_checked

private def box36647_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram189_right.bind (run row36647Orientation.signs 3 0x925442659564))).map Grid.toRows)
private def box36647_13_gram197_run0 : Option (Grid 11) := box36647_13_gram197_run0Rows.map Grid.ofRows
private theorem box36647_13_gram197_run0_eq : (box36647_13_gram189_right.bind (run row36647Orientation.signs 3 0x925442659564)) = box36647_13_gram197_run0 := by decide +kernel

private theorem box36647_13_gram197_run : box36647_13_gram189_right.bind (run row36647Orientation.signs 3 0x925442659564) = box36647_13_gram197_run0 :=
  box36647_13_gram197_run0_eq

private def box36647_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram197_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram197_left : Option (Grid 11) := box36647_13_gram197_leftRows.map Grid.ofRows
private theorem box36647_13_gram197_left_eq : splitChild? row36647Orientation.signs box36647_13_gram197_run0 0 0 5 6 (64079977208826) false = box36647_13_gram197_left := by decide +kernel

private def box36647_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram197_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram197_right : Option (Grid 11) := box36647_13_gram197_rightRows.map Grid.ofRows
private theorem box36647_13_gram197_right_eq : splitChild? row36647Orientation.signs box36647_13_gram197_run0 0 0 5 6 (64079977208826) true = box36647_13_gram197_right := by decide +kernel

private def box36647_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram197_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a0626052405150217495a465a2654265216595646154))).map Grid.toRows)
private def box36647_13_gram198_run0 : Option (Grid 11) := box36647_13_gram198_run0Rows.map Grid.ofRows
private theorem box36647_13_gram198_run0_eq : (box36647_13_gram197_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a0626052405150217495a465a2654265216595646154)) = box36647_13_gram198_run0 := by decide +kernel

private def box36647_13_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram198_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a06260524051))).map Grid.toRows)
private def box36647_13_gram198_run8 : Option (Grid 11) := box36647_13_gram198_run8Rows.map Grid.ofRows
private theorem box36647_13_gram198_run8_eq : (box36647_13_gram198_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a06260524051)) = box36647_13_gram198_run8 := by decide +kernel

private def box36647_13_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram198_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742702182a980a9986472547154749290a19041))).map Grid.toRows)
private def box36647_13_gram198_run16 : Option (Grid 11) := box36647_13_gram198_run16Rows.map Grid.ofRows
private theorem box36647_13_gram198_run16_eq : (box36647_13_gram198_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098807398428742702182a980a9986472547154749290a19041)) = box36647_13_gram198_run16 := by decide +kernel

private def box36647_13_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram198_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073984287427021))).map Grid.toRows)
private def box36647_13_gram198_run24 : Option (Grid 11) := box36647_13_gram198_run24Rows.map Grid.ofRows
private theorem box36647_13_gram198_run24_eq : (box36647_13_gram198_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073984287427021)) = box36647_13_gram198_run24 := by decide +kernel

private theorem box36647_13_gram198_run : box36647_13_gram197_left.bind (run row36647Orientation.signs 32 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a0626052405150217495a465a2654265216595646154) = box36647_13_gram198_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a0626052405150217495a465a2654265216595646154 box36647_13_gram198_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a06260524051 box36647_13_gram198_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x40a990a840a8a098807398428742702182a980a9986472547154749290a19041 box36647_13_gram198_run16_eq (box36647_13_gram198_run24_eq)))

def box36647_13_gram198 : Tree 11 := .close 32 0x40a990a840a8a098807398428742702182a980a9986472547154749290a1904186a4a964925472549154a0626052405150217495a465a2654265216595646154
private theorem box36647_13_gram198_checked : box36647_13_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram197_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram198_run (by decide +kernel)

private def box36647_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram197_right.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051502182a6a465a2654265216561546152))).map Grid.toRows)
private def box36647_13_gram199_run0 : Option (Grid 11) := box36647_13_gram199_run0Rows.map Grid.ofRows
private theorem box36647_13_gram199_run0_eq : (box36647_13_gram197_right.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051502182a6a465a2654265216561546152)) = box36647_13_gram199_run0 := by decide +kernel

private def box36647_13_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram199_run0.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051))).map Grid.toRows)
private def box36647_13_gram199_run8 : Option (Grid 11) := box36647_13_gram199_run8Rows.map Grid.ofRows
private theorem box36647_13_gram199_run8_eq : (box36647_13_gram199_run0.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051)) = box36647_13_gram199_run8 := by decide +kernel

private def box36647_13_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram199_run8.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4))).map Grid.toRows)
private def box36647_13_gram199_run16 : Option (Grid 11) := box36647_13_gram199_run16Rows.map Grid.ofRows
private theorem box36647_13_gram199_run16_eq : (box36647_13_gram199_run8.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4)) = box36647_13_gram199_run16 := by decide +kernel

private def box36647_13_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram199_run16.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a97165))).map Grid.toRows)
private def box36647_13_gram199_run24 : Option (Grid 11) := box36647_13_gram199_run24Rows.map Grid.ofRows
private theorem box36647_13_gram199_run24_eq : (box36647_13_gram199_run16.bind (run row36647Orientation.signs 8 0x942040a990a840a8a09880738742702182a980a97165)) = box36647_13_gram199_run24 := by decide +kernel

private def box36647_13_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram199_run24.bind (run row36647Orientation.signs 3 0x942040a990a8))).map Grid.toRows)
private def box36647_13_gram199_run32 : Option (Grid 11) := box36647_13_gram199_run32Rows.map Grid.ofRows
private theorem box36647_13_gram199_run32_eq : (box36647_13_gram199_run24.bind (run row36647Orientation.signs 3 0x942040a990a8)) = box36647_13_gram199_run32 := by decide +kernel

private theorem box36647_13_gram199_run : box36647_13_gram197_right.bind (run row36647Orientation.signs 35 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051502182a6a465a2654265216561546152) = box36647_13_gram199_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051502182a6a465a2654265216561546152 box36647_13_gram199_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051 box36647_13_gram199_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4 box36647_13_gram199_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x942040a990a840a8a09880738742702182a980a97165 box36647_13_gram199_run24_eq (box36647_13_gram199_run32_eq))))

def box36647_13_gram199 : Tree 11 := .close 35 0x942040a990a840a8a09880738742702182a980a971659864765472547154749290a1904186a4a9649254725491547492a06260524051502182a6a465a2654265216561546152
private theorem box36647_13_gram199_checked : box36647_13_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram197_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram199_run (by decide +kernel)

def box36647_13_gram197 : Tree 11 := .split 3 0x925442659564 5 6 (64079977208826) box36647_13_gram198 box36647_13_gram199
private theorem box36647_13_gram197_checked : box36647_13_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram197_run box36647_13_gram197_left_eq box36647_13_gram197_right_eq box36647_13_gram198_checked box36647_13_gram199_checked

def box36647_13_gram189 : Tree 11 := .split 1 0x4251 4 6 (-187858038704700) box36647_13_gram190 box36647_13_gram197
private theorem box36647_13_gram189_checked : box36647_13_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram177_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram189_run box36647_13_gram189_left_eq box36647_13_gram189_right_eq box36647_13_gram190_checked box36647_13_gram197_checked

def box36647_13_gram177 : Tree 11 := .split 3 0x216521a66154 4 5 (64079977208826) box36647_13_gram178 box36647_13_gram189
theorem box36647_13_gram177_checked : box36647_13_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram176_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram177_run box36647_13_gram177_left_eq box36647_13_gram177_right_eq box36647_13_gram178_checked box36647_13_gram189_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

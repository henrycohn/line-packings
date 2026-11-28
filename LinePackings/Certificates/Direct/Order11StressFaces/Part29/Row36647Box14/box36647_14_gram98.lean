module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram78_right.bind (run row36647Orientation.signs 2 0x21656152))).map Grid.toRows)
private def box36647_14_gram98_run0 : Option (Grid 11) := box36647_14_gram98_run0Rows.map Grid.ofRows
private theorem box36647_14_gram98_run0_eq : (box36647_14_gram78_right.bind (run row36647Orientation.signs 2 0x21656152)) = box36647_14_gram98_run0 := by decide +kernel

private theorem box36647_14_gram98_run : box36647_14_gram78_right.bind (run row36647Orientation.signs 2 0x21656152) = box36647_14_gram98_run0 :=
  box36647_14_gram98_run0_eq

private def box36647_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram98_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram98_left : Option (Grid 11) := box36647_14_gram98_leftRows.map Grid.ofRows
private theorem box36647_14_gram98_left_eq : splitChild? row36647Orientation.signs box36647_14_gram98_run0 0 0 4 5 (40397740279893) false = box36647_14_gram98_left := by decide +kernel

private def box36647_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram98_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram98_right : Option (Grid 11) := box36647_14_gram98_rightRows.map Grid.ofRows
private theorem box36647_14_gram98_right_eq : splitChild? row36647Orientation.signs box36647_14_gram98_run0 0 0 4 5 (40397740279893) true = box36647_14_gram98_right := by decide +kernel

private def box36647_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram98_left.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_14_gram99_run0 : Option (Grid 11) := box36647_14_gram99_run0Rows.map Grid.ofRows
private theorem box36647_14_gram99_run0_eq : (box36647_14_gram98_left.bind (run row36647Orientation.signs 1 0x4265)) = box36647_14_gram99_run0 := by decide +kernel

private theorem box36647_14_gram99_run : box36647_14_gram98_left.bind (run row36647Orientation.signs 1 0x4265) = box36647_14_gram99_run0 :=
  box36647_14_gram99_run0_eq

private def box36647_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram99_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram99_left : Option (Grid 11) := box36647_14_gram99_leftRows.map Grid.ofRows
private theorem box36647_14_gram99_left_eq : splitChild? row36647Orientation.signs box36647_14_gram99_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram99_left := by decide +kernel

private def box36647_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram99_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram99_right : Option (Grid 11) := box36647_14_gram99_rightRows.map Grid.ofRows
private theorem box36647_14_gram99_right_eq : splitChild? row36647Orientation.signs box36647_14_gram99_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram99_right := by decide +kernel

private def box36647_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram99_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68564925486949564))).map Grid.toRows)
private def box36647_14_gram100_run0 : Option (Grid 11) := box36647_14_gram100_run0Rows.map Grid.ofRows
private theorem box36647_14_gram100_run0_eq : (box36647_14_gram99_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68564925486949564)) = box36647_14_gram100_run0 := by decide +kernel

private def box36647_14_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram100_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_14_gram100_run8 : Option (Grid 11) := box36647_14_gram100_run8Rows.map Grid.ofRows
private theorem box36647_14_gram100_run8_eq : (box36647_14_gram100_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_14_gram100_run8 := by decide +kernel

private theorem box36647_14_gram100_run : box36647_14_gram99_left.bind (run row36647Orientation.signs 11 0x85a6865485a6865485a6865485a68564925486949564) = box36647_14_gram100_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a68564925486949564 box36647_14_gram100_run0_eq (box36647_14_gram100_run8_eq)

private def box36647_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram100_run8 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram100_left : Option (Grid 11) := box36647_14_gram100_leftRows.map Grid.ofRows
private theorem box36647_14_gram100_left_eq : splitChild? row36647Orientation.signs box36647_14_gram100_run8 0 0 5 6 (89710961707705) false = box36647_14_gram100_left := by decide +kernel

private def box36647_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram100_run8 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram100_right : Option (Grid 11) := box36647_14_gram100_rightRows.map Grid.ofRows
private theorem box36647_14_gram100_right_eq : splitChild? row36647Orientation.signs box36647_14_gram100_run8 0 0 5 6 (89710961707705) true = box36647_14_gram100_right := by decide +kernel

private def box36647_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram100_left.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465a2654265216598649564856486546154))).map Grid.toRows)
private def box36647_14_gram101_run0 : Option (Grid 11) := box36647_14_gram101_run0Rows.map Grid.ofRows
private theorem box36647_14_gram101_run0_eq : (box36647_14_gram100_left.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465a2654265216598649564856486546154)) = box36647_14_gram101_run0 := by decide +kernel

private def box36647_14_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram101_run0.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465))).map Grid.toRows)
private def box36647_14_gram101_run8 : Option (Grid 11) := box36647_14_gram101_run8Rows.map Grid.ofRows
private theorem box36647_14_gram101_run8_eq : (box36647_14_gram101_run0.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465)) = box36647_14_gram101_run8 := by decide +kernel

private def box36647_14_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram101_run8.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a68165986487548654925472549382))).map Grid.toRows)
private def box36647_14_gram101_run16 : Option (Grid 11) := box36647_14_gram101_run16Rows.map Grid.ofRows
private theorem box36647_14_gram101_run16_eq : (box36647_14_gram101_run8.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a68165986487548654925472549382)) = box36647_14_gram101_run16 := by decide +kernel

private def box36647_14_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram101_run16.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a6))).map Grid.toRows)
private def box36647_14_gram101_run24 : Option (Grid 11) := box36647_14_gram101_run24Rows.map Grid.ofRows
private theorem box36647_14_gram101_run24_eq : (box36647_14_gram101_run16.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a6)) = box36647_14_gram101_run24 := by decide +kernel

private def box36647_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram101_run24.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165))).map Grid.toRows)
private def box36647_14_gram101_run32 : Option (Grid 11) := box36647_14_gram101_run32Rows.map Grid.ofRows
private theorem box36647_14_gram101_run32_eq : (box36647_14_gram101_run24.bind (run row36647Orientation.signs 8 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165)) = box36647_14_gram101_run32 := by decide +kernel

private def box36647_14_gram101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram101_run32.bind (run row36647Orientation.signs 8 0x71437492437274324351325132703120539793547254325471547083))).map Grid.toRows)
private def box36647_14_gram101_run40 : Option (Grid 11) := box36647_14_gram101_run40Rows.map Grid.ofRows
private theorem box36647_14_gram101_run40_eq : (box36647_14_gram101_run32.bind (run row36647Orientation.signs 8 0x71437492437274324351325132703120539793547254325471547083)) = box36647_14_gram101_run40 := by decide +kernel

private def box36647_14_gram101_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram101_run40.bind (run row36647Orientation.signs 6 0x714374924372743243513251))).map Grid.toRows)
private def box36647_14_gram101_run48 : Option (Grid 11) := box36647_14_gram101_run48Rows.map Grid.ofRows
private theorem box36647_14_gram101_run48_eq : (box36647_14_gram101_run40.bind (run row36647Orientation.signs 6 0x714374924372743243513251)) = box36647_14_gram101_run48 := by decide +kernel

private theorem box36647_14_gram101_run : box36647_14_gram100_left.bind (run row36647Orientation.signs 54 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465a2654265216598649564856486546154) = box36647_14_gram101_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465a2654265216598649564856486546154 box36647_14_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465 box36647_14_gram101_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a68165986487548654925472549382 box36647_14_gram101_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a6 box36647_14_gram101_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165 box36647_14_gram101_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x71437492437274324351325132703120539793547254325471547083 box36647_14_gram101_run40_eq (box36647_14_gram101_run48_eq))))))

def box36647_14_gram101 : Tree 11 := .close 54 0x7143749243727432435132513270312053979354725432547154708374928742534280413270539743858165865472547083749293828041539785a682a681659864875486549254725493824051502143a885a682a642a67495a465a2654265216598649564856486546154
private theorem box36647_14_gram101_checked : box36647_14_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram100_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram101_run (by decide +kernel)

private def box36647_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram100_right.bind (run row36647Orientation.signs 8 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a67495a465a26542652165956486546154))).map Grid.toRows)
private def box36647_14_gram102_run0 : Option (Grid 11) := box36647_14_gram102_run0Rows.map Grid.ofRows
private theorem box36647_14_gram102_run0_eq : (box36647_14_gram100_right.bind (run row36647Orientation.signs 8 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a67495a465a26542652165956486546154)) = box36647_14_gram102_run0 := by decide +kernel

private def box36647_14_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram102_run0.bind (run row36647Orientation.signs 8 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a6))).map Grid.toRows)
private def box36647_14_gram102_run8 : Option (Grid 11) := box36647_14_gram102_run8Rows.map Grid.ofRows
private theorem box36647_14_gram102_run8_eq : (box36647_14_gram102_run0.bind (run row36647Orientation.signs 8 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a6)) = box36647_14_gram102_run8 := by decide +kernel

private def box36647_14_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram102_run8.bind (run row36647Orientation.signs 8 0x9574745343515341312053979354325453425397938543859864539785a68654))).map Grid.toRows)
private def box36647_14_gram102_run16 : Option (Grid 11) := box36647_14_gram102_run16Rows.map Grid.ofRows
private theorem box36647_14_gram102_run16_eq : (box36647_14_gram102_run8.bind (run row36647Orientation.signs 8 0x9574745343515341312053979354325453425397938543859864539785a68654)) = box36647_14_gram102_run16 := by decide +kernel

private def box36647_14_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram102_run16.bind (run row36647Orientation.signs 8 0x95747453435153413120539793543254))).map Grid.toRows)
private def box36647_14_gram102_run24 : Option (Grid 11) := box36647_14_gram102_run24Rows.map Grid.ofRows
private theorem box36647_14_gram102_run24_eq : (box36647_14_gram102_run16.bind (run row36647Orientation.signs 8 0x95747453435153413120539793543254)) = box36647_14_gram102_run24 := by decide +kernel

private theorem box36647_14_gram102_run : box36647_14_gram100_right.bind (run row36647Orientation.signs 32 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a67495a465a26542652165956486546154) = box36647_14_gram102_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a67495a465a26542652165956486546154 box36647_14_gram102_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a6 box36647_14_gram102_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x9574745343515341312053979354325453425397938543859864539785a68654 box36647_14_gram102_run16_eq (box36647_14_gram102_run24_eq)))

def box36647_14_gram102 : Tree 11 := .close 32 0x9574745343515341312053979354325453425397938543859864539785a68654938285a682a698648654925443a885a67495a465a26542652165956486546154
private theorem box36647_14_gram102_checked : box36647_14_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram102_run (by decide +kernel)

def box36647_14_gram100 : Tree 11 := .split 11 0x85a6865485a6865485a6865485a68564925486949564 5 6 (89710961707705) box36647_14_gram101 box36647_14_gram102
private theorem box36647_14_gram100_checked : box36647_14_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram100_run box36647_14_gram100_left_eq box36647_14_gram100_right_eq box36647_14_gram101_checked box36647_14_gram102_checked

private theorem box36647_14_gram103_run : box36647_14_gram99_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram99_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram99_right

private def box36647_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram99_right 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram103_left : Option (Grid 11) := box36647_14_gram103_leftRows.map Grid.ofRows
private theorem box36647_14_gram103_left_eq : splitChild? row36647Orientation.signs box36647_14_gram99_right 0 0 5 6 (89710961707705) false = box36647_14_gram103_left := by decide +kernel

private def box36647_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram99_right 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram103_right : Option (Grid 11) := box36647_14_gram103_rightRows.map Grid.ofRows
private theorem box36647_14_gram103_right_eq : splitChild? row36647Orientation.signs box36647_14_gram99_right 0 0 5 6 (89710961707705) true = box36647_14_gram103_right := by decide +kernel

private def box36647_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram103_left.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495a465a265426521659564856461546152))).map Grid.toRows)
private def box36647_14_gram104_run0 : Option (Grid 11) := box36647_14_gram104_run0Rows.map Grid.ofRows
private theorem box36647_14_gram104_run0_eq : (box36647_14_gram103_left.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495a465a265426521659564856461546152)) = box36647_14_gram104_run0 := by decide +kernel

private def box36647_14_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram104_run0.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495))).map Grid.toRows)
private def box36647_14_gram104_run8 : Option (Grid 11) := box36647_14_gram104_run8Rows.map Grid.ofRows
private theorem box36647_14_gram104_run8_eq : (box36647_14_gram104_run0.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495)) = box36647_14_gram104_run8 := by decide +kernel

private def box36647_14_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram104_run8.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492874285a682a686547254749260525061))).map Grid.toRows)
private def box36647_14_gram104_run16 : Option (Grid 11) := box36647_14_gram104_run16Rows.map Grid.ofRows
private theorem box36647_14_gram104_run16_eq : (box36647_14_gram104_run8.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492874285a682a686547254749260525061)) = box36647_14_gram104_run16 := by decide +kernel

private def box36647_14_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram104_run16.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492))).map Grid.toRows)
private def box36647_14_gram104_run24 : Option (Grid 11) := box36647_14_gram104_run24Rows.map Grid.ofRows
private theorem box36647_14_gram104_run24_eq : (box36647_14_gram104_run16.bind (run row36647Orientation.signs 8 0x72107154708380738072874270838273874280658654725482737492)) = box36647_14_gram104_run24 := by decide +kernel

private def box36647_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram104_run24.bind (run row36647Orientation.signs 6 0x721071547083807380728742))).map Grid.toRows)
private def box36647_14_gram104_run32 : Option (Grid 11) := box36647_14_gram104_run32Rows.map Grid.ofRows
private theorem box36647_14_gram104_run32_eq : (box36647_14_gram104_run24.bind (run row36647Orientation.signs 6 0x721071547083807380728742)) = box36647_14_gram104_run32 := by decide +kernel

private theorem box36647_14_gram104_run : box36647_14_gram103_left.bind (run row36647Orientation.signs 38 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495a465a265426521659564856461546152) = box36647_14_gram104_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495a465a265426521659564856461546152 box36647_14_gram104_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495 box36647_14_gram104_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x72107154708380738072874270838273874280658654725482737492874285a682a686547254749260525061 box36647_14_gram104_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x72107154708380738072874270838273874280658654725482737492 box36647_14_gram104_run24_eq (box36647_14_gram104_run32_eq))))

def box36647_14_gram104 : Tree 11 := .close 38 0x72107154708380738072874270838273874280658654725482737492874285a682a68654725474926052506185a686a4925472546052502142a67495a465a265426521659564856461546152
private theorem box36647_14_gram104_checked : box36647_14_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram104_run (by decide +kernel)

private def box36647_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram103_right.bind (run row36647Orientation.signs 8 0x85a6865485a686a4405150217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_14_gram105_run0 : Option (Grid 11) := box36647_14_gram105_run0Rows.map Grid.ofRows
private theorem box36647_14_gram105_run0_eq : (box36647_14_gram103_right.bind (run row36647Orientation.signs 8 0x85a6865485a686a4405150217495a465a26542652165956461546152)) = box36647_14_gram105_run0 := by decide +kernel

private def box36647_14_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram105_run0.bind (run row36647Orientation.signs 6 0x85a6865485a686a440515021))).map Grid.toRows)
private def box36647_14_gram105_run8 : Option (Grid 11) := box36647_14_gram105_run8Rows.map Grid.ofRows
private theorem box36647_14_gram105_run8_eq : (box36647_14_gram105_run0.bind (run row36647Orientation.signs 6 0x85a6865485a686a440515021)) = box36647_14_gram105_run8 := by decide +kernel

private theorem box36647_14_gram105_run : box36647_14_gram103_right.bind (run row36647Orientation.signs 14 0x85a6865485a686a4405150217495a465a26542652165956461546152) = box36647_14_gram105_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6865485a686a4405150217495a465a26542652165956461546152 box36647_14_gram105_run0_eq (box36647_14_gram105_run8_eq)

private def box36647_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram105_run8 0 0 4 5 (34233587601416) false).map Grid.toRows)
private def box36647_14_gram105_left : Option (Grid 11) := box36647_14_gram105_leftRows.map Grid.ofRows
private theorem box36647_14_gram105_left_eq : splitChild? row36647Orientation.signs box36647_14_gram105_run8 0 0 4 5 (34233587601416) false = box36647_14_gram105_left := by decide +kernel

private def box36647_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram105_run8 0 0 4 5 (34233587601416) true).map Grid.toRows)
private def box36647_14_gram105_right : Option (Grid 11) := box36647_14_gram105_rightRows.map Grid.ofRows
private theorem box36647_14_gram105_right_eq : splitChild? row36647Orientation.signs box36647_14_gram105_run8 0 0 4 5 (34233587601416) true = box36647_14_gram105_right := by decide +kernel

private def box36647_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram105_left.bind (run row36647Orientation.signs 8 0x9465659495747492745171209254725470838742804182a681a674954265a1659564865472547154615442514051))).map Grid.toRows)
private def box36647_14_gram106_run0 : Option (Grid 11) := box36647_14_gram106_run0Rows.map Grid.ofRows
private theorem box36647_14_gram106_run0_eq : (box36647_14_gram105_left.bind (run row36647Orientation.signs 8 0x9465659495747492745171209254725470838742804182a681a674954265a1659564865472547154615442514051)) = box36647_14_gram106_run0 := by decide +kernel

private def box36647_14_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram106_run0.bind (run row36647Orientation.signs 8 0x9465659495747492745171209254725470838742804182a681a674954265))).map Grid.toRows)
private def box36647_14_gram106_run8 : Option (Grid 11) := box36647_14_gram106_run8Rows.map Grid.ofRows
private theorem box36647_14_gram106_run8_eq : (box36647_14_gram106_run0.bind (run row36647Orientation.signs 8 0x9465659495747492745171209254725470838742804182a681a674954265)) = box36647_14_gram106_run8 := by decide +kernel

private def box36647_14_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram106_run8.bind (run row36647Orientation.signs 7 0x9465659495747492745171209254))).map Grid.toRows)
private def box36647_14_gram106_run16 : Option (Grid 11) := box36647_14_gram106_run16Rows.map Grid.ofRows
private theorem box36647_14_gram106_run16_eq : (box36647_14_gram106_run8.bind (run row36647Orientation.signs 7 0x9465659495747492745171209254)) = box36647_14_gram106_run16 := by decide +kernel

private theorem box36647_14_gram106_run : box36647_14_gram105_left.bind (run row36647Orientation.signs 23 0x9465659495747492745171209254725470838742804182a681a674954265a1659564865472547154615442514051) = box36647_14_gram106_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x9465659495747492745171209254725470838742804182a681a674954265a1659564865472547154615442514051 box36647_14_gram106_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x9465659495747492745171209254725470838742804182a681a674954265 box36647_14_gram106_run8_eq (box36647_14_gram106_run16_eq))

def box36647_14_gram106 : Tree 11 := .close 23 0x9465659495747492745171209254725470838742804182a681a674954265a1659564865472547154615442514051
private theorem box36647_14_gram106_checked : box36647_14_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram106_run (by decide +kernel)

private def box36647_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram105_right.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254715470838742804182a681a674954265a1659564725461544251))).map Grid.toRows)
private def box36647_14_gram107_run0 : Option (Grid 11) := box36647_14_gram107_run0Rows.map Grid.ofRows
private theorem box36647_14_gram107_run0_eq : (box36647_14_gram105_right.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254715470838742804182a681a674954265a1659564725461544251)) = box36647_14_gram107_run0 := by decide +kernel

private def box36647_14_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram107_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254715470838742804182a6))).map Grid.toRows)
private def box36647_14_gram107_run8 : Option (Grid 11) := box36647_14_gram107_run8Rows.map Grid.ofRows
private theorem box36647_14_gram107_run8_eq : (box36647_14_gram107_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254715470838742804182a6)) = box36647_14_gram107_run8 := by decide +kernel

private def box36647_14_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram107_run8.bind (run row36647Orientation.signs 4 0x6594957474927451))).map Grid.toRows)
private def box36647_14_gram107_run16 : Option (Grid 11) := box36647_14_gram107_run16Rows.map Grid.ofRows
private theorem box36647_14_gram107_run16_eq : (box36647_14_gram107_run8.bind (run row36647Orientation.signs 4 0x6594957474927451)) = box36647_14_gram107_run16 := by decide +kernel

private theorem box36647_14_gram107_run : box36647_14_gram105_right.bind (run row36647Orientation.signs 20 0x6594957474927451712092547254715470838742804182a681a674954265a1659564725461544251) = box36647_14_gram107_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6594957474927451712092547254715470838742804182a681a674954265a1659564725461544251 box36647_14_gram107_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x6594957474927451712092547254715470838742804182a6 box36647_14_gram107_run8_eq (box36647_14_gram107_run16_eq))

def box36647_14_gram107 : Tree 11 := .close 20 0x6594957474927451712092547254715470838742804182a681a674954265a1659564725461544251
private theorem box36647_14_gram107_checked : box36647_14_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram107_run (by decide +kernel)

def box36647_14_gram105 : Tree 11 := .split 14 0x85a6865485a686a4405150217495a465a26542652165956461546152 4 5 (34233587601416) box36647_14_gram106 box36647_14_gram107
private theorem box36647_14_gram105_checked : box36647_14_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram105_run box36647_14_gram105_left_eq box36647_14_gram105_right_eq box36647_14_gram106_checked box36647_14_gram107_checked

def box36647_14_gram103 : Tree 11 := .split 0 0x0 5 6 (89710961707705) box36647_14_gram104 box36647_14_gram105
private theorem box36647_14_gram103_checked : box36647_14_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram103_run box36647_14_gram103_left_eq box36647_14_gram103_right_eq box36647_14_gram104_checked box36647_14_gram105_checked

def box36647_14_gram99 : Tree 11 := .split 1 0x4265 4 6 (-188337404563329) box36647_14_gram100 box36647_14_gram103
private theorem box36647_14_gram99_checked : box36647_14_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram99_run box36647_14_gram99_left_eq box36647_14_gram99_right_eq box36647_14_gram100_checked box36647_14_gram103_checked

private def box36647_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram98_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram108_run0 : Option (Grid 11) := box36647_14_gram108_run0Rows.map Grid.ofRows
private theorem box36647_14_gram108_run0_eq : (box36647_14_gram98_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram108_run0 := by decide +kernel

private theorem box36647_14_gram108_run : box36647_14_gram98_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram108_run0 :=
  box36647_14_gram108_run0_eq

private def box36647_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram108_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram108_left : Option (Grid 11) := box36647_14_gram108_leftRows.map Grid.ofRows
private theorem box36647_14_gram108_left_eq : splitChild? row36647Orientation.signs box36647_14_gram108_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram108_left := by decide +kernel

private def box36647_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram108_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram108_right : Option (Grid 11) := box36647_14_gram108_rightRows.map Grid.ofRows
private theorem box36647_14_gram108_right_eq : splitChild? row36647Orientation.signs box36647_14_gram108_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram108_right := by decide +kernel

private def box36647_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram108_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_14_gram109_run0 : Option (Grid 11) := box36647_14_gram109_run0Rows.map Grid.ofRows
private theorem box36647_14_gram109_run0_eq : (box36647_14_gram108_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_14_gram109_run0 := by decide +kernel

private theorem box36647_14_gram109_run : box36647_14_gram108_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_14_gram109_run0 :=
  box36647_14_gram109_run0_eq

private def box36647_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram109_run0 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram109_left : Option (Grid 11) := box36647_14_gram109_leftRows.map Grid.ofRows
private theorem box36647_14_gram109_left_eq : splitChild? row36647Orientation.signs box36647_14_gram109_run0 0 0 5 6 (89710961707705) false = box36647_14_gram109_left := by decide +kernel

private def box36647_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram109_run0 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram109_right : Option (Grid 11) := box36647_14_gram109_rightRows.map Grid.ofRows
private theorem box36647_14_gram109_right_eq : splitChild? row36647Orientation.signs box36647_14_gram109_run0 0 0 5 6 (89710961707705) true = box36647_14_gram109_right := by decide +kernel

private def box36647_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram109_left.bind (run row36647Orientation.signs 5 0x85a686a4a465a2658564))).map Grid.toRows)
private def box36647_14_gram110_run0 : Option (Grid 11) := box36647_14_gram110_run0Rows.map Grid.ofRows
private theorem box36647_14_gram110_run0_eq : (box36647_14_gram109_left.bind (run row36647Orientation.signs 5 0x85a686a4a465a2658564)) = box36647_14_gram110_run0 := by decide +kernel

private theorem box36647_14_gram110_run : box36647_14_gram109_left.bind (run row36647Orientation.signs 5 0x85a686a4a465a2658564) = box36647_14_gram110_run0 :=
  box36647_14_gram110_run0_eq

private def box36647_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram110_run0 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram110_left : Option (Grid 11) := box36647_14_gram110_leftRows.map Grid.ofRows
private theorem box36647_14_gram110_left_eq : splitChild? row36647Orientation.signs box36647_14_gram110_run0 0 0 4 5 (46561892958369) false = box36647_14_gram110_left := by decide +kernel

private def box36647_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram110_run0 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram110_right : Option (Grid 11) := box36647_14_gram110_rightRows.map Grid.ofRows
private theorem box36647_14_gram110_right_eq : splitChild? row36647Orientation.signs box36647_14_gram110_run0 0 0 4 5 (46561892958369) true = box36647_14_gram110_right := by decide +kernel

private def box36647_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram110_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a642a681a674954265a16521659564856486546154))).map Grid.toRows)
private def box36647_14_gram111_run0 : Option (Grid 11) := box36647_14_gram111_run0Rows.map Grid.ofRows
private theorem box36647_14_gram111_run0_eq : (box36647_14_gram110_left.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a642a681a674954265a16521659564856486546154)) = box36647_14_gram111_run0 := by decide +kernel

private def box36647_14_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram111_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a642a681a6))).map Grid.toRows)
private def box36647_14_gram111_run8 : Option (Grid 11) := box36647_14_gram111_run8Rows.map Grid.ofRows
private theorem box36647_14_gram111_run8_eq : (box36647_14_gram111_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254725481544051502185a682a642a681a6)) = box36647_14_gram111_run8 := by decide +kernel

private def box36647_14_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram111_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254))).map Grid.toRows)
private def box36647_14_gram111_run16 : Option (Grid 11) := box36647_14_gram111_run16Rows.map Grid.ofRows
private theorem box36647_14_gram111_run16_eq : (box36647_14_gram111_run8.bind (run row36647Orientation.signs 8 0x72107254715470837492874280419254)) = box36647_14_gram111_run16 := by decide +kernel

private theorem box36647_14_gram111_run : box36647_14_gram110_left.bind (run row36647Orientation.signs 24 0x72107254715470837492874280419254725481544051502185a682a642a681a674954265a16521659564856486546154) = box36647_14_gram111_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x72107254715470837492874280419254725481544051502185a682a642a681a674954265a16521659564856486546154 box36647_14_gram111_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x72107254715470837492874280419254725481544051502185a682a642a681a6 box36647_14_gram111_run8_eq (box36647_14_gram111_run16_eq))

def box36647_14_gram111 : Tree 11 := .close 24 0x72107254715470837492874280419254725481544051502185a682a642a681a674954265a16521659564856486546154
private theorem box36647_14_gram111_checked : box36647_14_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram111_run (by decide +kernel)

private def box36647_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram110_right.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a681a674954265a1652165956486546154))).map Grid.toRows)
private def box36647_14_gram112_run0 : Option (Grid 11) := box36647_14_gram112_run0Rows.map Grid.ofRows
private theorem box36647_14_gram112_run0_eq : (box36647_14_gram110_right.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a681a674954265a1652165956486546154)) = box36647_14_gram112_run0 := by decide +kernel

private def box36647_14_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram112_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a6))).map Grid.toRows)
private def box36647_14_gram112_run8 : Option (Grid 11) := box36647_14_gram112_run8Rows.map Grid.ofRows
private theorem box36647_14_gram112_run8_eq : (box36647_14_gram112_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a6)) = box36647_14_gram112_run8 := by decide +kernel

private def box36647_14_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram112_run8.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804182a68194))).map Grid.toRows)
private def box36647_14_gram112_run16 : Option (Grid 11) := box36647_14_gram112_run16Rows.map Grid.ofRows
private theorem box36647_14_gram112_run16_eq : (box36647_14_gram112_run8.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708374928742804182a68194)) = box36647_14_gram112_run16 := by decide +kernel

private def box36647_14_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram112_run16.bind (run row36647Orientation.signs 6 0x704240717451405150212170))).map Grid.toRows)
private def box36647_14_gram112_run24 : Option (Grid 11) := box36647_14_gram112_run24Rows.map Grid.ofRows
private theorem box36647_14_gram112_run24_eq : (box36647_14_gram112_run16.bind (run row36647Orientation.signs 6 0x704240717451405150212170)) = box36647_14_gram112_run24 := by decide +kernel

private theorem box36647_14_gram112_run : box36647_14_gram110_right.bind (run row36647Orientation.signs 30 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a681a674954265a1652165956486546154) = box36647_14_gram112_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a681a674954265a1652165956486546154 box36647_14_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a6 box36647_14_gram112_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x70424071745140515021217071207154708374928742804182a68194 box36647_14_gram112_run16_eq (box36647_14_gram112_run24_eq)))

def box36647_14_gram112 : Tree 11 := .close 30 0x70424071745140515021217071207154708374928742804182a6819492547254915481544051502185a642a681a674954265a1652165956486546154
private theorem box36647_14_gram112_checked : box36647_14_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram112_run (by decide +kernel)

def box36647_14_gram110 : Tree 11 := .split 5 0x85a686a4a465a2658564 4 5 (46561892958369) box36647_14_gram111 box36647_14_gram112
private theorem box36647_14_gram110_checked : box36647_14_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram110_run box36647_14_gram110_left_eq box36647_14_gram110_right_eq box36647_14_gram111_checked box36647_14_gram112_checked

private def box36647_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram109_right.bind (run row36647Orientation.signs 8 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a67495a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram113_run0 : Option (Grid 11) := box36647_14_gram113_run0Rows.map Grid.ofRows
private theorem box36647_14_gram113_run0_eq : (box36647_14_gram109_right.bind (run row36647Orientation.signs 8 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a67495a465a265a1652165956461546152)) = box36647_14_gram113_run0 := by decide +kernel

private def box36647_14_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram113_run0.bind (run row36647Orientation.signs 8 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a6))).map Grid.toRows)
private def box36647_14_gram113_run8 : Option (Grid 11) := box36647_14_gram113_run8Rows.map Grid.ofRows
private theorem box36647_14_gram113_run8_eq : (box36647_14_gram113_run0.bind (run row36647Orientation.signs 8 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a6)) = box36647_14_gram113_run8 := by decide +kernel

private def box36647_14_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram113_run8.bind (run row36647Orientation.signs 8 0x85a6865485a681a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_14_gram113_run16 : Option (Grid 11) := box36647_14_gram113_run16Rows.map Grid.ofRows
private theorem box36647_14_gram113_run16_eq : (box36647_14_gram113_run8.bind (run row36647Orientation.signs 8 0x85a6865485a681a6865485a6865485a6865485a6)) = box36647_14_gram113_run16 := by decide +kernel

private def box36647_14_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram113_run16.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_14_gram113_run24 : Option (Grid 11) := box36647_14_gram113_run24Rows.map Grid.ofRows
private theorem box36647_14_gram113_run24_eq : (box36647_14_gram113_run16.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_14_gram113_run24 := by decide +kernel

private theorem box36647_14_gram113_run : box36647_14_gram109_right.bind (run row36647Orientation.signs 26 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a67495a465a265a1652165956461546152) = box36647_14_gram113_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a67495a465a265a1652165956461546152 box36647_14_gram113_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a6 box36647_14_gram113_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a681a6865485a6865485a6865485a6 box36647_14_gram113_run16_eq (box36647_14_gram113_run24_eq)))

private def box36647_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram113_run24 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram113_left : Option (Grid 11) := box36647_14_gram113_leftRows.map Grid.ofRows
private theorem box36647_14_gram113_left_eq : splitChild? row36647Orientation.signs box36647_14_gram113_run24 0 0 4 5 (46561892958369) false = box36647_14_gram113_left := by decide +kernel

private def box36647_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram113_run24 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram113_right : Option (Grid 11) := box36647_14_gram113_rightRows.map Grid.ofRows
private theorem box36647_14_gram113_right_eq : splitChild? row36647Orientation.signs box36647_14_gram113_run24 0 0 4 5 (46561892958369) true = box36647_14_gram113_right := by decide +kernel

private def box36647_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram113_left.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a4654265216581949564865472549154815461544051))).map Grid.toRows)
private def box36647_14_gram114_run0 : Option (Grid 11) := box36647_14_gram114_run0Rows.map Grid.ofRows
private theorem box36647_14_gram114_run0_eq : (box36647_14_gram113_left.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a4654265216581949564865472549154815461544051)) = box36647_14_gram114_run0 := by decide +kernel

private def box36647_14_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram114_run0.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a46542652165))).map Grid.toRows)
private def box36647_14_gram114_run8 : Option (Grid 11) := box36647_14_gram114_run8Rows.map Grid.ofRows
private theorem box36647_14_gram114_run8_eq : (box36647_14_gram114_run0.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a46542652165)) = box36647_14_gram114_run8 := by decide +kernel

private def box36647_14_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram114_run8.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041))).map Grid.toRows)
private def box36647_14_gram114_run16 : Option (Grid 11) := box36647_14_gram114_run16Rows.map Grid.ofRows
private theorem box36647_14_gram114_run16_eq : (box36647_14_gram114_run8.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041)) = box36647_14_gram114_run16 := by decide +kernel

private def box36647_14_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram114_run16.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a68194865476547254))).map Grid.toRows)
private def box36647_14_gram114_run24 : Option (Grid 11) := box36647_14_gram114_run24Rows.map Grid.ofRows
private theorem box36647_14_gram114_run24_eq : (box36647_14_gram114_run16.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a76174518041712082a68194865476547254)) = box36647_14_gram114_run24 := by decide +kernel

private def box36647_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram114_run24.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a761))).map Grid.toRows)
private def box36647_14_gram114_run32 : Option (Grid 11) := box36647_14_gram114_run32Rows.map Grid.ofRows
private theorem box36647_14_gram114_run32_eq : (box36647_14_gram114_run24.bind (run row36647Orientation.signs 8 0x7451712072a57495a76576949574765470838742a761)) = box36647_14_gram114_run32 := by decide +kernel

private def box36647_14_gram114_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram114_run32.bind (run row36647Orientation.signs 3 0x7451712072a5))).map Grid.toRows)
private def box36647_14_gram114_run40 : Option (Grid 11) := box36647_14_gram114_run40Rows.map Grid.ofRows
private theorem box36647_14_gram114_run40_eq : (box36647_14_gram114_run32.bind (run row36647Orientation.signs 3 0x7451712072a5)) = box36647_14_gram114_run40 := by decide +kernel

private theorem box36647_14_gram114_run : box36647_14_gram113_left.bind (run row36647Orientation.signs 43 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a4654265216581949564865472549154815461544051) = box36647_14_gram114_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a4654265216581949564865472549154815461544051 box36647_14_gram114_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a46542652165 box36647_14_gram114_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041 box36647_14_gram114_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7451712072a57495a76576949574765470838742a76174518041712082a68194865476547254 box36647_14_gram114_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x7451712072a57495a76576949574765470838742a761 box36647_14_gram114_run32_eq (box36647_14_gram114_run40_eq)))))

def box36647_14_gram114 : Tree 11 := .close 43 0x7451712072a57495a76576949574765470838742a76174518041712082a6819486547654725491548154715421547083874240518041502185a682a642a67495a4654265216581949564865472549154815461544051
private theorem box36647_14_gram114_checked : box36647_14_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram113_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram114_run (by decide +kernel)

private def box36647_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram113_right.bind (run row36647Orientation.signs 8 0x9465957474517120715470838742804182a681947254915481544051502142a67495a4652165956461544251))).map Grid.toRows)
private def box36647_14_gram115_run0 : Option (Grid 11) := box36647_14_gram115_run0Rows.map Grid.ofRows
private theorem box36647_14_gram115_run0_eq : (box36647_14_gram113_right.bind (run row36647Orientation.signs 8 0x9465957474517120715470838742804182a681947254915481544051502142a67495a4652165956461544251)) = box36647_14_gram115_run0 := by decide +kernel

private def box36647_14_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram115_run0.bind (run row36647Orientation.signs 8 0x9465957474517120715470838742804182a681947254915481544051))).map Grid.toRows)
private def box36647_14_gram115_run8 : Option (Grid 11) := box36647_14_gram115_run8Rows.map Grid.ofRows
private theorem box36647_14_gram115_run8_eq : (box36647_14_gram115_run0.bind (run row36647Orientation.signs 8 0x9465957474517120715470838742804182a681947254915481544051)) = box36647_14_gram115_run8 := by decide +kernel

private def box36647_14_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram115_run8.bind (run row36647Orientation.signs 6 0x946595747451712071547083))).map Grid.toRows)
private def box36647_14_gram115_run16 : Option (Grid 11) := box36647_14_gram115_run16Rows.map Grid.ofRows
private theorem box36647_14_gram115_run16_eq : (box36647_14_gram115_run8.bind (run row36647Orientation.signs 6 0x946595747451712071547083)) = box36647_14_gram115_run16 := by decide +kernel

private theorem box36647_14_gram115_run : box36647_14_gram113_right.bind (run row36647Orientation.signs 22 0x9465957474517120715470838742804182a681947254915481544051502142a67495a4652165956461544251) = box36647_14_gram115_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x9465957474517120715470838742804182a681947254915481544051502142a67495a4652165956461544251 box36647_14_gram115_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x9465957474517120715470838742804182a681947254915481544051 box36647_14_gram115_run8_eq (box36647_14_gram115_run16_eq))

def box36647_14_gram115 : Tree 11 := .close 22 0x9465957474517120715470838742804182a681947254915481544051502142a67495a4652165956461544251
private theorem box36647_14_gram115_checked : box36647_14_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram115_run (by decide +kernel)

def box36647_14_gram113 : Tree 11 := .split 26 0x85a6865485a681a6865485a6865485a6865485a6865485a6865485a68654502185a642a67495a465a265a1652165956461546152 4 5 (46561892958369) box36647_14_gram114 box36647_14_gram115
private theorem box36647_14_gram113_checked : box36647_14_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram109_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram113_run box36647_14_gram113_left_eq box36647_14_gram113_right_eq box36647_14_gram114_checked box36647_14_gram115_checked

def box36647_14_gram109 : Tree 11 := .split 1 0x8694 5 6 (89710961707705) box36647_14_gram110 box36647_14_gram113
private theorem box36647_14_gram109_checked : box36647_14_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram109_run box36647_14_gram109_left_eq box36647_14_gram109_right_eq box36647_14_gram110_checked box36647_14_gram113_checked

private theorem box36647_14_gram116_run : box36647_14_gram108_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram108_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram108_right

private def box36647_14_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram108_right 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram116_left : Option (Grid 11) := box36647_14_gram116_leftRows.map Grid.ofRows
private theorem box36647_14_gram116_left_eq : splitChild? row36647Orientation.signs box36647_14_gram108_right 0 0 5 6 (89710961707705) false = box36647_14_gram116_left := by decide +kernel

private def box36647_14_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram108_right 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram116_right : Option (Grid 11) := box36647_14_gram116_rightRows.map Grid.ofRows
private theorem box36647_14_gram116_right_eq : splitChild? row36647Orientation.signs box36647_14_gram108_right 0 0 5 6 (89710961707705) true = box36647_14_gram116_right := by decide +kernel

private def box36647_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram116_left.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram117_run0 : Option (Grid 11) := box36647_14_gram117_run0Rows.map Grid.ofRows
private theorem box36647_14_gram117_run0_eq : (box36647_14_gram116_left.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495a465a2654265a1652165956461546152)) = box36647_14_gram117_run0 := by decide +kernel

private def box36647_14_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram117_run0.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495))).map Grid.toRows)
private def box36647_14_gram117_run8 : Option (Grid 11) := box36647_14_gram117_run8Rows.map Grid.ofRows
private theorem box36647_14_gram117_run8_eq : (box36647_14_gram117_run0.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495)) = box36647_14_gram117_run8 := by decide +kernel

private def box36647_14_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram117_run8.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a6))).map Grid.toRows)
private def box36647_14_gram117_run16 : Option (Grid 11) := box36647_14_gram117_run16Rows.map Grid.ofRows
private theorem box36647_14_gram117_run16_eq : (box36647_14_gram117_run8.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a6)) = box36647_14_gram117_run16 := by decide +kernel

private def box36647_14_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram117_run16.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a9))).map Grid.toRows)
private def box36647_14_gram117_run24 : Option (Grid 11) := box36647_14_gram117_run24Rows.map Grid.ofRows
private theorem box36647_14_gram117_run24_eq : (box36647_14_gram117_run16.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a9)) = box36647_14_gram117_run24 := by decide +kernel

private def box36647_14_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram117_run24.bind (run row36647Orientation.signs 8 0x508686a560757694507486547083857380738072607287427451534170217120312032847654725471547083827374924382437287423270))).map Grid.toRows)
private def box36647_14_gram117_run32 : Option (Grid 11) := box36647_14_gram117_run32Rows.map Grid.ofRows
private theorem box36647_14_gram117_run32_eq : (box36647_14_gram117_run24.bind (run row36647Orientation.signs 8 0x508686a560757694507486547083857380738072607287427451534170217120312032847654725471547083827374924382437287423270)) = box36647_14_gram117_run32 := by decide +kernel

private def box36647_14_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram117_run32.bind (run row36647Orientation.signs 8 0x508686a5607576945074865470838573807380726072874274515341702171203120328476547254))).map Grid.toRows)
private def box36647_14_gram117_run40 : Option (Grid 11) := box36647_14_gram117_run40Rows.map Grid.ofRows
private theorem box36647_14_gram117_run40_eq : (box36647_14_gram117_run32.bind (run row36647Orientation.signs 8 0x508686a5607576945074865470838573807380726072874274515341702171203120328476547254)) = box36647_14_gram117_run40 := by decide +kernel

private def box36647_14_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram117_run40.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742))).map Grid.toRows)
private def box36647_14_gram117_run48 : Option (Grid 11) := box36647_14_gram117_run48Rows.map Grid.ofRows
private theorem box36647_14_gram117_run48_eq : (box36647_14_gram117_run40.bind (run row36647Orientation.signs 8 0x508686a56075769450748654708385738073807260728742)) = box36647_14_gram117_run48 := by decide +kernel

private def box36647_14_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram117_run48.bind (run row36647Orientation.signs 4 0x508686a560757694))).map Grid.toRows)
private def box36647_14_gram117_run56 : Option (Grid 11) := box36647_14_gram117_run56Rows.map Grid.ofRows
private theorem box36647_14_gram117_run56_eq : (box36647_14_gram117_run48.bind (run row36647Orientation.signs 4 0x508686a560757694)) = box36647_14_gram117_run56 := by decide +kernel

private theorem box36647_14_gram117_run : box36647_14_gram116_left.bind (run row36647Orientation.signs 60 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495a465a2654265a1652165956461546152) = box36647_14_gram117_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495a465a2654265a1652165956461546152 box36647_14_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495 box36647_14_gram117_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a6 box36647_14_gram117_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a9 box36647_14_gram117_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x508686a560757694507486547083857380738072607287427451534170217120312032847654725471547083827374924382437287423270 box36647_14_gram117_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x508686a5607576945074865470838573807380726072874274515341702171203120328476547254 box36647_14_gram117_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x508686a56075769450748654708385738073807260728742 box36647_14_gram117_run48_eq (box36647_14_gram117_run56_eq)))))))

def box36647_14_gram117 : Tree 11 := .close 60 0x508686a56075769450748654708385738073807260728742745153417021712031203284765472547154708382737492438243728742327043a872547083827374928742327082a998647254708374928742804185a682a681a686a4a96492547254405150217495a465a2654265a1652165956461546152
private theorem box36647_14_gram117_checked : box36647_14_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram116_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram117_run (by decide +kernel)

private def box36647_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram116_right.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a67495a465a2654265a165956461546152))).map Grid.toRows)
private def box36647_14_gram118_run0 : Option (Grid 11) := box36647_14_gram118_run0Rows.map Grid.ofRows
private theorem box36647_14_gram118_run0_eq : (box36647_14_gram116_right.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a67495a465a2654265a165956461546152)) = box36647_14_gram118_run0 := by decide +kernel

private def box36647_14_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run0.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a6))).map Grid.toRows)
private def box36647_14_gram118_run8 : Option (Grid 11) := box36647_14_gram118_run8Rows.map Grid.ofRows
private theorem box36647_14_gram118_run8_eq : (box36647_14_gram118_run0.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a6)) = box36647_14_gram118_run8 := by decide +kernel

private def box36647_14_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run8.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492))).map Grid.toRows)
private def box36647_14_gram118_run16 : Option (Grid 11) := box36647_14_gram118_run16Rows.map Grid.ofRows
private theorem box36647_14_gram118_run16_eq : (box36647_14_gram118_run8.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492)) = box36647_14_gram118_run16 := by decide +kernel

private def box36647_14_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run16.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452))).map Grid.toRows)
private def box36647_14_gram118_run24 : Option (Grid 11) := box36647_14_gram118_run24Rows.map Grid.ofRows
private theorem box36647_14_gram118_run24_eq : (box36647_14_gram118_run16.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452)) = box36647_14_gram118_run24 := by decide +kernel

private def box36647_14_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run24.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a4528742327092547254))).map Grid.toRows)
private def box36647_14_gram118_run32 : Option (Grid 11) := box36647_14_gram118_run32Rows.map Grid.ofRows
private theorem box36647_14_gram118_run32_eq : (box36647_14_gram118_run24.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a4528742327092547254)) = box36647_14_gram118_run32 := by decide +kernel

private def box36647_14_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run32.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254))).map Grid.toRows)
private def box36647_14_gram118_run40 : Option (Grid 11) := box36647_14_gram118_run40Rows.map Grid.ofRows
private theorem box36647_14_gram118_run40_eq : (box36647_14_gram118_run32.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254)) = box36647_14_gram118_run40 := by decide +kernel

private def box36647_14_gram118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run40.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a452874280413270))).map Grid.toRows)
private def box36647_14_gram118_run48 : Option (Grid 11) := box36647_14_gram118_run48Rows.map Grid.ofRows
private theorem box36647_14_gram118_run48_eq : (box36647_14_gram118_run40.bind (run row36647Orientation.signs 8 0x659495747492745171209254725471547083874274518041712042a6708382734072a452874280413270)) = box36647_14_gram118_run48 := by decide +kernel

private def box36647_14_gram118_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run48.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254715470838742745180417120))).map Grid.toRows)
private def box36647_14_gram118_run56 : Option (Grid 11) := box36647_14_gram118_run56Rows.map Grid.ofRows
private theorem box36647_14_gram118_run56_eq : (box36647_14_gram118_run48.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254715470838742745180417120)) = box36647_14_gram118_run56 := by decide +kernel

private def box36647_14_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram118_run56.bind (run row36647Orientation.signs 5 0x65949574749274517120))).map Grid.toRows)
private def box36647_14_gram118_run64 : Option (Grid 11) := box36647_14_gram118_run64Rows.map Grid.ofRows
private theorem box36647_14_gram118_run64_eq : (box36647_14_gram118_run56.bind (run row36647Orientation.signs 5 0x65949574749274517120)) = box36647_14_gram118_run64 := by decide +kernel

private theorem box36647_14_gram118_run : box36647_14_gram116_right.bind (run row36647Orientation.signs 69 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a67495a465a2654265a165956461546152) = box36647_14_gram118_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a67495a465a2654265a165956461546152 box36647_14_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a6 box36647_14_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492 box36647_14_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452 box36647_14_gram118_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a4528742327092547254 box36647_14_gram118_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254 box36647_14_gram118_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x659495747492745171209254725471547083874274518041712042a6708382734072a452874280413270 box36647_14_gram118_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x6594957474927451712092547254715470838742745180417120 box36647_14_gram118_run56_eq (box36647_14_gram118_run64_eq))))))))

def box36647_14_gram118 : Tree 11 := .close 69 0x659495747492745171209254725471547083874274518041712042a6708382734072a45287428041327070838273749240728742804142a67254827374924072a452874232709254725470837492874242a6925472547492a452804182a642a681a686a4925472547492a452405142a692547254a452502121a67495a465a2654265a165956461546152
private theorem box36647_14_gram118_checked : box36647_14_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram116_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram118_run (by decide +kernel)

def box36647_14_gram116 : Tree 11 := .split 0 0x0 5 6 (89710961707705) box36647_14_gram117 box36647_14_gram118
private theorem box36647_14_gram116_checked : box36647_14_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram116_run box36647_14_gram116_left_eq box36647_14_gram116_right_eq box36647_14_gram117_checked box36647_14_gram118_checked

def box36647_14_gram108 : Tree 11 := .split 1 0x4251 4 6 (-188337404563329) box36647_14_gram109 box36647_14_gram116
private theorem box36647_14_gram108_checked : box36647_14_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram108_run box36647_14_gram108_left_eq box36647_14_gram108_right_eq box36647_14_gram109_checked box36647_14_gram116_checked

def box36647_14_gram98 : Tree 11 := .split 2 0x21656152 4 5 (40397740279893) box36647_14_gram99 box36647_14_gram108
theorem box36647_14_gram98_checked : box36647_14_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram98_run box36647_14_gram98_left_eq box36647_14_gram98_right_eq box36647_14_gram99_checked box36647_14_gram108_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

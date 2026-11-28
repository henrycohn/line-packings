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
private def box36647_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram78_left.bind (run row36647Orientation.signs 5 0xa45221a6a26542656154))).map Grid.toRows)
private def box36647_14_gram79_run0 : Option (Grid 11) := box36647_14_gram79_run0Rows.map Grid.ofRows
private theorem box36647_14_gram79_run0_eq : (box36647_14_gram78_left.bind (run row36647Orientation.signs 5 0xa45221a6a26542656154)) = box36647_14_gram79_run0 := by decide +kernel

private theorem box36647_14_gram79_run : box36647_14_gram78_left.bind (run row36647Orientation.signs 5 0xa45221a6a26542656154) = box36647_14_gram79_run0 :=
  box36647_14_gram79_run0_eq

private def box36647_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram79_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram79_left : Option (Grid 11) := box36647_14_gram79_leftRows.map Grid.ofRows
private theorem box36647_14_gram79_left_eq : splitChild? row36647Orientation.signs box36647_14_gram79_run0 0 0 4 5 (40397740279893) false = box36647_14_gram79_left := by decide +kernel

private def box36647_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram79_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram79_right : Option (Grid 11) := box36647_14_gram79_rightRows.map Grid.ofRows
private theorem box36647_14_gram79_right_eq : splitChild? row36647Orientation.signs box36647_14_gram79_run0 0 0 4 5 (40397740279893) true = box36647_14_gram79_right := by decide +kernel

private def box36647_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram79_left.bind (run row36647Orientation.signs 1 0xa465))).map Grid.toRows)
private def box36647_14_gram80_run0 : Option (Grid 11) := box36647_14_gram80_run0Rows.map Grid.ofRows
private theorem box36647_14_gram80_run0_eq : (box36647_14_gram79_left.bind (run row36647Orientation.signs 1 0xa465)) = box36647_14_gram80_run0 := by decide +kernel

private theorem box36647_14_gram80_run : box36647_14_gram79_left.bind (run row36647Orientation.signs 1 0xa465) = box36647_14_gram80_run0 :=
  box36647_14_gram80_run0_eq

private def box36647_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram80_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram80_left : Option (Grid 11) := box36647_14_gram80_leftRows.map Grid.ofRows
private theorem box36647_14_gram80_left_eq : splitChild? row36647Orientation.signs box36647_14_gram80_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram80_left := by decide +kernel

private def box36647_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram80_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram80_right : Option (Grid 11) := box36647_14_gram80_rightRows.map Grid.ofRows
private theorem box36647_14_gram80_right_eq : splitChild? row36647Orientation.signs box36647_14_gram80_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram80_right := by decide +kernel

private def box36647_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram80_left.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a67254749285648654925485a642a67495a465426586a486949564))).map Grid.toRows)
private def box36647_14_gram81_run0 : Option (Grid 11) := box36647_14_gram81_run0Rows.map Grid.ofRows
private theorem box36647_14_gram81_run0_eq : (box36647_14_gram80_left.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a67254749285648654925485a642a67495a465426586a486949564)) = box36647_14_gram81_run0 := by decide +kernel

private def box36647_14_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram81_run0.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a672547492856486549254))).map Grid.toRows)
private def box36647_14_gram81_run8 : Option (Grid 11) := box36647_14_gram81_run8Rows.map Grid.ofRows
private theorem box36647_14_gram81_run8_eq : (box36647_14_gram81_run0.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a672547492856486549254)) = box36647_14_gram81_run8 := by decide +kernel

private def box36647_14_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram81_run8.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a68654))).map Grid.toRows)
private def box36647_14_gram81_run16 : Option (Grid 11) := box36647_14_gram81_run16Rows.map Grid.ofRows
private theorem box36647_14_gram81_run16_eq : (box36647_14_gram81_run8.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a68654)) = box36647_14_gram81_run16 := by decide +kernel

private def box36647_14_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram81_run16.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a68654))).map Grid.toRows)
private def box36647_14_gram81_run24 : Option (Grid 11) := box36647_14_gram81_run24Rows.map Grid.ofRows
private theorem box36647_14_gram81_run24_eq : (box36647_14_gram81_run16.bind (run row36647Orientation.signs 8 0x7254749285a686547254749285a686547254749285a68654)) = box36647_14_gram81_run24 := by decide +kernel

private def box36647_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram81_run24.bind (run row36647Orientation.signs 4 0x7254749285a68654))).map Grid.toRows)
private def box36647_14_gram81_run32 : Option (Grid 11) := box36647_14_gram81_run32Rows.map Grid.ofRows
private theorem box36647_14_gram81_run32_eq : (box36647_14_gram81_run24.bind (run row36647Orientation.signs 4 0x7254749285a68654)) = box36647_14_gram81_run32 := by decide +kernel

private theorem box36647_14_gram81_run : box36647_14_gram80_left.bind (run row36647Orientation.signs 36 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a67254749285648654925485a642a67495a465426586a486949564) = box36647_14_gram81_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a67254749285648654925485a642a67495a465426586a486949564 box36647_14_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a672547492856486549254 box36647_14_gram81_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a68654 box36647_14_gram81_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x7254749285a686547254749285a686547254749285a68654 box36647_14_gram81_run24_eq (box36647_14_gram81_run32_eq))))

private def box36647_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram81_run32 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram81_left : Option (Grid 11) := box36647_14_gram81_leftRows.map Grid.ofRows
private theorem box36647_14_gram81_left_eq : splitChild? row36647Orientation.signs box36647_14_gram81_run32 0 0 5 6 (65054350993799) false = box36647_14_gram81_left := by decide +kernel

private def box36647_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram81_run32 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram81_right : Option (Grid 11) := box36647_14_gram81_rightRows.map Grid.ofRows
private theorem box36647_14_gram81_right_eq : splitChild? row36647Orientation.signs box36647_14_gram81_run32 0 0 5 6 (65054350993799) true = box36647_14_gram81_right := by decide +kernel

private def box36647_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram81_left.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a26542652165986495648654725461547492))).map Grid.toRows)
private def box36647_14_gram82_run0 : Option (Grid 11) := box36647_14_gram82_run0Rows.map Grid.ofRows
private theorem box36647_14_gram82_run0_eq : (box36647_14_gram81_left.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a26542652165986495648654725461547492)) = box36647_14_gram82_run0 := by decide +kernel

private def box36647_14_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram82_run0.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a265))).map Grid.toRows)
private def box36647_14_gram82_run8 : Option (Grid 11) := box36647_14_gram82_run8Rows.map Grid.ofRows
private theorem box36647_14_gram82_run8_eq : (box36647_14_gram82_run0.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a265)) = box36647_14_gram82_run8 := by decide +kernel

private def box36647_14_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram82_run8.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254))).map Grid.toRows)
private def box36647_14_gram82_run16 : Option (Grid 11) := box36647_14_gram82_run16Rows.map Grid.ofRows
private theorem box36647_14_gram82_run16_eq : (box36647_14_gram82_run8.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254)) = box36647_14_gram82_run16 := by decide +kernel

private def box36647_14_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram82_run16.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254))).map Grid.toRows)
private def box36647_14_gram82_run24 : Option (Grid 11) := box36647_14_gram82_run24Rows.map Grid.ofRows
private theorem box36647_14_gram82_run24_eq : (box36647_14_gram82_run16.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254)) = box36647_14_gram82_run24 := by decide +kernel

private def box36647_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram82_run24.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a692864385328495749864865482737492938293724372))).map Grid.toRows)
private def box36647_14_gram82_run32 : Option (Grid 11) := box36647_14_gram82_run32Rows.map Grid.ofRows
private theorem box36647_14_gram82_run32_eq : (box36647_14_gram82_run24.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a692864385328495749864865482737492938293724372)) = box36647_14_gram82_run32 := by decide +kernel

private def box36647_14_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram82_run32.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a6928643853284))).map Grid.toRows)
private def box36647_14_gram82_run40 : Option (Grid 11) := box36647_14_gram82_run40Rows.map Grid.ofRows
private theorem box36647_14_gram82_run40_eq : (box36647_14_gram82_run32.bind (run row36647Orientation.signs 8 0x317571657694537474534351534131203298539782a6928643853284)) = box36647_14_gram82_run40 := by decide +kernel

private def box36647_14_gram82_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram82_run40.bind (run row36647Orientation.signs 6 0x317571657694537474534351))).map Grid.toRows)
private def box36647_14_gram82_run48 : Option (Grid 11) := box36647_14_gram82_run48Rows.map Grid.ofRows
private theorem box36647_14_gram82_run48_eq : (box36647_14_gram82_run40.bind (run row36647Orientation.signs 6 0x317571657694537474534351)) = box36647_14_gram82_run48 := by decide +kernel

private theorem box36647_14_gram82_run : box36647_14_gram81_left.bind (run row36647Orientation.signs 54 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a26542652165986495648654725461547492) = box36647_14_gram82_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a26542652165986495648654725461547492 box36647_14_gram82_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a265 box36647_14_gram82_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254 box36647_14_gram82_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254 box36647_14_gram82_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x317571657694537474534351534131203298539782a692864385328495749864865482737492938293724372 box36647_14_gram82_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x317571657694537474534351534131203298539782a6928643853284 box36647_14_gram82_run40_eq (box36647_14_gram82_run48_eq))))))

def box36647_14_gram82 : Tree 11 := .close 54 0x317571657694537474534351534131203298539782a69286438532849574986486548273749293829372437287423270539785a682a6986486547254715474929382704285a682a686549254725474924051502143a885a6a465a26542652165986495648654725461547492
private theorem box36647_14_gram82_checked : box36647_14_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram82_run (by decide +kernel)

private def box36647_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram81_right.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a885a642a6a465a2654265216595646154))).map Grid.toRows)
private def box36647_14_gram83_run0 : Option (Grid 11) := box36647_14_gram83_run0Rows.map Grid.ofRows
private theorem box36647_14_gram83_run0_eq : (box36647_14_gram81_right.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a885a642a6a465a2654265216595646154)) = box36647_14_gram83_run0 := by decide +kernel

private def box36647_14_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram83_run0.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a8))).map Grid.toRows)
private def box36647_14_gram83_run8 : Option (Grid 11) := box36647_14_gram83_run8Rows.map Grid.ofRows
private theorem box36647_14_gram83_run8_eq : (box36647_14_gram83_run0.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a8)) = box36647_14_gram83_run8 := by decide +kernel

private def box36647_14_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram83_run8.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165))).map Grid.toRows)
private def box36647_14_gram83_run16 : Option (Grid 11) := box36647_14_gram83_run16Rows.map Grid.ofRows
private theorem box36647_14_gram83_run16_eq : (box36647_14_gram83_run8.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165)) = box36647_14_gram83_run16 := by decide +kernel

private def box36647_14_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram83_run16.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a6986487548654))).map Grid.toRows)
private def box36647_14_gram83_run24 : Option (Grid 11) := box36647_14_gram83_run24Rows.map Grid.ofRows
private theorem box36647_14_gram83_run24_eq : (box36647_14_gram83_run16.bind (run row36647Orientation.signs 8 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a6986487548654)) = box36647_14_gram83_run24 := by decide +kernel

private def box36647_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram83_run24.bind (run row36647Orientation.signs 8 0x32103274725431547492437274323270312053974385725432547083))).map Grid.toRows)
private def box36647_14_gram83_run32 : Option (Grid 11) := box36647_14_gram83_run32Rows.map Grid.ofRows
private theorem box36647_14_gram83_run32_eq : (box36647_14_gram83_run24.bind (run row36647Orientation.signs 8 0x32103274725431547492437274323270312053974385725432547083)) = box36647_14_gram83_run32 := by decide +kernel

private def box36647_14_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram83_run32.bind (run row36647Orientation.signs 6 0x321032747254315474924372))).map Grid.toRows)
private def box36647_14_gram83_run40 : Option (Grid 11) := box36647_14_gram83_run40Rows.map Grid.ofRows
private theorem box36647_14_gram83_run40_eq : (box36647_14_gram83_run32.bind (run row36647Orientation.signs 6 0x321032747254315474924372)) = box36647_14_gram83_run40 := by decide +kernel

private theorem box36647_14_gram83_run : box36647_14_gram81_right.bind (run row36647Orientation.signs 46 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a885a642a6a465a2654265216595646154) = box36647_14_gram83_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a885a642a6a465a2654265216595646154 box36647_14_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a8 box36647_14_gram83_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165 box36647_14_gram83_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a6986487548654 box36647_14_gram83_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x32103274725431547492437274323270312053974385725432547083 box36647_14_gram83_run32_eq (box36647_14_gram83_run40_eq)))))

def box36647_14_gram83 : Tree 11 := .close 46 0x3210327472543154749243727432327031205397438572543254708374929382539785a682a69864875486547254879274929382804185a682a68165986486549254725474924051502143a885a642a6a465a2654265216595646154
private theorem box36647_14_gram83_checked : box36647_14_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram83_run (by decide +kernel)

def box36647_14_gram81 : Tree 11 := .split 36 0x7254749285a686547254749285a686547254749285a686547254749285a686547254749285a686547254749285a67254749285648654925485a642a67495a465426586a486949564 5 6 (65054350993799) box36647_14_gram82 box36647_14_gram83
private theorem box36647_14_gram81_checked : box36647_14_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram81_run box36647_14_gram81_left_eq box36647_14_gram81_right_eq box36647_14_gram82_checked box36647_14_gram83_checked

private def box36647_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram80_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492725474927254749285a686a49254915442a67495a46542659564))).map Grid.toRows)
private def box36647_14_gram84_run0 : Option (Grid 11) := box36647_14_gram84_run0Rows.map Grid.ofRows
private theorem box36647_14_gram84_run0_eq : (box36647_14_gram80_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492725474927254749285a686a49254915442a67495a46542659564)) = box36647_14_gram84_run0 := by decide +kernel

private def box36647_14_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram84_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492725474927254749285a6))).map Grid.toRows)
private def box36647_14_gram84_run8 : Option (Grid 11) := box36647_14_gram84_run8Rows.map Grid.ofRows
private theorem box36647_14_gram84_run8_eq : (box36647_14_gram84_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749272547492725474927254749285a6)) = box36647_14_gram84_run8 := by decide +kernel

private def box36647_14_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram84_run8.bind (run row36647Orientation.signs 7 0x7254749272547492725474927254))).map Grid.toRows)
private def box36647_14_gram84_run16 : Option (Grid 11) := box36647_14_gram84_run16Rows.map Grid.ofRows
private theorem box36647_14_gram84_run16_eq : (box36647_14_gram84_run8.bind (run row36647Orientation.signs 7 0x7254749272547492725474927254)) = box36647_14_gram84_run16 := by decide +kernel

private theorem box36647_14_gram84_run : box36647_14_gram80_right.bind (run row36647Orientation.signs 23 0x7254749272547492725474927254749272547492725474927254749285a686a49254915442a67495a46542659564) = box36647_14_gram84_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x7254749272547492725474927254749272547492725474927254749285a686a49254915442a67495a46542659564 box36647_14_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x7254749272547492725474927254749272547492725474927254749285a6 box36647_14_gram84_run8_eq (box36647_14_gram84_run16_eq))

private def box36647_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram84_run16 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram84_left : Option (Grid 11) := box36647_14_gram84_leftRows.map Grid.ofRows
private theorem box36647_14_gram84_left_eq : splitChild? row36647Orientation.signs box36647_14_gram84_run16 0 0 5 6 (65054350993799) false = box36647_14_gram84_left := by decide +kernel

private def box36647_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram84_run16 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram84_right : Option (Grid 11) := box36647_14_gram84_rightRows.map Grid.ofRows
private theorem box36647_14_gram84_right_eq : splitChild? row36647Orientation.signs box36647_14_gram84_run16 0 0 5 6 (65054350993799) true = box36647_14_gram84_right := by decide +kernel

private def box36647_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram84_left.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465a2654265216595648564725461547492))).map Grid.toRows)
private def box36647_14_gram85_run0 : Option (Grid 11) := box36647_14_gram85_run0Rows.map Grid.ofRows
private theorem box36647_14_gram85_run0_eq : (box36647_14_gram84_left.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465a2654265216595648564725461547492)) = box36647_14_gram85_run0 := by decide +kernel

private def box36647_14_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram85_run0.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465))).map Grid.toRows)
private def box36647_14_gram85_run8 : Option (Grid 11) := box36647_14_gram85_run8Rows.map Grid.ofRows
private theorem box36647_14_gram85_run8_eq : (box36647_14_gram85_run0.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465)) = box36647_14_gram85_run8 := by decide +kernel

private def box36647_14_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram85_run8.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a9649864865492547254))).map Grid.toRows)
private def box36647_14_gram85_run16 : Option (Grid 11) := box36647_14_gram85_run16Rows.map Grid.ofRows
private theorem box36647_14_gram85_run16_eq : (box36647_14_gram85_run8.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a9649864865492547254)) = box36647_14_gram85_run16 := by decide +kernel

private def box36647_14_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram85_run16.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a9986472547083827374928092874290413270))).map Grid.toRows)
private def box36647_14_gram85_run24 : Option (Grid 11) := box36647_14_gram85_run24Rows.map Grid.ofRows
private theorem box36647_14_gram85_run24_eq : (box36647_14_gram85_run16.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a9986472547083827374928092874290413270)) = box36647_14_gram85_run24 := by decide +kernel

private def box36647_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram85_run24.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a99864))).map Grid.toRows)
private def box36647_14_gram85_run32 : Option (Grid 11) := box36647_14_gram85_run32Rows.map Grid.ofRows
private theorem box36647_14_gram85_run32_eq : (box36647_14_gram85_run24.bind (run row36647Orientation.signs 8 0x9465659495747492745171207254715470838073749280929072874282a99864)) = box36647_14_gram85_run32 := by decide +kernel

private def box36647_14_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram85_run32.bind (run row36647Orientation.signs 8 0x94656594957474927451712072547154))).map Grid.toRows)
private def box36647_14_gram85_run40 : Option (Grid 11) := box36647_14_gram85_run40Rows.map Grid.ofRows
private theorem box36647_14_gram85_run40_eq : (box36647_14_gram85_run32.bind (run row36647Orientation.signs 8 0x94656594957474927451712072547154)) = box36647_14_gram85_run40 := by decide +kernel

private theorem box36647_14_gram85_run : box36647_14_gram84_left.bind (run row36647Orientation.signs 48 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465a2654265216595648564725461547492) = box36647_14_gram85_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465a2654265216595648564725461547492 box36647_14_gram85_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465 box36647_14_gram85_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a9649864865492547254 box36647_14_gram85_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x9465659495747492745171207254715470838073749280929072874282a9986472547083827374928092874290413270 box36647_14_gram85_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x9465659495747492745171207254715470838073749280929072874282a99864 box36647_14_gram85_run32_eq (box36647_14_gram85_run40_eq)))))

def box36647_14_gram85 : Tree 11 := .close 48 0x9465659495747492745171207254715470838073749280929072874282a998647254708382737492809287429041327082a982a686a4a96498648654925472549154749270424051502185a686a5a465a2654265216595648564725461547492
private theorem box36647_14_gram85_checked : box36647_14_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram85_run (by decide +kernel)

private def box36647_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram84_right.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254605240515021a465a265426521656154))).map Grid.toRows)
private def box36647_14_gram86_run0 : Option (Grid 11) := box36647_14_gram86_run0Rows.map Grid.ofRows
private theorem box36647_14_gram86_run0_eq : (box36647_14_gram84_right.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254605240515021a465a265426521656154)) = box36647_14_gram86_run0 := by decide +kernel

private def box36647_14_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram86_run0.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254))).map Grid.toRows)
private def box36647_14_gram86_run8 : Option (Grid 11) := box36647_14_gram86_run8Rows.map Grid.ofRows
private theorem box36647_14_gram86_run8_eq : (box36647_14_gram86_run0.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254)) = box36647_14_gram86_run8 := by decide +kernel

private def box36647_14_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram86_run8.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062))).map Grid.toRows)
private def box36647_14_gram86_run16 : Option (Grid 11) := box36647_14_gram86_run16Rows.map Grid.ofRows
private theorem box36647_14_gram86_run16_eq : (box36647_14_gram86_run8.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062)) = box36647_14_gram86_run16 := by decide +kernel

private def box36647_14_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram86_run16.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a998648654725470838273749280928742))).map Grid.toRows)
private def box36647_14_gram86_run24 : Option (Grid 11) := box36647_14_gram86_run24Rows.map Grid.ofRows
private theorem box36647_14_gram86_run24_eq : (box36647_14_gram86_run16.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a998648654725470838273749280928742)) = box36647_14_gram86_run24 := by decide +kernel

private def box36647_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram86_run24.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a9))).map Grid.toRows)
private def box36647_14_gram86_run32 : Option (Grid 11) := box36647_14_gram86_run32Rows.map Grid.ofRows
private theorem box36647_14_gram86_run32_eq : (box36647_14_gram86_run24.bind (run row36647Orientation.signs 8 0x9574745171207254715470838073749280929072874282a9)) = box36647_14_gram86_run32 := by decide +kernel

private def box36647_14_gram86_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram86_run32.bind (run row36647Orientation.signs 4 0x9574745171207254))).map Grid.toRows)
private def box36647_14_gram86_run40 : Option (Grid 11) := box36647_14_gram86_run40Rows.map Grid.ofRows
private theorem box36647_14_gram86_run40_eq : (box36647_14_gram86_run32.bind (run row36647Orientation.signs 4 0x9574745171207254)) = box36647_14_gram86_run40 := by decide +kernel

private theorem box36647_14_gram86_run : box36647_14_gram84_right.bind (run row36647Orientation.signs 44 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254605240515021a465a265426521656154) = box36647_14_gram86_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254605240515021a465a265426521656154 box36647_14_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254 box36647_14_gram86_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062 box36647_14_gram86_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x9574745171207254715470838073749280929072874282a998648654725470838273749280928742 box36647_14_gram86_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x9574745171207254715470838073749280929072874282a9 box36647_14_gram86_run32_eq (box36647_14_gram86_run40_eq)))))

def box36647_14_gram86 : Tree 11 := .close 44 0x9574745171207254715470838073749280929072874282a99864865472547083827374928092874282a980a985a682a6986472547492a062a0525061904186a4a984a96492547254605240515021a465a265426521656154
private theorem box36647_14_gram86_checked : box36647_14_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram86_run (by decide +kernel)

def box36647_14_gram84 : Tree 11 := .split 23 0x7254749272547492725474927254749272547492725474927254749285a686a49254915442a67495a46542659564 5 6 (65054350993799) box36647_14_gram85 box36647_14_gram86
private theorem box36647_14_gram84_checked : box36647_14_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram84_run box36647_14_gram84_left_eq box36647_14_gram84_right_eq box36647_14_gram85_checked box36647_14_gram86_checked

def box36647_14_gram80 : Tree 11 := .split 1 0xa465 4 6 (-188337404563329) box36647_14_gram81 box36647_14_gram84
private theorem box36647_14_gram80_checked : box36647_14_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram80_run box36647_14_gram80_left_eq box36647_14_gram80_right_eq box36647_14_gram81_checked box36647_14_gram84_checked

private def box36647_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram79_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram87_run0 : Option (Grid 11) := box36647_14_gram87_run0Rows.map Grid.ofRows
private theorem box36647_14_gram87_run0_eq : (box36647_14_gram79_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram87_run0 := by decide +kernel

private theorem box36647_14_gram87_run : box36647_14_gram79_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram87_run0 :=
  box36647_14_gram87_run0_eq

private def box36647_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram87_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram87_left : Option (Grid 11) := box36647_14_gram87_leftRows.map Grid.ofRows
private theorem box36647_14_gram87_left_eq : splitChild? row36647Orientation.signs box36647_14_gram87_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram87_left := by decide +kernel

private def box36647_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram87_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram87_right : Option (Grid 11) := box36647_14_gram87_rightRows.map Grid.ofRows
private theorem box36647_14_gram87_right_eq : splitChild? row36647Orientation.signs box36647_14_gram87_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram87_right := by decide +kernel

private def box36647_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram87_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_14_gram88_run0 : Option (Grid 11) := box36647_14_gram88_run0Rows.map Grid.ofRows
private theorem box36647_14_gram88_run0_eq : (box36647_14_gram87_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_14_gram88_run0 := by decide +kernel

private theorem box36647_14_gram88_run : box36647_14_gram87_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_14_gram88_run0 :=
  box36647_14_gram88_run0_eq

private def box36647_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram88_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram88_left : Option (Grid 11) := box36647_14_gram88_leftRows.map Grid.ofRows
private theorem box36647_14_gram88_left_eq : splitChild? row36647Orientation.signs box36647_14_gram88_run0 0 0 5 6 (65054350993799) false = box36647_14_gram88_left := by decide +kernel

private def box36647_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram88_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram88_right : Option (Grid 11) := box36647_14_gram88_rightRows.map Grid.ofRows
private theorem box36647_14_gram88_right_eq : splitChild? row36647Orientation.signs box36647_14_gram88_run0 0 0 5 6 (65054350993799) true = box36647_14_gram88_right := by decide +kernel

private def box36647_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram88_left.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a0626052605140515021a465a2654265216595646154))).map Grid.toRows)
private def box36647_14_gram89_run0 : Option (Grid 11) := box36647_14_gram89_run0Rows.map Grid.ofRows
private theorem box36647_14_gram89_run0_eq : (box36647_14_gram88_left.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a0626052605140515021a465a2654265216595646154)) = box36647_14_gram89_run0 := by decide +kernel

private def box36647_14_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run0.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a06260526051))).map Grid.toRows)
private def box36647_14_gram89_run8 : Option (Grid 11) := box36647_14_gram89_run8Rows.map Grid.ofRows
private theorem box36647_14_gram89_run8_eq : (box36647_14_gram89_run0.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a06260526051)) = box36647_14_gram89_run8 := by decide +kernel

private def box36647_14_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run8.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a6))).map Grid.toRows)
private def box36647_14_gram89_run16 : Option (Grid 11) := box36647_14_gram89_run16Rows.map Grid.ofRows
private theorem box36647_14_gram89_run16_eq : (box36647_14_gram89_run8.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a6)) = box36647_14_gram89_run16 := by decide +kernel

private def box36647_14_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run16.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a9))).map Grid.toRows)
private def box36647_14_gram89_run24 : Option (Grid 11) := box36647_14_gram89_run24Rows.map Grid.ofRows
private theorem box36647_14_gram89_run24_eq : (box36647_14_gram89_run16.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a9)) = box36647_14_gram89_run24 := by decide +kernel

private def box36647_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run24.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a6))).map Grid.toRows)
private def box36647_14_gram89_run32 : Option (Grid 11) := box36647_14_gram89_run32Rows.map Grid.ofRows
private theorem box36647_14_gram89_run32_eq : (box36647_14_gram89_run24.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a6)) = box36647_14_gram89_run32 := by decide +kernel

private def box36647_14_gram89_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run32.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a672547083827374928742327098648654))).map Grid.toRows)
private def box36647_14_gram89_run40 : Option (Grid 11) := box36647_14_gram89_run40Rows.map Grid.ofRows
private theorem box36647_14_gram89_run40_eq : (box36647_14_gram89_run32.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a672547083827374928742327098648654)) = box36647_14_gram89_run40 := by decide +kernel

private def box36647_14_gram89_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run40.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a6))).map Grid.toRows)
private def box36647_14_gram89_run48 : Option (Grid 11) := box36647_14_gram89_run48Rows.map Grid.ofRows
private theorem box36647_14_gram89_run48_eq : (box36647_14_gram89_run40.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a6)) = box36647_14_gram89_run48 := by decide +kernel

private def box36647_14_gram89_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run48.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a698648654))).map Grid.toRows)
private def box36647_14_gram89_run56 : Option (Grid 11) := box36647_14_gram89_run56Rows.map Grid.ofRows
private theorem box36647_14_gram89_run56_eq : (box36647_14_gram89_run48.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083827374928742327080a985a698648654)) = box36647_14_gram89_run56 := by decide +kernel

private def box36647_14_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run56.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083))).map Grid.toRows)
private def box36647_14_gram89_run64 : Option (Grid 11) := box36647_14_gram89_run64Rows.map Grid.ofRows
private theorem box36647_14_gram89_run64_eq : (box36647_14_gram89_run56.bind (run row36647Orientation.signs 8 0x85a686547083827374928742327085a6865472547083)) = box36647_14_gram89_run64 := by decide +kernel

private def box36647_14_gram89_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_run64.bind (run row36647Orientation.signs 3 0x85a686547083))).map Grid.toRows)
private def box36647_14_gram89_run72 : Option (Grid 11) := box36647_14_gram89_run72Rows.map Grid.ofRows
private theorem box36647_14_gram89_run72_eq : (box36647_14_gram89_run64.bind (run row36647Orientation.signs 3 0x85a686547083)) = box36647_14_gram89_run72 := by decide +kernel

private theorem box36647_14_gram89_run : box36647_14_gram88_left.bind (run row36647Orientation.signs 75 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a0626052605140515021a465a2654265216595646154) = box36647_14_gram89_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a0626052605140515021a465a2654265216595646154 box36647_14_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a06260526051 box36647_14_gram89_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a6 box36647_14_gram89_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a9 box36647_14_gram89_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a6 box36647_14_gram89_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a672547083827374928742327098648654 box36647_14_gram89_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a6 box36647_14_gram89_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x85a686547083827374928742327085a6865472547083827374928742327080a985a698648654 box36647_14_gram89_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x85a686547083827374928742327085a6865472547083 box36647_14_gram89_run64_eq (box36647_14_gram89_run72_eq)))))))))

private def box36647_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram89_run72 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram89_left : Option (Grid 11) := box36647_14_gram89_leftRows.map Grid.ofRows
private theorem box36647_14_gram89_left_eq : splitChild? row36647Orientation.signs box36647_14_gram89_run72 0 0 4 5 (46561892958369) false = box36647_14_gram89_left := by decide +kernel

private def box36647_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram89_run72 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram89_right : Option (Grid 11) := box36647_14_gram89_rightRows.map Grid.ofRows
private theorem box36647_14_gram89_right_eq : splitChild? row36647Orientation.signs box36647_14_gram89_run72 0 0 4 5 (46561892958369) true = box36647_14_gram89_right := by decide +kernel

private def box36647_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_left.bind (run row36647Orientation.signs 8 0x72107154708380737492809298428742904182a6865492547254915482737492405240515021426521659564925472546154))).map Grid.toRows)
private def box36647_14_gram90_run0 : Option (Grid 11) := box36647_14_gram90_run0Rows.map Grid.ofRows
private theorem box36647_14_gram90_run0_eq : (box36647_14_gram89_left.bind (run row36647Orientation.signs 8 0x72107154708380737492809298428742904182a6865492547254915482737492405240515021426521659564925472546154)) = box36647_14_gram90_run0 := by decide +kernel

private def box36647_14_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram90_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492809298428742904182a68654925472549154827374924052))).map Grid.toRows)
private def box36647_14_gram90_run8 : Option (Grid 11) := box36647_14_gram90_run8Rows.map Grid.ofRows
private theorem box36647_14_gram90_run8_eq : (box36647_14_gram90_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492809298428742904182a68654925472549154827374924052)) = box36647_14_gram90_run8 := by decide +kernel

private def box36647_14_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram90_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928092984287429041))).map Grid.toRows)
private def box36647_14_gram90_run16 : Option (Grid 11) := box36647_14_gram90_run16Rows.map Grid.ofRows
private theorem box36647_14_gram90_run16_eq : (box36647_14_gram90_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928092984287429041)) = box36647_14_gram90_run16 := by decide +kernel

private def box36647_14_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram90_run16.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_14_gram90_run24 : Option (Grid 11) := box36647_14_gram90_run24Rows.map Grid.ofRows
private theorem box36647_14_gram90_run24_eq : (box36647_14_gram90_run16.bind (run row36647Orientation.signs 1 0x7210)) = box36647_14_gram90_run24 := by decide +kernel

private theorem box36647_14_gram90_run : box36647_14_gram89_left.bind (run row36647Orientation.signs 25 0x72107154708380737492809298428742904182a6865492547254915482737492405240515021426521659564925472546154) = box36647_14_gram90_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x72107154708380737492809298428742904182a6865492547254915482737492405240515021426521659564925472546154 box36647_14_gram90_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x72107154708380737492809298428742904182a68654925472549154827374924052 box36647_14_gram90_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x721071547083807374928092984287429041 box36647_14_gram90_run16_eq (box36647_14_gram90_run24_eq)))

def box36647_14_gram90 : Tree 11 := .close 25 0x72107154708380737492809298428742904182a6865492547254915482737492405240515021426521659564925472546154
private theorem box36647_14_gram90_checked : box36647_14_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram90_run (by decide +kernel)

private def box36647_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram89_right.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a16521659864956486549254725461547083827387423270))).map Grid.toRows)
private def box36647_14_gram91_run0 : Option (Grid 11) := box36647_14_gram91_run0Rows.map Grid.ofRows
private theorem box36647_14_gram91_run0_eq : (box36647_14_gram89_right.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a16521659864956486549254725461547083827387423270)) = box36647_14_gram91_run0 := by decide +kernel

private def box36647_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram91_run0.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a165216598649564))).map Grid.toRows)
private def box36647_14_gram91_run8 : Option (Grid 11) := box36647_14_gram91_run8Rows.map Grid.ofRows
private theorem box36647_14_gram91_run8_eq : (box36647_14_gram91_run0.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a165216598649564)) = box36647_14_gram91_run8 := by decide +kernel

private def box36647_14_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram91_run8.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a9))).map Grid.toRows)
private def box36647_14_gram91_run16 : Option (Grid 11) := box36647_14_gram91_run16Rows.map Grid.ofRows
private theorem box36647_14_gram91_run16_eq : (box36647_14_gram91_run8.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a9)) = box36647_14_gram91_run16 := by decide +kernel

private def box36647_14_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram91_run16.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a964986486549254725491547083))).map Grid.toRows)
private def box36647_14_gram91_run24 : Option (Grid 11) := box36647_14_gram91_run24Rows.map Grid.ofRows
private theorem box36647_14_gram91_run24_eq : (box36647_14_gram91_run16.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a964986486549254725491547083)) = box36647_14_gram91_run24 := by decide +kernel

private def box36647_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram91_run24.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a1))).map Grid.toRows)
private def box36647_14_gram91_run32 : Option (Grid 11) := box36647_14_gram91_run32Rows.map Grid.ofRows
private theorem box36647_14_gram91_run32_eq : (box36647_14_gram91_run24.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154708380737492809290729842874290a1)) = box36647_14_gram91_run32 := by decide +kernel

private def box36647_14_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram91_run32.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154))).map Grid.toRows)
private def box36647_14_gram91_run40 : Option (Grid 11) := box36647_14_gram91_run40Rows.map Grid.ofRows
private theorem box36647_14_gram91_run40_eq : (box36647_14_gram91_run32.bind (run row36647Orientation.signs 8 0x704240717451425140212170712072547154)) = box36647_14_gram91_run40 := by decide +kernel

private def box36647_14_gram91_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram91_run40.bind (run row36647Orientation.signs 1 0x7042))).map Grid.toRows)
private def box36647_14_gram91_run48 : Option (Grid 11) := box36647_14_gram91_run48Rows.map Grid.ofRows
private theorem box36647_14_gram91_run48_eq : (box36647_14_gram91_run40.bind (run row36647Orientation.signs 1 0x7042)) = box36647_14_gram91_run48 := by decide +kernel

private theorem box36647_14_gram91_run : box36647_14_gram89_right.bind (run row36647Orientation.signs 49 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a16521659864956486549254725461547083827387423270) = box36647_14_gram91_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a16521659864956486549254725461547083827387423270 box36647_14_gram91_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a165216598649564 box36647_14_gram91_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a9 box36647_14_gram91_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a964986486549254725491547083 box36647_14_gram91_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x704240717451425140212170712072547154708380737492809290729842874290a1 box36647_14_gram91_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x704240717451425140212170712072547154 box36647_14_gram91_run40_eq (box36647_14_gram91_run48_eq))))))

def box36647_14_gram91 : Tree 11 := .close 49 0x704240717451425140212170712072547154708380737492809290729842874290a182a9a96498648654925472549154708382737492a062605287425021327080a985a682a6a4654265a16521659864956486549254725461547083827387423270
private theorem box36647_14_gram91_checked : box36647_14_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram91_run (by decide +kernel)

def box36647_14_gram89 : Tree 11 := .split 75 0x85a686547083827374928742327085a6865472547083827374928742327080a985a69864865472547083827374928742327080a985a67254708382737492874232709864865472547083827374928742327080a985a682a698648654725470837492874280a985a6986486547254749290a1904185a682a686a4a96492549154a0626052605140515021a465a2654265216595646154 4 5 (46561892958369) box36647_14_gram90 box36647_14_gram91
private theorem box36647_14_gram89_checked : box36647_14_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram89_run box36647_14_gram89_left_eq box36647_14_gram89_right_eq box36647_14_gram90_checked box36647_14_gram91_checked

private def box36647_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram88_right.bind (run row36647Orientation.signs 8 0x85a6725474927254749286a4925472544051502142a67495a465a2654265216595646154))).map Grid.toRows)
private def box36647_14_gram92_run0 : Option (Grid 11) := box36647_14_gram92_run0Rows.map Grid.ofRows
private theorem box36647_14_gram92_run0_eq : (box36647_14_gram88_right.bind (run row36647Orientation.signs 8 0x85a6725474927254749286a4925472544051502142a67495a465a2654265216595646154)) = box36647_14_gram92_run0 := by decide +kernel

private def box36647_14_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram92_run0.bind (run row36647Orientation.signs 8 0x85a6725474927254749286a49254725440515021))).map Grid.toRows)
private def box36647_14_gram92_run8 : Option (Grid 11) := box36647_14_gram92_run8Rows.map Grid.ofRows
private theorem box36647_14_gram92_run8_eq : (box36647_14_gram92_run0.bind (run row36647Orientation.signs 8 0x85a6725474927254749286a49254725440515021)) = box36647_14_gram92_run8 := by decide +kernel

private def box36647_14_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram92_run8.bind (run row36647Orientation.signs 2 0x85a67254))).map Grid.toRows)
private def box36647_14_gram92_run16 : Option (Grid 11) := box36647_14_gram92_run16Rows.map Grid.ofRows
private theorem box36647_14_gram92_run16_eq : (box36647_14_gram92_run8.bind (run row36647Orientation.signs 2 0x85a67254)) = box36647_14_gram92_run16 := by decide +kernel

private theorem box36647_14_gram92_run : box36647_14_gram88_right.bind (run row36647Orientation.signs 18 0x85a6725474927254749286a4925472544051502142a67495a465a2654265216595646154) = box36647_14_gram92_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6725474927254749286a4925472544051502142a67495a465a2654265216595646154 box36647_14_gram92_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6725474927254749286a49254725440515021 box36647_14_gram92_run8_eq (box36647_14_gram92_run16_eq))

private def box36647_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram92_run16 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram92_left : Option (Grid 11) := box36647_14_gram92_leftRows.map Grid.ofRows
private theorem box36647_14_gram92_left_eq : splitChild? row36647Orientation.signs box36647_14_gram92_run16 0 0 4 5 (46561892958369) false = box36647_14_gram92_left := by decide +kernel

private def box36647_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram92_run16 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram92_right : Option (Grid 11) := box36647_14_gram92_rightRows.map Grid.ofRows
private theorem box36647_14_gram92_right_eq : splitChild? row36647Orientation.signs box36647_14_gram92_run16 0 0 4 5 (46561892958369) true = box36647_14_gram92_right := by decide +kernel

private def box36647_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram92_left.bind (run row36647Orientation.signs 8 0x721072547154708374928742804182a68654925472548154405185a681a64265a165856486546154))).map Grid.toRows)
private def box36647_14_gram93_run0 : Option (Grid 11) := box36647_14_gram93_run0Rows.map Grid.ofRows
private theorem box36647_14_gram93_run0_eq : (box36647_14_gram92_left.bind (run row36647Orientation.signs 8 0x721072547154708374928742804182a68654925472548154405185a681a64265a165856486546154)) = box36647_14_gram93_run0 := by decide +kernel

private def box36647_14_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram93_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928742804182a68654925472548154))).map Grid.toRows)
private def box36647_14_gram93_run8 : Option (Grid 11) := box36647_14_gram93_run8Rows.map Grid.ofRows
private theorem box36647_14_gram93_run8_eq : (box36647_14_gram93_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928742804182a68654925472548154)) = box36647_14_gram93_run8 := by decide +kernel

private def box36647_14_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram93_run8.bind (run row36647Orientation.signs 4 0x7210725471547083))).map Grid.toRows)
private def box36647_14_gram93_run16 : Option (Grid 11) := box36647_14_gram93_run16Rows.map Grid.ofRows
private theorem box36647_14_gram93_run16_eq : (box36647_14_gram93_run8.bind (run row36647Orientation.signs 4 0x7210725471547083)) = box36647_14_gram93_run16 := by decide +kernel

private theorem box36647_14_gram93_run : box36647_14_gram92_left.bind (run row36647Orientation.signs 20 0x721072547154708374928742804182a68654925472548154405185a681a64265a165856486546154) = box36647_14_gram93_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x721072547154708374928742804182a68654925472548154405185a681a64265a165856486546154 box36647_14_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x721072547154708374928742804182a68654925472548154 box36647_14_gram93_run8_eq (box36647_14_gram93_run16_eq))

def box36647_14_gram93 : Tree 11 := .close 20 0x721072547154708374928742804182a68654925472548154405185a681a64265a165856486546154
private theorem box36647_14_gram93_checked : box36647_14_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram93_run (by decide +kernel)

private def box36647_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram92_right.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a46542652165956486549254725461547492))).map Grid.toRows)
private def box36647_14_gram94_run0 : Option (Grid 11) := box36647_14_gram94_run0Rows.map Grid.ofRows
private theorem box36647_14_gram94_run0_eq : (box36647_14_gram92_right.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a46542652165956486549254725461547492)) = box36647_14_gram94_run0 := by decide +kernel

private def box36647_14_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run0.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a465))).map Grid.toRows)
private def box36647_14_gram94_run8 : Option (Grid 11) := box36647_14_gram94_run8Rows.map Grid.ofRows
private theorem box36647_14_gram94_run8_eq : (box36647_14_gram94_run0.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a465)) = box36647_14_gram94_run8 := by decide +kernel

private def box36647_14_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run8.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a964865492547254915470837492605240528742))).map Grid.toRows)
private def box36647_14_gram94_run16 : Option (Grid 11) := box36647_14_gram94_run16Rows.map Grid.ofRows
private theorem box36647_14_gram94_run16_eq : (box36647_14_gram94_run8.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a964865492547254915470837492605240528742)) = box36647_14_gram94_run16 := by decide +kernel

private def box36647_14_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run16.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a9648654))).map Grid.toRows)
private def box36647_14_gram94_run24 : Option (Grid 11) := box36647_14_gram94_run24Rows.map Grid.ofRows
private theorem box36647_14_gram94_run24_eq : (box36647_14_gram94_run16.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a9648654)) = box36647_14_gram94_run24 := by decide +kernel

private def box36647_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run24.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a05287425061))).map Grid.toRows)
private def box36647_14_gram94_run32 : Option (Grid 11) := box36647_14_gram94_run32Rows.map Grid.ofRows
private theorem box36647_14_gram94_run32_eq : (box36647_14_gram94_run24.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a05287425061)) = box36647_14_gram94_run32 := by decide +kernel

private def box36647_14_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run32.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a698648654))).map Grid.toRows)
private def box36647_14_gram94_run40 : Option (Grid 11) := box36647_14_gram94_run40Rows.map Grid.ofRows
private theorem box36647_14_gram94_run40_eq : (box36647_14_gram94_run32.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a698648654)) = box36647_14_gram94_run40 := by decide +kernel

private def box36647_14_gram94_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run40.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a09876547254715470838273807374929072))).map Grid.toRows)
private def box36647_14_gram94_run48 : Option (Grid 11) := box36647_14_gram94_run48Rows.map Grid.ofRows
private theorem box36647_14_gram94_run48_eq : (box36647_14_gram94_run40.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a09876547254715470838273807374929072)) = box36647_14_gram94_run48 := by decide +kernel

private def box36647_14_gram94_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run48.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098))).map Grid.toRows)
private def box36647_14_gram94_run56 : Option (Grid 11) := box36647_14_gram94_run56Rows.map Grid.ofRows
private theorem box36647_14_gram94_run56_eq : (box36647_14_gram94_run48.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098)) = box36647_14_gram94_run56 := by decide +kernel

private def box36647_14_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run56.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062))).map Grid.toRows)
private def box36647_14_gram94_run64 : Option (Grid 11) := box36647_14_gram94_run64Rows.map Grid.ofRows
private theorem box36647_14_gram94_run64_eq : (box36647_14_gram94_run56.bind (run row36647Orientation.signs 8 0x7065769450847654708340838073749243828072607240725062)) = box36647_14_gram94_run64 := by decide +kernel

private def box36647_14_gram94_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram94_run64.bind (run row36647Orientation.signs 5 0x70657694508476547083))).map Grid.toRows)
private def box36647_14_gram94_run72 : Option (Grid 11) := box36647_14_gram94_run72Rows.map Grid.ofRows
private theorem box36647_14_gram94_run72_eq : (box36647_14_gram94_run64.bind (run row36647Orientation.signs 5 0x70657694508476547083)) = box36647_14_gram94_run72 := by decide +kernel

private theorem box36647_14_gram94_run : box36647_14_gram92_right.bind (run row36647Orientation.signs 77 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a46542652165956486549254725461547492) = box36647_14_gram94_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a46542652165956486549254725461547492 box36647_14_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a465 box36647_14_gram94_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a964865492547254915470837492605240528742 box36647_14_gram94_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a9648654 box36647_14_gram94_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a05287425061 box36647_14_gram94_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a698648654 box36647_14_gram94_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a09876547254715470838273807374929072 box36647_14_gram94_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098 box36647_14_gram94_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x7065769450847654708340838073749243828072607240725062 box36647_14_gram94_run64_eq (box36647_14_gram94_run72_eq)))))))))

def box36647_14_gram94 : Tree 11 := .close 77 0x7065769450847654708340838073749243828072607240725062874260a1745170213270712043a8a098765472547154708382738073749290728742804170213270712081a69864865472547154708382737492a0528742506190418041327085a682a681a6a96486549254725491547083749260524052874240518041502185a682a642a681a6a46542652165956486549254725461547492
private theorem box36647_14_gram94_checked : box36647_14_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram94_run (by decide +kernel)

def box36647_14_gram92 : Tree 11 := .split 18 0x85a6725474927254749286a4925472544051502142a67495a465a2654265216595646154 4 5 (46561892958369) box36647_14_gram93 box36647_14_gram94
private theorem box36647_14_gram92_checked : box36647_14_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram92_run box36647_14_gram92_left_eq box36647_14_gram92_right_eq box36647_14_gram93_checked box36647_14_gram94_checked

def box36647_14_gram88 : Tree 11 := .split 1 0x8694 5 6 (65054350993799) box36647_14_gram89 box36647_14_gram92
private theorem box36647_14_gram88_checked : box36647_14_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram88_run box36647_14_gram88_left_eq box36647_14_gram88_right_eq box36647_14_gram89_checked box36647_14_gram92_checked

private def box36647_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram87_right.bind (run row36647Orientation.signs 8 0x72547492725474929254749542659564))).map Grid.toRows)
private def box36647_14_gram95_run0 : Option (Grid 11) := box36647_14_gram95_run0Rows.map Grid.ofRows
private theorem box36647_14_gram95_run0_eq : (box36647_14_gram87_right.bind (run row36647Orientation.signs 8 0x72547492725474929254749542659564)) = box36647_14_gram95_run0 := by decide +kernel

private theorem box36647_14_gram95_run : box36647_14_gram87_right.bind (run row36647Orientation.signs 8 0x72547492725474929254749542659564) = box36647_14_gram95_run0 :=
  box36647_14_gram95_run0_eq

private def box36647_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram95_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram95_left : Option (Grid 11) := box36647_14_gram95_leftRows.map Grid.ofRows
private theorem box36647_14_gram95_left_eq : splitChild? row36647Orientation.signs box36647_14_gram95_run0 0 0 5 6 (65054350993799) false = box36647_14_gram95_left := by decide +kernel

private def box36647_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram95_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram95_right : Option (Grid 11) := box36647_14_gram95_rightRows.map Grid.ofRows
private theorem box36647_14_gram95_right_eq : splitChild? row36647Orientation.signs box36647_14_gram95_run0 0 0 5 6 (65054350993799) true = box36647_14_gram95_right := by decide +kernel

private def box36647_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram95_left.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram96_run0 : Option (Grid 11) := box36647_14_gram96_run0Rows.map Grid.ofRows
private theorem box36647_14_gram96_run0_eq : (box36647_14_gram95_left.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021a465a2654265a1652165956461546152)) = box36647_14_gram96_run0 := by decide +kernel

private def box36647_14_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram96_run0.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021))).map Grid.toRows)
private def box36647_14_gram96_run8 : Option (Grid 11) := box36647_14_gram96_run8Rows.map Grid.ofRows
private theorem box36647_14_gram96_run8_eq : (box36647_14_gram96_run0.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021)) = box36647_14_gram96_run8 := by decide +kernel

private def box36647_14_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram96_run8.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254))).map Grid.toRows)
private def box36647_14_gram96_run16 : Option (Grid 11) := box36647_14_gram96_run16Rows.map Grid.ofRows
private theorem box36647_14_gram96_run16_eq : (box36647_14_gram96_run8.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254)) = box36647_14_gram96_run16 := by decide +kernel

private def box36647_14_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram96_run16.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a9))).map Grid.toRows)
private def box36647_14_gram96_run24 : Option (Grid 11) := box36647_14_gram96_run24Rows.map Grid.ofRows
private theorem box36647_14_gram96_run24_eq : (box36647_14_gram96_run16.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a9)) = box36647_14_gram96_run24 := by decide +kernel

private def box36647_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram96_run24.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742))).map Grid.toRows)
private def box36647_14_gram96_run32 : Option (Grid 11) := box36647_14_gram96_run32Rows.map Grid.ofRows
private theorem box36647_14_gram96_run32_eq : (box36647_14_gram96_run24.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742)) = box36647_14_gram96_run32 := by decide +kernel

private def box36647_14_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram96_run32.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a098))).map Grid.toRows)
private def box36647_14_gram96_run40 : Option (Grid 11) := box36647_14_gram96_run40Rows.map Grid.ofRows
private theorem box36647_14_gram96_run40_eq : (box36647_14_gram96_run32.bind (run row36647Orientation.signs 8 0xa09880739072a052874290a150a170415041a098)) = box36647_14_gram96_run40 := by decide +kernel

private def box36647_14_gram96_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram96_run40.bind (run row36647Orientation.signs 2 0xa0988073))).map Grid.toRows)
private def box36647_14_gram96_run48 : Option (Grid 11) := box36647_14_gram96_run48Rows.map Grid.ofRows
private theorem box36647_14_gram96_run48_eq : (box36647_14_gram96_run40.bind (run row36647Orientation.signs 2 0xa0988073)) = box36647_14_gram96_run48 := by decide +kernel

private theorem box36647_14_gram96_run : box36647_14_gram95_left.bind (run row36647Orientation.signs 50 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021a465a2654265a1652165956461546152) = box36647_14_gram96_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021a465a2654265a1652165956461546152 box36647_14_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 34 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021 box36647_14_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 26 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254 box36647_14_gram96_run16_eq (run_from_eq row36647Orientation.signs 8 18 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a9 box36647_14_gram96_run24_eq (run_from_eq row36647Orientation.signs 8 10 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742 box36647_14_gram96_run32_eq (run_from_eq row36647Orientation.signs 8 2 0xa09880739072a052874290a150a170415041a098 box36647_14_gram96_run40_eq (box36647_14_gram96_run48_eq))))))

def box36647_14_gram96 : Tree 11 := .close 50 0xa09880739072a052874290a150a170415041a09871547083827380737492907240728742702172547154708382737492874282a980a9986472547492904186a4a9649254725491547492a0626052605140515021a465a2654265a1652165956461546152
private theorem box36647_14_gram96_checked : box36647_14_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram96_run (by decide +kernel)

private def box36647_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram95_right.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465a2654265216595647254615474926152))).map Grid.toRows)
private def box36647_14_gram97_run0 : Option (Grid 11) := box36647_14_gram97_run0Rows.map Grid.ofRows
private theorem box36647_14_gram97_run0_eq : (box36647_14_gram95_right.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465a2654265216595647254615474926152)) = box36647_14_gram97_run0 := by decide +kernel

private def box36647_14_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run0.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465))).map Grid.toRows)
private def box36647_14_gram97_run8 : Option (Grid 11) := box36647_14_gram97_run8Rows.map Grid.ofRows
private theorem box36647_14_gram97_run8_eq : (box36647_14_gram97_run0.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465)) = box36647_14_gram97_run8 := by decide +kernel

private def box36647_14_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run8.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a9649254))).map Grid.toRows)
private def box36647_14_gram97_run16 : Option (Grid 11) := box36647_14_gram97_run16Rows.map Grid.ofRows
private theorem box36647_14_gram97_run16_eq : (box36647_14_gram97_run8.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a9649254)) = box36647_14_gram97_run16 := by decide +kernel

private def box36647_14_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run16.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a0626052))).map Grid.toRows)
private def box36647_14_gram97_run24 : Option (Grid 11) := box36647_14_gram97_run24Rows.map Grid.ofRows
private theorem box36647_14_gram97_run24_eq : (box36647_14_gram97_run16.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a0626052)) = box36647_14_gram97_run24 := by decide +kernel

private def box36647_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run24.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742))).map Grid.toRows)
private def box36647_14_gram97_run32 : Option (Grid 11) := box36647_14_gram97_run32Rows.map Grid.ofRows
private theorem box36647_14_gram97_run32_eq : (box36647_14_gram97_run24.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742)) = box36647_14_gram97_run32 := by decide +kernel

private def box36647_14_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run32.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a098539732847154708382738073749293824382437290728742702132703120))).map Grid.toRows)
private def box36647_14_gram97_run40 : Option (Grid 11) := box36647_14_gram97_run40Rows.map Grid.ofRows
private theorem box36647_14_gram97_run40_eq : (box36647_14_gram97_run32.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a098539732847154708382738073749293824382437290728742702132703120)) = box36647_14_gram97_run40 := by decide +kernel

private def box36647_14_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run40.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a0985397328471547083827380737492))).map Grid.toRows)
private def box36647_14_gram97_run48 : Option (Grid 11) := box36647_14_gram97_run48Rows.map Grid.ofRows
private theorem box36647_14_gram97_run48_eq : (box36647_14_gram97_run40.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a0985397328471547083827380737492)) = box36647_14_gram97_run48 := by decide +kernel

private def box36647_14_gram97_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run48.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210))).map Grid.toRows)
private def box36647_14_gram97_run56 : Option (Grid 11) := box36647_14_gram97_run56Rows.map Grid.ofRows
private theorem box36647_14_gram97_run56_eq : (box36647_14_gram97_run48.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062874290a160a153417021712031203210)) = box36647_14_gram97_run56 := by decide +kernel

private def box36647_14_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run56.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062))).map Grid.toRows)
private def box36647_14_gram97_run64 : Option (Grid 11) := box36647_14_gram97_run64Rows.map Grid.ofRows
private theorem box36647_14_gram97_run64_eq : (box36647_14_gram97_run56.bind (run row36647Orientation.signs 8 0x9075507470834083807387534382807240725062)) = box36647_14_gram97_run64 := by decide +kernel

private def box36647_14_gram97_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram97_run64.bind (run row36647Orientation.signs 2 0x90755074))).map Grid.toRows)
private def box36647_14_gram97_run72 : Option (Grid 11) := box36647_14_gram97_run72Rows.map Grid.ofRows
private theorem box36647_14_gram97_run72_eq : (box36647_14_gram97_run64.bind (run row36647Orientation.signs 2 0x90755074)) = box36647_14_gram97_run72 := by decide +kernel

private theorem box36647_14_gram97_run : box36647_14_gram95_right.bind (run row36647Orientation.signs 74 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465a2654265216595647254615474926152) = box36647_14_gram97_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465a2654265216595647254615474926152 box36647_14_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465 box36647_14_gram97_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a9649254 box36647_14_gram97_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a0626052 box36647_14_gram97_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742 box36647_14_gram97_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a098539732847154708382738073749293824382437290728742702132703120 box36647_14_gram97_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a0985397328471547083827380737492 box36647_14_gram97_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x9075507470834083807387534382807240725062874290a160a153417021712031203210 box36647_14_gram97_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x9075507470834083807387534382807240725062 box36647_14_gram97_run64_eq (box36647_14_gram97_run72_eq)))))))))

def box36647_14_gram97 : Tree 11 := .close 74 0x9075507470834083807387534382807240725062874290a160a153417021712031203210a09853973284715470838273807374929382438243729072874270213270312032847254715470838273749243728742327082a980a9986472547492a062605270425061904185a682a686a4a964925472549154749260524051502143a8a465a2654265216595647254615474926152
private theorem box36647_14_gram97_checked : box36647_14_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram97_run (by decide +kernel)

def box36647_14_gram95 : Tree 11 := .split 8 0x72547492725474929254749542659564 5 6 (65054350993799) box36647_14_gram96 box36647_14_gram97
private theorem box36647_14_gram95_checked : box36647_14_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram95_run box36647_14_gram95_left_eq box36647_14_gram95_right_eq box36647_14_gram96_checked box36647_14_gram97_checked

def box36647_14_gram87 : Tree 11 := .split 1 0x4251 4 6 (-188337404563329) box36647_14_gram88 box36647_14_gram95
private theorem box36647_14_gram87_checked : box36647_14_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram87_run box36647_14_gram87_left_eq box36647_14_gram87_right_eq box36647_14_gram88_checked box36647_14_gram95_checked

def box36647_14_gram79 : Tree 11 := .split 5 0xa45221a6a26542656154 4 5 (40397740279893) box36647_14_gram80 box36647_14_gram87
theorem box36647_14_gram79_checked : box36647_14_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram79_run box36647_14_gram79_left_eq box36647_14_gram79_right_eq box36647_14_gram80_checked box36647_14_gram87_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

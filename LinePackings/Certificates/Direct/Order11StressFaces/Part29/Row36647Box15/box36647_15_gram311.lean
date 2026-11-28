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
private def box36647_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram237_right.bind (run row36647Orientation.signs 7 0x21a6615221a66194915442a69564))).map Grid.toRows)
private def box36647_15_gram311_run0 : Option (Grid 11) := box36647_15_gram311_run0Rows.map Grid.ofRows
private theorem box36647_15_gram311_run0_eq : (box36647_15_gram237_right.bind (run row36647Orientation.signs 7 0x21a6615221a66194915442a69564)) = box36647_15_gram311_run0 := by decide +kernel

private theorem box36647_15_gram311_run : box36647_15_gram237_right.bind (run row36647Orientation.signs 7 0x21a6615221a66194915442a69564) = box36647_15_gram311_run0 :=
  box36647_15_gram311_run0_eq

private def box36647_15_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram311_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram311_left : Option (Grid 11) := box36647_15_gram311_leftRows.map Grid.ofRows
private theorem box36647_15_gram311_left_eq : splitChild? row36647Orientation.signs box36647_15_gram311_run0 0 0 5 6 (78309170554478) false = box36647_15_gram311_left := by decide +kernel

private def box36647_15_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram311_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram311_right : Option (Grid 11) := box36647_15_gram311_rightRows.map Grid.ofRows
private theorem box36647_15_gram311_right_eq : splitChild? row36647Orientation.signs box36647_15_gram311_run0 0 0 5 6 (78309170554478) true = box36647_15_gram311_right := by decide +kernel

private def box36647_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram311_left.bind (run row36647Orientation.signs 3 0x216561546152))).map Grid.toRows)
private def box36647_15_gram312_run0 : Option (Grid 11) := box36647_15_gram312_run0Rows.map Grid.ofRows
private theorem box36647_15_gram312_run0_eq : (box36647_15_gram311_left.bind (run row36647Orientation.signs 3 0x216561546152)) = box36647_15_gram312_run0 := by decide +kernel

private theorem box36647_15_gram312_run : box36647_15_gram311_left.bind (run row36647Orientation.signs 3 0x216561546152) = box36647_15_gram312_run0 :=
  box36647_15_gram312_run0_eq

private def box36647_15_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram312_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram312_left : Option (Grid 11) := box36647_15_gram312_leftRows.map Grid.ofRows
private theorem box36647_15_gram312_left_eq : splitChild? row36647Orientation.signs box36647_15_gram312_run0 0 0 4 5 (66030530111298) false = box36647_15_gram312_left := by decide +kernel

private def box36647_15_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram312_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram312_right : Option (Grid 11) := box36647_15_gram312_rightRows.map Grid.ofRows
private theorem box36647_15_gram312_right_eq : splitChild? row36647Orientation.signs box36647_15_gram312_run0 0 0 4 5 (66030530111298) true = box36647_15_gram312_right := by decide +kernel

private def box36647_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram312_left.bind (run row36647Orientation.signs 8 0x725474924051502174959254a45295424265956482544251))).map Grid.toRows)
private def box36647_15_gram313_run0 : Option (Grid 11) := box36647_15_gram313_run0Rows.map Grid.ofRows
private theorem box36647_15_gram313_run0_eq : (box36647_15_gram312_left.bind (run row36647Orientation.signs 8 0x725474924051502174959254a45295424265956482544251)) = box36647_15_gram313_run0 := by decide +kernel

private def box36647_15_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram313_run0.bind (run row36647Orientation.signs 4 0x7254749240515021))).map Grid.toRows)
private def box36647_15_gram313_run8 : Option (Grid 11) := box36647_15_gram313_run8Rows.map Grid.ofRows
private theorem box36647_15_gram313_run8_eq : (box36647_15_gram313_run0.bind (run row36647Orientation.signs 4 0x7254749240515021)) = box36647_15_gram313_run8 := by decide +kernel

private theorem box36647_15_gram313_run : box36647_15_gram312_left.bind (run row36647Orientation.signs 12 0x725474924051502174959254a45295424265956482544251) = box36647_15_gram313_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x725474924051502174959254a45295424265956482544251 box36647_15_gram313_run0_eq (box36647_15_gram313_run8_eq)

private def box36647_15_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram313_run8 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram313_left : Option (Grid 11) := box36647_15_gram313_leftRows.map Grid.ofRows
private theorem box36647_15_gram313_left_eq : splitChild? row36647Orientation.signs box36647_15_gram313_run8 0 0 4 6 (-164259653656738) false = box36647_15_gram313_left := by decide +kernel

private def box36647_15_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram313_run8 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram313_right : Option (Grid 11) := box36647_15_gram313_rightRows.map Grid.ofRows
private theorem box36647_15_gram313_right_eq : splitChild? row36647Orientation.signs box36647_15_gram313_run8 0 0 4 6 (-164259653656738) true = box36647_15_gram313_right := by decide +kernel

private def box36647_15_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram313_left.bind (run row36647Orientation.signs 8 0x82737492874272548273874282737492874272547492327072547492704282a998647254749282a686a4a96492549154a46586949564))).map Grid.toRows)
private def box36647_15_gram314_run0 : Option (Grid 11) := box36647_15_gram314_run0Rows.map Grid.ofRows
private theorem box36647_15_gram314_run0_eq : (box36647_15_gram313_left.bind (run row36647Orientation.signs 8 0x82737492874272548273874282737492874272547492327072547492704282a998647254749282a686a4a96492549154a46586949564)) = box36647_15_gram314_run0 := by decide +kernel

private def box36647_15_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram314_run0.bind (run row36647Orientation.signs 8 0x82737492874272548273874282737492874272547492327072547492704282a9986472547492))).map Grid.toRows)
private def box36647_15_gram314_run8 : Option (Grid 11) := box36647_15_gram314_run8Rows.map Grid.ofRows
private theorem box36647_15_gram314_run8_eq : (box36647_15_gram314_run0.bind (run row36647Orientation.signs 8 0x82737492874272548273874282737492874272547492327072547492704282a9986472547492)) = box36647_15_gram314_run8 := by decide +kernel

private def box36647_15_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram314_run8.bind (run row36647Orientation.signs 8 0x82737492874272548273874282737492874272547492))).map Grid.toRows)
private def box36647_15_gram314_run16 : Option (Grid 11) := box36647_15_gram314_run16Rows.map Grid.ofRows
private theorem box36647_15_gram314_run16_eq : (box36647_15_gram314_run8.bind (run row36647Orientation.signs 8 0x82737492874272548273874282737492874272547492)) = box36647_15_gram314_run16 := by decide +kernel

private def box36647_15_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram314_run16.bind (run row36647Orientation.signs 3 0x827374928742))).map Grid.toRows)
private def box36647_15_gram314_run24 : Option (Grid 11) := box36647_15_gram314_run24Rows.map Grid.ofRows
private theorem box36647_15_gram314_run24_eq : (box36647_15_gram314_run16.bind (run row36647Orientation.signs 3 0x827374928742)) = box36647_15_gram314_run24 := by decide +kernel

private theorem box36647_15_gram314_run : box36647_15_gram313_left.bind (run row36647Orientation.signs 27 0x82737492874272548273874282737492874272547492327072547492704282a998647254749282a686a4a96492549154a46586949564) = box36647_15_gram314_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x82737492874272548273874282737492874272547492327072547492704282a998647254749282a686a4a96492549154a46586949564 box36647_15_gram314_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x82737492874272548273874282737492874272547492327072547492704282a9986472547492 box36647_15_gram314_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x82737492874272548273874282737492874272547492 box36647_15_gram314_run16_eq (box36647_15_gram314_run24_eq)))

private def box36647_15_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram314_run24 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram314_left : Option (Grid 11) := box36647_15_gram314_leftRows.map Grid.ofRows
private theorem box36647_15_gram314_left_eq : splitChild? row36647Orientation.signs box36647_15_gram314_run24 0 0 5 6 (66030530111298) false = box36647_15_gram314_left := by decide +kernel

private def box36647_15_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram314_run24 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram314_right : Option (Grid 11) := box36647_15_gram314_rightRows.map Grid.ofRows
private theorem box36647_15_gram314_right_eq : splitChild? row36647Orientation.signs box36647_15_gram314_run24 0 0 5 6 (66030530111298) true = box36647_15_gram314_right := by decide +kernel

private def box36647_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram314_left.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a964926492547254a062605240515021a465a2654265a16521656154))).map Grid.toRows)
private def box36647_15_gram315_run0 : Option (Grid 11) := box36647_15_gram315_run0Rows.map Grid.ofRows
private theorem box36647_15_gram315_run0_eq : (box36647_15_gram314_left.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a964926492547254a062605240515021a465a2654265a16521656154)) = box36647_15_gram315_run0 := by decide +kernel

private def box36647_15_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram315_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a964926492547254a0626052))).map Grid.toRows)
private def box36647_15_gram315_run8 : Option (Grid 11) := box36647_15_gram315_run8Rows.map Grid.ofRows
private theorem box36647_15_gram315_run8_eq : (box36647_15_gram315_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a964926492547254a0626052)) = box36647_15_gram315_run8 := by decide +kernel

private def box36647_15_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram315_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1))).map Grid.toRows)
private def box36647_15_gram315_run16 : Option (Grid 11) := box36647_15_gram315_run16Rows.map Grid.ofRows
private theorem box36647_15_gram315_run16_eq : (box36647_15_gram315_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1)) = box36647_15_gram315_run16 := by decide +kernel

private def box36647_15_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram315_run16.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_15_gram315_run24 : Option (Grid 11) := box36647_15_gram315_run24Rows.map Grid.ofRows
private theorem box36647_15_gram315_run24_eq : (box36647_15_gram315_run16.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_15_gram315_run24 := by decide +kernel

private theorem box36647_15_gram315_run : box36647_15_gram314_left.bind (run row36647Orientation.signs 26 0x72107254715470547083879274928092984290a1904182a9a964926492547254a062605240515021a465a2654265a16521656154) = box36647_15_gram315_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x72107254715470547083879274928092984290a1904182a9a964926492547254a062605240515021a465a2654265a16521656154 box36647_15_gram315_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x72107254715470547083879274928092984290a1904182a9a964926492547254a0626052 box36647_15_gram315_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x72107254715470547083879274928092984290a1 box36647_15_gram315_run16_eq (box36647_15_gram315_run24_eq)))

def box36647_15_gram315 : Tree 11 := .close 26 0x72107254715470547083879274928092984290a1904182a9a964926492547254a062605240515021a465a2654265a16521656154
private theorem box36647_15_gram315_checked : box36647_15_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram314_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram315_run (by decide +kernel)

private def box36647_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram314_right.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a26542657165216595649164765471546154827361528742))).map Grid.toRows)
private def box36647_15_gram316_run0 : Option (Grid 11) := box36647_15_gram316_run0Rows.map Grid.ofRows
private theorem box36647_15_gram316_run0_eq : (box36647_15_gram314_right.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a26542657165216595649164765471546154827361528742)) = box36647_15_gram316_run0 := by decide +kernel

private def box36647_15_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram316_run0.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a265426571652165))).map Grid.toRows)
private def box36647_15_gram316_run8 : Option (Grid 11) := box36647_15_gram316_run8Rows.map Grid.ofRows
private theorem box36647_15_gram316_run8_eq : (box36647_15_gram316_run0.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a265426571652165)) = box36647_15_gram316_run8 := by decide +kernel

private def box36647_15_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram316_run8.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a452605298428742854240519041))).map Grid.toRows)
private def box36647_15_gram316_run16 : Option (Grid 11) := box36647_15_gram316_run16Rows.map Grid.ofRows
private theorem box36647_15_gram316_run16_eq : (box36647_15_gram316_run8.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a452605298428742854240519041)) = box36647_15_gram316_run16 := by decide +kernel

private def box36647_15_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram316_run16.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073))).map Grid.toRows)
private def box36647_15_gram316_run24 : Option (Grid 11) := box36647_15_gram316_run24Rows.map Grid.ofRows
private theorem box36647_15_gram316_run24_eq : (box36647_15_gram316_run16.bind (run row36647Orientation.signs 8 0x80418140812082a980a990a840a8806586a4a084a964926490548073)) = box36647_15_gram316_run24 := by decide +kernel

private def box36647_15_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram316_run24.bind (run row36647Orientation.signs 6 0x80418140812082a980a990a8))).map Grid.toRows)
private def box36647_15_gram316_run32 : Option (Grid 11) := box36647_15_gram316_run32Rows.map Grid.ofRows
private theorem box36647_15_gram316_run32_eq : (box36647_15_gram316_run24.bind (run row36647Orientation.signs 6 0x80418140812082a980a990a8)) = box36647_15_gram316_run32 := by decide +kernel

private theorem box36647_15_gram316_run : box36647_15_gram314_right.bind (run row36647Orientation.signs 38 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a26542657165216595649164765471546154827361528742) = box36647_15_gram316_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a26542657165216595649164765471546154827361528742 box36647_15_gram316_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a265426571652165 box36647_15_gram316_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a452605298428742854240519041 box36647_15_gram316_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x80418140812082a980a990a840a8806586a4a084a964926490548073 box36647_15_gram316_run24_eq (box36647_15_gram316_run32_eq))))

def box36647_15_gram316 : Tree 11 := .close 38 0x80418140812082a980a990a840a8806586a4a084a964926490548073a062a4526052984287428542405190417021502182a9a465a26542657165216595649164765471546154827361528742
private theorem box36647_15_gram316_checked : box36647_15_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram314_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram316_run (by decide +kernel)

def box36647_15_gram314 : Tree 11 := .split 27 0x82737492874272548273874282737492874272547492327072547492704282a998647254749282a686a4a96492549154a46586949564 5 6 (66030530111298) box36647_15_gram315 box36647_15_gram316
private theorem box36647_15_gram314_checked : box36647_15_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram314_run box36647_15_gram314_left_eq box36647_15_gram314_right_eq box36647_15_gram315_checked box36647_15_gram316_checked

private def box36647_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram313_right.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a9649864956492649164725461547492a4625462a062615260526542))).map Grid.toRows)
private def box36647_15_gram317_run0 : Option (Grid 11) := box36647_15_gram317_run0Rows.map Grid.ofRows
private theorem box36647_15_gram317_run0_eq : (box36647_15_gram313_right.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a9649864956492649164725461547492a4625462a062615260526542)) = box36647_15_gram317_run0 := by decide +kernel

private def box36647_15_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram317_run0.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a96498649564926491647254))).map Grid.toRows)
private def box36647_15_gram317_run8 : Option (Grid 11) := box36647_15_gram317_run8Rows.map Grid.ofRows
private theorem box36647_15_gram317_run8_eq : (box36647_15_gram317_run0.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a96498649564926491647254)) = box36647_15_gram317_run8 := by decide +kernel

private def box36647_15_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram317_run8.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165))).map Grid.toRows)
private def box36647_15_gram317_run16 : Option (Grid 11) := box36647_15_gram317_run16Rows.map Grid.ofRows
private theorem box36647_15_gram317_run16_eq : (box36647_15_gram317_run8.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165)) = box36647_15_gram317_run16 := by decide +kernel

private def box36647_15_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram317_run16.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a1425190514051))).map Grid.toRows)
private def box36647_15_gram317_run24 : Option (Grid 11) := box36647_15_gram317_run24Rows.map Grid.ofRows
private theorem box36647_15_gram317_run24_eq : (box36647_15_gram317_run16.bind (run row36647Orientation.signs 8 0x4075507470838792749280929842904290a1425190514051)) = box36647_15_gram317_run24 := by decide +kernel

private def box36647_15_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram317_run24.bind (run row36647Orientation.signs 4 0x4075507470838792))).map Grid.toRows)
private def box36647_15_gram317_run32 : Option (Grid 11) := box36647_15_gram317_run32Rows.map Grid.ofRows
private theorem box36647_15_gram317_run32_eq : (box36647_15_gram317_run24.bind (run row36647Orientation.signs 4 0x4075507470838792)) = box36647_15_gram317_run32 := by decide +kernel

private theorem box36647_15_gram317_run : box36647_15_gram313_right.bind (run row36647Orientation.signs 36 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a9649864956492649164725461547492a4625462a062615260526542) = box36647_15_gram317_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a9649864956492649164725461547492a4625462a062615260526542 box36647_15_gram317_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a96498649564926491647254 box36647_15_gram317_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165 box36647_15_gram317_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x4075507470838792749280929842904290a1425190514051 box36647_15_gram317_run24_eq (box36647_15_gram317_run32_eq))))

def box36647_15_gram317 : Tree 11 := .close 36 0x4075507470838792749280929842904290a14251905140519541a021502182a982a6a2654265a165216586a4a9649864956492649164725461547492a4625462a062615260526542
private theorem box36647_15_gram317_checked : box36647_15_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram313_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram317_run (by decide +kernel)

def box36647_15_gram313 : Tree 11 := .split 12 0x725474924051502174959254a45295424265956482544251 4 6 (-164259653656738) box36647_15_gram314 box36647_15_gram317
private theorem box36647_15_gram313_checked : box36647_15_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram312_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram313_run box36647_15_gram313_left_eq box36647_15_gram313_right_eq box36647_15_gram314_checked box36647_15_gram317_checked

private def box36647_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram312_right.bind (run row36647Orientation.signs 6 0xa45261526542a26542654251))).map Grid.toRows)
private def box36647_15_gram318_run0 : Option (Grid 11) := box36647_15_gram318_run0Rows.map Grid.ofRows
private theorem box36647_15_gram318_run0_eq : (box36647_15_gram312_right.bind (run row36647Orientation.signs 6 0xa45261526542a26542654251)) = box36647_15_gram318_run0 := by decide +kernel

private theorem box36647_15_gram318_run : box36647_15_gram312_right.bind (run row36647Orientation.signs 6 0xa45261526542a26542654251) = box36647_15_gram318_run0 :=
  box36647_15_gram318_run0_eq

private def box36647_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram318_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram318_left : Option (Grid 11) := box36647_15_gram318_leftRows.map Grid.ofRows
private theorem box36647_15_gram318_left_eq : splitChild? row36647Orientation.signs box36647_15_gram318_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram318_left := by decide +kernel

private def box36647_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram318_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram318_right : Option (Grid 11) := box36647_15_gram318_rightRows.map Grid.ofRows
private theorem box36647_15_gram318_right_eq : splitChild? row36647Orientation.signs box36647_15_gram318_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram318_right := by decide +kernel

private def box36647_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram318_left.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265216586a4869495646154a46261526542))).map Grid.toRows)
private def box36647_15_gram319_run0 : Option (Grid 11) := box36647_15_gram319_run0Rows.map Grid.ofRows
private theorem box36647_15_gram319_run0_eq : (box36647_15_gram318_left.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265216586a4869495646154a46261526542)) = box36647_15_gram319_run0 := by decide +kernel

private def box36647_15_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram319_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265))).map Grid.toRows)
private def box36647_15_gram319_run8 : Option (Grid 11) := box36647_15_gram319_run8Rows.map Grid.ofRows
private theorem box36647_15_gram319_run8_eq : (box36647_15_gram319_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265)) = box36647_15_gram319_run8 := by decide +kernel

private def box36647_15_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram319_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052))).map Grid.toRows)
private def box36647_15_gram319_run16 : Option (Grid 11) := box36647_15_gram319_run16Rows.map Grid.ofRows
private theorem box36647_15_gram319_run16_eq : (box36647_15_gram319_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052)) = box36647_15_gram319_run16 := by decide +kernel

private def box36647_15_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram319_run16.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165))).map Grid.toRows)
private def box36647_15_gram319_run24 : Option (Grid 11) := box36647_15_gram319_run24Rows.map Grid.ofRows
private theorem box36647_15_gram319_run24_eq : (box36647_15_gram319_run16.bind (run row36647Orientation.signs 8 0x72107254715470547083879274928092984290a1904182a9a265a165)) = box36647_15_gram319_run24 := by decide +kernel

private def box36647_15_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram319_run24.bind (run row36647Orientation.signs 6 0x721072547154705470838792))).map Grid.toRows)
private def box36647_15_gram319_run32 : Option (Grid 11) := box36647_15_gram319_run32Rows.map Grid.ofRows
private theorem box36647_15_gram319_run32_eq : (box36647_15_gram319_run24.bind (run row36647Orientation.signs 6 0x721072547154705470838792)) = box36647_15_gram319_run32 := by decide +kernel

private theorem box36647_15_gram319_run : box36647_15_gram318_left.bind (run row36647Orientation.signs 38 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265216586a4869495646154a46261526542) = box36647_15_gram319_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265216586a4869495646154a46261526542 box36647_15_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265 box36647_15_gram319_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052 box36647_15_gram319_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x72107254715470547083879274928092984290a1904182a9a265a165 box36647_15_gram319_run24_eq (box36647_15_gram319_run32_eq))))

def box36647_15_gram319 : Tree 11 := .close 38 0x72107254715470547083879274928092984290a1904182a9a265a165a964986492649164925472549154a052654250424051502182a67495a4654265216586a4869495646154a46261526542
private theorem box36647_15_gram319_checked : box36647_15_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram318_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram319_run (by decide +kernel)

private def box36647_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram318_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_15_gram320_run0 : Option (Grid 11) := box36647_15_gram320_run0Rows.map Grid.ofRows
private theorem box36647_15_gram320_run0_eq : (box36647_15_gram318_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_15_gram320_run0 := by decide +kernel

private theorem box36647_15_gram320_run : box36647_15_gram318_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_15_gram320_run0 :=
  box36647_15_gram320_run0_eq

def box36647_15_gram320 : Tree 11 := .close 1 0x6541
private theorem box36647_15_gram320_checked : box36647_15_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram318_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram320_run (by decide +kernel)

def box36647_15_gram318 : Tree 11 := .split 6 0xa45261526542a26542654251 4 6 (-164259653656738) box36647_15_gram319 box36647_15_gram320
private theorem box36647_15_gram318_checked : box36647_15_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram312_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram318_run box36647_15_gram318_left_eq box36647_15_gram318_right_eq box36647_15_gram319_checked box36647_15_gram320_checked

def box36647_15_gram312 : Tree 11 := .split 3 0x216561546152 4 5 (66030530111298) box36647_15_gram313 box36647_15_gram318
private theorem box36647_15_gram312_checked : box36647_15_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram311_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram312_run box36647_15_gram312_left_eq box36647_15_gram312_right_eq box36647_15_gram313_checked box36647_15_gram318_checked

private def box36647_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram311_right.bind (run row36647Orientation.signs 6 0x426565424265425121656152))).map Grid.toRows)
private def box36647_15_gram321_run0 : Option (Grid 11) := box36647_15_gram321_run0Rows.map Grid.ofRows
private theorem box36647_15_gram321_run0_eq : (box36647_15_gram311_right.bind (run row36647Orientation.signs 6 0x426565424265425121656152)) = box36647_15_gram321_run0 := by decide +kernel

private theorem box36647_15_gram321_run : box36647_15_gram311_right.bind (run row36647Orientation.signs 6 0x426565424265425121656152) = box36647_15_gram321_run0 :=
  box36647_15_gram321_run0_eq

private def box36647_15_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram321_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram321_left : Option (Grid 11) := box36647_15_gram321_leftRows.map Grid.ofRows
private theorem box36647_15_gram321_left_eq : splitChild? row36647Orientation.signs box36647_15_gram321_run0 0 0 4 5 (66030530111298) false = box36647_15_gram321_left := by decide +kernel

private def box36647_15_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram321_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram321_right : Option (Grid 11) := box36647_15_gram321_rightRows.map Grid.ofRows
private theorem box36647_15_gram321_right_eq : splitChild? row36647Orientation.signs box36647_15_gram321_run0 0 0 4 5 (66030530111298) true = box36647_15_gram321_right := by decide +kernel

private def box36647_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram321_left.bind (run row36647Orientation.signs 5 0x65416154615265424251))).map Grid.toRows)
private def box36647_15_gram322_run0 : Option (Grid 11) := box36647_15_gram322_run0Rows.map Grid.ofRows
private theorem box36647_15_gram322_run0_eq : (box36647_15_gram321_left.bind (run row36647Orientation.signs 5 0x65416154615265424251)) = box36647_15_gram322_run0 := by decide +kernel

private theorem box36647_15_gram322_run : box36647_15_gram321_left.bind (run row36647Orientation.signs 5 0x65416154615265424251) = box36647_15_gram322_run0 :=
  box36647_15_gram322_run0_eq

def box36647_15_gram322 : Tree 11 := .close 5 0x65416154615265424251
private theorem box36647_15_gram322_checked : box36647_15_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram321_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram322_run (by decide +kernel)

private def box36647_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram321_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram323_run0 : Option (Grid 11) := box36647_15_gram323_run0Rows.map Grid.ofRows
private theorem box36647_15_gram323_run0_eq : (box36647_15_gram321_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram323_run0 := by decide +kernel

private theorem box36647_15_gram323_run : box36647_15_gram321_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_15_gram323_run0 :=
  box36647_15_gram323_run0_eq

def box36647_15_gram323 : Tree 11 := .close 2 0x65424251
private theorem box36647_15_gram323_checked : box36647_15_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram321_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram323_run (by decide +kernel)

def box36647_15_gram321 : Tree 11 := .split 6 0x426565424265425121656152 4 5 (66030530111298) box36647_15_gram322 box36647_15_gram323
private theorem box36647_15_gram321_checked : box36647_15_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram311_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram321_run box36647_15_gram321_left_eq box36647_15_gram321_right_eq box36647_15_gram322_checked box36647_15_gram323_checked

def box36647_15_gram311 : Tree 11 := .split 7 0x21a6615221a66194915442a69564 5 6 (78309170554478) box36647_15_gram312 box36647_15_gram321
theorem box36647_15_gram311_checked : box36647_15_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram237_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram311_run box36647_15_gram311_left_eq box36647_15_gram311_right_eq box36647_15_gram312_checked box36647_15_gram321_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

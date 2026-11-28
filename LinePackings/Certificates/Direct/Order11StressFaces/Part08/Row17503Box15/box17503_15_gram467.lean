module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram439_right.bind (run row17503Orientation.signs 4 0x438184a1a0818431))).map Grid.toRows)
private def box17503_15_gram467_run0 : Option (Grid 11) := box17503_15_gram467_run0Rows.map Grid.ofRows
private theorem box17503_15_gram467_run0_eq : (box17503_15_gram439_right.bind (run row17503Orientation.signs 4 0x438184a1a0818431)) = box17503_15_gram467_run0 := by decide +kernel

private theorem box17503_15_gram467_run : box17503_15_gram439_right.bind (run row17503Orientation.signs 4 0x438184a1a0818431) = box17503_15_gram467_run0 :=
  box17503_15_gram467_run0_eq

private def box17503_15_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram467_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram467_left : Option (Grid 11) := box17503_15_gram467_leftRows.map Grid.ofRows
private theorem box17503_15_gram467_left_eq : splitChild? row17503Orientation.signs box17503_15_gram467_run0 0 0 1 10 (90587810997658) false = box17503_15_gram467_left := by decide +kernel

private def box17503_15_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram467_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram467_right : Option (Grid 11) := box17503_15_gram467_rightRows.map Grid.ofRows
private theorem box17503_15_gram467_right_eq : splitChild? row17503Orientation.signs box17503_15_gram467_run0 0 0 1 10 (90587810997658) true = box17503_15_gram467_right := by decide +kernel

private def box17503_15_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram467_left.bind (run row17503Orientation.signs 6 0x321021a0a0414031438184a1))).map Grid.toRows)
private def box17503_15_gram468_run0 : Option (Grid 11) := box17503_15_gram468_run0Rows.map Grid.ofRows
private theorem box17503_15_gram468_run0_eq : (box17503_15_gram467_left.bind (run row17503Orientation.signs 6 0x321021a0a0414031438184a1)) = box17503_15_gram468_run0 := by decide +kernel

private theorem box17503_15_gram468_run : box17503_15_gram467_left.bind (run row17503Orientation.signs 6 0x321021a0a0414031438184a1) = box17503_15_gram468_run0 :=
  box17503_15_gram468_run0_eq

private def box17503_15_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram468_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram468_left : Option (Grid 11) := box17503_15_gram468_leftRows.map Grid.ofRows
private theorem box17503_15_gram468_left_eq : splitChild? row17503Orientation.signs box17503_15_gram468_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram468_left := by decide +kernel

private def box17503_15_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram468_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram468_right : Option (Grid 11) := box17503_15_gram468_rightRows.map Grid.ofRows
private theorem box17503_15_gram468_right_eq : splitChild? row17503Orientation.signs box17503_15_gram468_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram468_right := by decide +kernel

private def box17503_15_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram468_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a94121a0a31091a8a285748387a184a1a081))).map Grid.toRows)
private def box17503_15_gram469_run0 : Option (Grid 11) := box17503_15_gram469_run0Rows.map Grid.ofRows
private theorem box17503_15_gram469_run0_eq : (box17503_15_gram468_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a94121a0a31091a8a285748387a184a1a081)) = box17503_15_gram469_run0 := by decide +kernel

private def box17503_15_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram469_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a941))).map Grid.toRows)
private def box17503_15_gram469_run8 : Option (Grid 11) := box17503_15_gram469_run8Rows.map Grid.ofRows
private theorem box17503_15_gram469_run8_eq : (box17503_15_gram469_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a941)) = box17503_15_gram469_run8 := by decide +kernel

private def box17503_15_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram469_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a0418231))).map Grid.toRows)
private def box17503_15_gram469_run16 : Option (Grid 11) := box17503_15_gram469_run16Rows.map Grid.ofRows
private theorem box17503_15_gram469_run16_eq : (box17503_15_gram469_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a0418231)) = box17503_15_gram469_run16 := by decide +kernel

private def box17503_15_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram469_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296))).map Grid.toRows)
private def box17503_15_gram469_run24 : Option (Grid 11) := box17503_15_gram469_run24Rows.map Grid.ofRows
private theorem box17503_15_gram469_run24_eq : (box17503_15_gram469_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296)) = box17503_15_gram469_run24 := by decide +kernel

private def box17503_15_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram469_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276))).map Grid.toRows)
private def box17503_15_gram469_run32 : Option (Grid 11) := box17503_15_gram469_run32Rows.map Grid.ofRows
private theorem box17503_15_gram469_run32_eq : (box17503_15_gram469_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276)) = box17503_15_gram469_run32 := by decide +kernel

private def box17503_15_gram469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram469_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a172969276))).map Grid.toRows)
private def box17503_15_gram469_run40 : Option (Grid 11) := box17503_15_gram469_run40Rows.map Grid.ofRows
private theorem box17503_15_gram469_run40_eq : (box17503_15_gram469_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a172969276)) = box17503_15_gram469_run40 := by decide +kernel

private def box17503_15_gram469_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram469_run40.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a9))).map Grid.toRows)
private def box17503_15_gram469_run48 : Option (Grid 11) := box17503_15_gram469_run48Rows.map Grid.ofRows
private theorem box17503_15_gram469_run48_eq : (box17503_15_gram469_run40.bind (run row17503Orientation.signs 8 0xa21021a99276a2858243a04272a142a1213032a9)) = box17503_15_gram469_run48 := by decide +kernel

private def box17503_15_gram469_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram469_run48.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_15_gram469_run56 : Option (Grid 11) := box17503_15_gram469_run56Rows.map Grid.ofRows
private theorem box17503_15_gram469_run56_eq : (box17503_15_gram469_run48.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_15_gram469_run56 := by decide +kernel

private theorem box17503_15_gram469_run : box17503_15_gram468_left.bind (run row17503Orientation.signs 58 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a94121a0a31091a8a285748387a184a1a081) = box17503_15_gram469_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a94121a0a31091a8a285748387a184a1a081 box17503_15_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 42 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a941 box17503_15_gram469_run8_eq (run_from_eq row17503Orientation.signs 8 34 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a0418231 box17503_15_gram469_run16_eq (run_from_eq row17503Orientation.signs 8 26 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296 box17503_15_gram469_run24_eq (run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276 box17503_15_gram469_run32_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a172969276 box17503_15_gram469_run40_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a2858243a04272a142a1213032a9 box17503_15_gram469_run48_eq (box17503_15_gram469_run56_eq)))))))

def box17503_15_gram469 : Tree 11 := .close 58 0xa21021a99276a2858243a04272a142a1213032a992764276a285824372a142a1729692764276a285824392a172a142a172964276a285824392a172a142a1321072964296a28592a1823142a021a0a285a04182314031321064a997a174a193814381a94121a0a31091a8a285748387a184a1a081
private theorem box17503_15_gram469_checked : box17503_15_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram468_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram469_run (by decide +kernel)

private def box17503_15_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram468_right.bind (run row17503Orientation.signs 2 0x95a891a8))).map Grid.toRows)
private def box17503_15_gram470_run0 : Option (Grid 11) := box17503_15_gram470_run0Rows.map Grid.ofRows
private theorem box17503_15_gram470_run0_eq : (box17503_15_gram468_right.bind (run row17503Orientation.signs 2 0x95a891a8)) = box17503_15_gram470_run0 := by decide +kernel

private theorem box17503_15_gram470_run : box17503_15_gram468_right.bind (run row17503Orientation.signs 2 0x95a891a8) = box17503_15_gram470_run0 :=
  box17503_15_gram470_run0_eq

private def box17503_15_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram470_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram470_left : Option (Grid 11) := box17503_15_gram470_leftRows.map Grid.ofRows
private theorem box17503_15_gram470_left_eq : splitChild? row17503Orientation.signs box17503_15_gram470_run0 0 0 1 8 (189161105121101) false = box17503_15_gram470_left := by decide +kernel

private def box17503_15_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram470_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram470_right : Option (Grid 11) := box17503_15_gram470_rightRows.map Grid.ofRows
private theorem box17503_15_gram470_right_eq : splitChild? row17503Orientation.signs box17503_15_gram470_run0 0 0 1 8 (189161105121101) true = box17503_15_gram470_right := by decide +kernel

private def box17503_15_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram470_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a041403151a850a884a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram471_run0 : Option (Grid 11) := box17503_15_gram471_run0Rows.map Grid.ofRows
private theorem box17503_15_gram471_run0_eq : (box17503_15_gram470_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a041403151a850a884a1a38193814381a0818031)) = box17503_15_gram471_run0 := by decide +kernel

private def box17503_15_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram471_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a0414031))).map Grid.toRows)
private def box17503_15_gram471_run8 : Option (Grid 11) := box17503_15_gram471_run8Rows.map Grid.ofRows
private theorem box17503_15_gram471_run8_eq : (box17503_15_gram471_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a0414031)) = box17503_15_gram471_run8 := by decide +kernel

private def box17503_15_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram471_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1))).map Grid.toRows)
private def box17503_15_gram471_run16 : Option (Grid 11) := box17503_15_gram471_run16Rows.map Grid.ofRows
private theorem box17503_15_gram471_run16_eq : (box17503_15_gram471_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1)) = box17503_15_gram471_run16 := by decide +kernel

private def box17503_15_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram471_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_15_gram471_run24 : Option (Grid 11) := box17503_15_gram471_run24Rows.map Grid.ofRows
private theorem box17503_15_gram471_run24_eq : (box17503_15_gram471_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a1)) = box17503_15_gram471_run24 := by decide +kernel

private def box17503_15_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram471_run24.bind (run row17503Orientation.signs 4 0x5198954354a15198))).map Grid.toRows)
private def box17503_15_gram471_run32 : Option (Grid 11) := box17503_15_gram471_run32Rows.map Grid.ofRows
private theorem box17503_15_gram471_run32_eq : (box17503_15_gram471_run24.bind (run row17503Orientation.signs 4 0x5198954354a15198)) = box17503_15_gram471_run32 := by decide +kernel

private theorem box17503_15_gram471_run : box17503_15_gram470_left.bind (run row17503Orientation.signs 36 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a041403151a850a884a1a38193814381a0818031) = box17503_15_gram471_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a041403151a850a884a1a38193814381a0818031 box17503_15_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a0414031 box17503_15_gram471_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1 box17503_15_gram471_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5198954354a15198954354a15198954354a15198954354a1 box17503_15_gram471_run24_eq (box17503_15_gram471_run32_eq))))

private def box17503_15_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram471_run32 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram471_left : Option (Grid 11) := box17503_15_gram471_leftRows.map Grid.ofRows
private theorem box17503_15_gram471_left_eq : splitChild? row17503Orientation.signs box17503_15_gram471_run32 0 0 1 10 (84448490776068) false = box17503_15_gram471_left := by decide +kernel

private def box17503_15_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram471_run32 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram471_right : Option (Grid 11) := box17503_15_gram471_rightRows.map Grid.ofRows
private theorem box17503_15_gram471_right_eq : splitChild? row17503Orientation.signs box17503_15_gram471_run32 0 0 1 10 (84448490776068) true = box17503_15_gram471_right := by decide +kernel

private def box17503_15_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram471_left.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a897a184a1a381a251a941a341a04121a0))).map Grid.toRows)
private def box17503_15_gram472_run0 : Option (Grid 11) := box17503_15_gram472_run0Rows.map Grid.ofRows
private theorem box17503_15_gram472_run0_eq : (box17503_15_gram471_left.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a897a184a1a381a251a941a341a04121a0)) = box17503_15_gram472_run0 := by decide +kernel

private def box17503_15_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram472_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a8))).map Grid.toRows)
private def box17503_15_gram472_run8 : Option (Grid 11) := box17503_15_gram472_run8Rows.map Grid.ofRows
private theorem box17503_15_gram472_run8_eq : (box17503_15_gram472_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a8)) = box17503_15_gram472_run8 := by decide +kernel

private def box17503_15_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram472_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a285))).map Grid.toRows)
private def box17503_15_gram472_run16 : Option (Grid 11) := box17503_15_gram472_run16Rows.map Grid.ofRows
private theorem box17503_15_gram472_run16_eq : (box17503_15_gram472_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a285)) = box17503_15_gram472_run16 := by decide +kernel

private def box17503_15_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram472_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1))).map Grid.toRows)
private def box17503_15_gram472_run24 : Option (Grid 11) := box17503_15_gram472_run24Rows.map Grid.ofRows
private theorem box17503_15_gram472_run24_eq : (box17503_15_gram472_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1)) = box17503_15_gram472_run24 := by decide +kernel

private def box17503_15_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram472_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1))).map Grid.toRows)
private def box17503_15_gram472_run32 : Option (Grid 11) := box17503_15_gram472_run32Rows.map Grid.ofRows
private theorem box17503_15_gram472_run32_eq : (box17503_15_gram472_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1)) = box17503_15_gram472_run32 := by decide +kernel

private def box17503_15_gram472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram472_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a271325132105198))).map Grid.toRows)
private def box17503_15_gram472_run40 : Option (Grid 11) := box17503_15_gram472_run40Rows.map Grid.ofRows
private theorem box17503_15_gram472_run40_eq : (box17503_15_gram472_run32.bind (run row17503Orientation.signs 8 0x4296927664536592637254a192a172a142a1a271325132105198)) = box17503_15_gram472_run40 := by decide +kernel

private def box17503_15_gram472_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram472_run40.bind (run row17503Orientation.signs 5 0x42969276645365926372))).map Grid.toRows)
private def box17503_15_gram472_run48 : Option (Grid 11) := box17503_15_gram472_run48Rows.map Grid.ofRows
private theorem box17503_15_gram472_run48_eq : (box17503_15_gram472_run40.bind (run row17503Orientation.signs 5 0x42969276645365926372)) = box17503_15_gram472_run48 := by decide +kernel

private theorem box17503_15_gram472_run : box17503_15_gram471_left.bind (run row17503Orientation.signs 53 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a897a184a1a381a251a941a341a04121a0) = box17503_15_gram472_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a897a184a1a381a251a941a341a04121a0 box17503_15_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a8 box17503_15_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a285 box17503_15_gram472_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1 box17503_15_gram472_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1 box17503_15_gram472_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x4296927664536592637254a192a172a142a1a271325132105198 box17503_15_gram472_run40_eq (box17503_15_gram472_run48_eq))))))

def box17503_15_gram472 : Tree 11 := .close 53 0x4296927664536592637254a192a172a142a1a27132513210519821a772969276a285954354a192a172a1823121a0321053a85198a285954354a1a0418231403142a021a032105198a2859384954354a14381823121a0321051a897a184a1a381a251a941a341a04121a0
private theorem box17503_15_gram472_checked : box17503_15_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram471_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram472_run (by decide +kernel)

private def box17503_15_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram471_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381a941823121a091a8718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram473_run0 : Option (Grid 11) := box17503_15_gram473_run0Rows.map Grid.ofRows
private theorem box17503_15_gram473_run0_eq : (box17503_15_gram471_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381a941823121a091a8718387a184a1a081)) = box17503_15_gram473_run0 := by decide +kernel

private def box17503_15_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram473_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381))).map Grid.toRows)
private def box17503_15_gram473_run8 : Option (Grid 11) := box17503_15_gram473_run8Rows.map Grid.ofRows
private theorem box17503_15_gram473_run8_eq : (box17503_15_gram473_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381)) = box17503_15_gram473_run8 := by decide +kernel

private def box17503_15_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram473_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285))).map Grid.toRows)
private def box17503_15_gram473_run16 : Option (Grid 11) := box17503_15_gram473_run16Rows.map Grid.ofRows
private theorem box17503_15_gram473_run16_eq : (box17503_15_gram473_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285)) = box17503_15_gram473_run16 := by decide +kernel

private def box17503_15_gram473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram473_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a32132107296))).map Grid.toRows)
private def box17503_15_gram473_run24 : Option (Grid 11) := box17503_15_gram473_run24Rows.map Grid.ofRows
private theorem box17503_15_gram473_run24_eq : (box17503_15_gram473_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a2718231a32132107296)) = box17503_15_gram473_run24 := by decide +kernel

private def box17503_15_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram473_run24.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_15_gram473_run32 : Option (Grid 11) := box17503_15_gram473_run32Rows.map Grid.ofRows
private theorem box17503_15_gram473_run32_eq : (box17503_15_gram473_run24.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_15_gram473_run32 := by decide +kernel

private theorem box17503_15_gram473_run : box17503_15_gram471_right.bind (run row17503Orientation.signs 36 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381a941823121a091a8718387a184a1a081) = box17503_15_gram473_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381a941823121a091a8718387a184a1a081 box17503_15_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381 box17503_15_gram473_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285 box17503_15_gram473_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a8927682a5a28572a1a2718231a32132107296 box17503_15_gram473_run24_eq (box17503_15_gram473_run32_eq))))

def box17503_15_gram473 : Tree 11 := .close 36 0x321021a932a8927682a5a28572a1a2718231a321321072969276a28592a172a1823121a03210a285a0418231403121a03210a28597a14381a941823121a091a8718387a184a1a081
private theorem box17503_15_gram473_checked : box17503_15_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram471_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram473_run (by decide +kernel)

def box17503_15_gram471 : Tree 11 := .split 36 0x5198954354a15198954354a15198954354a15198954354a15198954354a151989543321053a854a1a341a041403121a051204381a041403151a850a884a1a38193814381a0818031 1 10 (84448490776068) box17503_15_gram472 box17503_15_gram473
private theorem box17503_15_gram471_checked : box17503_15_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram470_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram471_run box17503_15_gram471_left_eq box17503_15_gram471_right_eq box17503_15_gram472_checked box17503_15_gram473_checked

private def box17503_15_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram470_right.bind (run row17503Orientation.signs 8 0x81328231328082302130321032a882a5a285a3844381823121a0a21084a1a381a08184318031))).map Grid.toRows)
private def box17503_15_gram474_run0 : Option (Grid 11) := box17503_15_gram474_run0Rows.map Grid.ofRows
private theorem box17503_15_gram474_run0_eq : (box17503_15_gram470_right.bind (run row17503Orientation.signs 8 0x81328231328082302130321032a882a5a285a3844381823121a0a21084a1a381a08184318031)) = box17503_15_gram474_run0 := by decide +kernel

private def box17503_15_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram474_run0.bind (run row17503Orientation.signs 8 0x81328231328082302130321032a882a5a285a3844381))).map Grid.toRows)
private def box17503_15_gram474_run8 : Option (Grid 11) := box17503_15_gram474_run8Rows.map Grid.ofRows
private theorem box17503_15_gram474_run8_eq : (box17503_15_gram474_run0.bind (run row17503Orientation.signs 8 0x81328231328082302130321032a882a5a285a3844381)) = box17503_15_gram474_run8 := by decide +kernel

private def box17503_15_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram474_run8.bind (run row17503Orientation.signs 3 0x813282313280))).map Grid.toRows)
private def box17503_15_gram474_run16 : Option (Grid 11) := box17503_15_gram474_run16Rows.map Grid.ofRows
private theorem box17503_15_gram474_run16_eq : (box17503_15_gram474_run8.bind (run row17503Orientation.signs 3 0x813282313280)) = box17503_15_gram474_run16 := by decide +kernel

private theorem box17503_15_gram474_run : box17503_15_gram470_right.bind (run row17503Orientation.signs 19 0x81328231328082302130321032a882a5a285a3844381823121a0a21084a1a381a08184318031) = box17503_15_gram474_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x81328231328082302130321032a882a5a285a3844381823121a0a21084a1a381a08184318031 box17503_15_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x81328231328082302130321032a882a5a285a3844381 box17503_15_gram474_run8_eq (box17503_15_gram474_run16_eq))

def box17503_15_gram474 : Tree 11 := .close 19 0x81328231328082302130321032a882a5a285a3844381823121a0a21084a1a381a08184318031
private theorem box17503_15_gram474_checked : box17503_15_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram470_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram474_run (by decide +kernel)

def box17503_15_gram470 : Tree 11 := .split 2 0x95a891a8 1 8 (189161105121101) box17503_15_gram471 box17503_15_gram474
private theorem box17503_15_gram470_checked : box17503_15_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram468_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram470_run box17503_15_gram470_left_eq box17503_15_gram470_right_eq box17503_15_gram471_checked box17503_15_gram474_checked

def box17503_15_gram468 : Tree 11 := .split 6 0x321021a0a0414031438184a1 8 10 (-139702372770378) box17503_15_gram469 box17503_15_gram470
private theorem box17503_15_gram468_checked : box17503_15_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram467_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram468_run box17503_15_gram468_left_eq box17503_15_gram468_right_eq box17503_15_gram469_checked box17503_15_gram470_checked

private def box17503_15_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram467_right.bind (run row17503Orientation.signs 8 0x321021a0a310a041403164a9a94191a891a451a4748387a184a1a081))).map Grid.toRows)
private def box17503_15_gram475_run0 : Option (Grid 11) := box17503_15_gram475_run0Rows.map Grid.ofRows
private theorem box17503_15_gram475_run0_eq : (box17503_15_gram467_right.bind (run row17503Orientation.signs 8 0x321021a0a310a041403164a9a94191a891a451a4748387a184a1a081)) = box17503_15_gram475_run0 := by decide +kernel

private def box17503_15_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram475_run0.bind (run row17503Orientation.signs 6 0x321021a0a310a041403164a9))).map Grid.toRows)
private def box17503_15_gram475_run8 : Option (Grid 11) := box17503_15_gram475_run8Rows.map Grid.ofRows
private theorem box17503_15_gram475_run8_eq : (box17503_15_gram475_run0.bind (run row17503Orientation.signs 6 0x321021a0a310a041403164a9)) = box17503_15_gram475_run8 := by decide +kernel

private theorem box17503_15_gram475_run : box17503_15_gram467_right.bind (run row17503Orientation.signs 14 0x321021a0a310a041403164a9a94191a891a451a4748387a184a1a081) = box17503_15_gram475_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x321021a0a310a041403164a9a94191a891a451a4748387a184a1a081 box17503_15_gram475_run0_eq (box17503_15_gram475_run8_eq)

private def box17503_15_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram475_run8 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram475_left : Option (Grid 11) := box17503_15_gram475_leftRows.map Grid.ofRows
private theorem box17503_15_gram475_left_eq : splitChild? row17503Orientation.signs box17503_15_gram475_run8 0 0 8 10 (-139702372770378) false = box17503_15_gram475_left := by decide +kernel

private def box17503_15_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram475_run8 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram475_right : Option (Grid 11) := box17503_15_gram475_rightRows.map Grid.ofRows
private theorem box17503_15_gram475_right_eq : splitChild? row17503Orientation.signs box17503_15_gram475_run8 0 0 8 10 (-139702372770378) true = box17503_15_gram475_right := by decide +kernel

private def box17503_15_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram475_left.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824384a142a142a021a0a3104310a2104210a28540a1a081))).map Grid.toRows)
private def box17503_15_gram476_run0 : Option (Grid 11) := box17503_15_gram476_run0Rows.map Grid.ofRows
private theorem box17503_15_gram476_run0_eq : (box17503_15_gram475_left.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824384a142a142a021a0a3104310a2104210a28540a1a081)) = box17503_15_gram476_run0 := by decide +kernel

private def box17503_15_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram476_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824384a142a142a0))).map Grid.toRows)
private def box17503_15_gram476_run8 : Option (Grid 11) := box17503_15_gram476_run8Rows.map Grid.ofRows
private theorem box17503_15_gram476_run8_eq : (box17503_15_gram476_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824384a142a142a0)) = box17503_15_gram476_run8 := by decide +kernel

private def box17503_15_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram476_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_15_gram476_run16 : Option (Grid 11) := box17503_15_gram476_run16Rows.map Grid.ofRows
private theorem box17503_15_gram476_run16_eq : (box17503_15_gram476_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_15_gram476_run16 := by decide +kernel

private theorem box17503_15_gram476_run : box17503_15_gram475_left.bind (run row17503Orientation.signs 17 0x312032a882a5a285a384824384a142a142a021a0a3104310a2104210a28540a1a081) = box17503_15_gram476_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312032a882a5a285a384824384a142a142a021a0a3104310a2104210a28540a1a081 box17503_15_gram476_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a882a5a285a384824384a142a142a0 box17503_15_gram476_run8_eq (box17503_15_gram476_run16_eq))

def box17503_15_gram476 : Tree 11 := .close 17 0x312032a882a5a285a384824384a142a142a021a0a3104310a2104210a28540a1a081
private theorem box17503_15_gram476_checked : box17503_15_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram475_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram476_run (by decide +kernel)

private def box17503_15_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram475_right.bind (run row17503Orientation.signs 4 0x54a195a853a851a8))).map Grid.toRows)
private def box17503_15_gram477_run0 : Option (Grid 11) := box17503_15_gram477_run0Rows.map Grid.ofRows
private theorem box17503_15_gram477_run0_eq : (box17503_15_gram475_right.bind (run row17503Orientation.signs 4 0x54a195a853a851a8)) = box17503_15_gram477_run0 := by decide +kernel

private theorem box17503_15_gram477_run : box17503_15_gram475_right.bind (run row17503Orientation.signs 4 0x54a195a853a851a8) = box17503_15_gram477_run0 :=
  box17503_15_gram477_run0_eq

private def box17503_15_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram477_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram477_left : Option (Grid 11) := box17503_15_gram477_leftRows.map Grid.ofRows
private theorem box17503_15_gram477_left_eq : splitChild? row17503Orientation.signs box17503_15_gram477_run0 0 0 1 8 (189161105121101) false = box17503_15_gram477_left := by decide +kernel

private def box17503_15_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram477_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram477_right : Option (Grid 11) := box17503_15_gram477_rightRows.map Grid.ofRows
private theorem box17503_15_gram477_right_eq : splitChild? row17503Orientation.signs box17503_15_gram477_run0 0 0 1 8 (189161105121101) true = box17503_15_gram477_right := by decide +kernel

private def box17503_15_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram477_left.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram478_run0 : Option (Grid 11) := box17503_15_gram478_run0Rows.map Grid.ofRows
private theorem box17503_15_gram478_run0_eq : (box17503_15_gram477_left.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031)) = box17503_15_gram478_run0 := by decide +kernel

private def box17503_15_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run0.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183))).map Grid.toRows)
private def box17503_15_gram478_run8 : Option (Grid 11) := box17503_15_gram478_run8Rows.map Grid.ofRows
private theorem box17503_15_gram478_run8_eq : (box17503_15_gram478_run0.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183)) = box17503_15_gram478_run8 := by decide +kernel

private def box17503_15_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run8.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a1))).map Grid.toRows)
private def box17503_15_gram478_run16 : Option (Grid 11) := box17503_15_gram478_run16Rows.map Grid.ofRows
private theorem box17503_15_gram478_run16_eq : (box17503_15_gram478_run8.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a1)) = box17503_15_gram478_run16 := by decide +kernel

private def box17503_15_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run16.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a0414031))).map Grid.toRows)
private def box17503_15_gram478_run24 : Option (Grid 11) := box17503_15_gram478_run24Rows.map Grid.ofRows
private theorem box17503_15_gram478_run24_eq : (box17503_15_gram478_run16.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a0414031)) = box17503_15_gram478_run24 := by decide +kernel

private def box17503_15_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run24.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a2858231))).map Grid.toRows)
private def box17503_15_gram478_run32 : Option (Grid 11) := box17503_15_gram478_run32Rows.map Grid.ofRows
private theorem box17503_15_gram478_run32_eq : (box17503_15_gram478_run24.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a2858231)) = box17503_15_gram478_run32 := by decide +kernel

private def box17503_15_gram478_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run32.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a285))).map Grid.toRows)
private def box17503_15_gram478_run40 : Option (Grid 11) := box17503_15_gram478_run40Rows.map Grid.ofRows
private theorem box17503_15_gram478_run40_eq : (box17503_15_gram478_run32.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a285)) = box17503_15_gram478_run40 := by decide +kernel

private def box17503_15_gram478_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run40.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296))).map Grid.toRows)
private def box17503_15_gram478_run48 : Option (Grid 11) := box17503_15_gram478_run48Rows.map Grid.ofRows
private theorem box17503_15_gram478_run48_eq : (box17503_15_gram478_run40.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296)) = box17503_15_gram478_run48 := by decide +kernel

private def box17503_15_gram478_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run48.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285))).map Grid.toRows)
private def box17503_15_gram478_run56 : Option (Grid 11) := box17503_15_gram478_run56Rows.map Grid.ofRows
private theorem box17503_15_gram478_run56_eq : (box17503_15_gram478_run48.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285)) = box17503_15_gram478_run56 := by decide +kernel

private def box17503_15_gram478_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run56.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a1))).map Grid.toRows)
private def box17503_15_gram478_run64 : Option (Grid 11) := box17503_15_gram478_run64Rows.map Grid.ofRows
private theorem box17503_15_gram478_run64_eq : (box17503_15_gram478_run56.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a1)) = box17503_15_gram478_run64 := by decide +kernel

private def box17503_15_gram478_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run64.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a321))).map Grid.toRows)
private def box17503_15_gram478_run72 : Option (Grid 11) := box17503_15_gram478_run72Rows.map Grid.ofRows
private theorem box17503_15_gram478_run72_eq : (box17503_15_gram478_run64.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a321)) = box17503_15_gram478_run72 := by decide +kernel

private def box17503_15_gram478_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run72.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a87296))).map Grid.toRows)
private def box17503_15_gram478_run80 : Option (Grid 11) := box17503_15_gram478_run80Rows.map Grid.ofRows
private theorem box17503_15_gram478_run80_eq : (box17503_15_gram478_run72.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a87296)) = box17503_15_gram478_run80 := by decide +kernel

private def box17503_15_gram478_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run80.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a1))).map Grid.toRows)
private def box17503_15_gram478_run88 : Option (Grid 11) := box17503_15_gram478_run88Rows.map Grid.ofRows
private theorem box17503_15_gram478_run88_eq : (box17503_15_gram478_run80.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a1)) = box17503_15_gram478_run88 := by decide +kernel

private def box17503_15_gram478_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run88.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130))).map Grid.toRows)
private def box17503_15_gram478_run96 : Option (Grid 11) := box17503_15_gram478_run96Rows.map Grid.ofRows
private theorem box17503_15_gram478_run96_eq : (box17503_15_gram478_run88.bind (run row17503Orientation.signs 8 0x86a764a74276a28587a38243a69292a172a142a13251a3212130)) = box17503_15_gram478_run96 := by decide +kernel

private def box17503_15_gram478_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_run96.bind (run row17503Orientation.signs 5 0x86a764a74276a28587a3))).map Grid.toRows)
private def box17503_15_gram478_run104 : Option (Grid 11) := box17503_15_gram478_run104Rows.map Grid.ofRows
private theorem box17503_15_gram478_run104_eq : (box17503_15_gram478_run96.bind (run row17503Orientation.signs 5 0x86a764a74276a28587a3)) = box17503_15_gram478_run104 := by decide +kernel

private theorem box17503_15_gram478_run : box17503_15_gram477_left.bind (run row17503Orientation.signs 109 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031) = box17503_15_gram478_run104 :=
  run_from_eq row17503Orientation.signs 8 101 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031 box17503_15_gram478_run0_eq (run_from_eq row17503Orientation.signs 8 93 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183 box17503_15_gram478_run8_eq (run_from_eq row17503Orientation.signs 8 85 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a1 box17503_15_gram478_run16_eq (run_from_eq row17503Orientation.signs 8 77 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a0414031 box17503_15_gram478_run24_eq (run_from_eq row17503Orientation.signs 8 69 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a2858231 box17503_15_gram478_run32_eq (run_from_eq row17503Orientation.signs 8 61 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a285 box17503_15_gram478_run40_eq (run_from_eq row17503Orientation.signs 8 53 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296 box17503_15_gram478_run48_eq (run_from_eq row17503Orientation.signs 8 45 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285 box17503_15_gram478_run56_eq (run_from_eq row17503Orientation.signs 8 37 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a1 box17503_15_gram478_run64_eq (run_from_eq row17503Orientation.signs 8 29 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a321 box17503_15_gram478_run72_eq (run_from_eq row17503Orientation.signs 8 21 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a87296 box17503_15_gram478_run80_eq (run_from_eq row17503Orientation.signs 8 13 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a1 box17503_15_gram478_run88_eq (run_from_eq row17503Orientation.signs 8 5 0x86a764a74276a28587a38243a69292a172a142a13251a3212130 box17503_15_gram478_run96_eq (box17503_15_gram478_run104_eq)))))))))))))

private def box17503_15_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram478_run104 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram478_left : Option (Grid 11) := box17503_15_gram478_leftRows.map Grid.ofRows
private theorem box17503_15_gram478_left_eq : splitChild? row17503Orientation.signs box17503_15_gram478_run104 0 0 1 10 (96727131219248) false = box17503_15_gram478_left := by decide +kernel

private def box17503_15_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram478_run104 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram478_right : Option (Grid 11) := box17503_15_gram478_rightRows.map Grid.ofRows
private theorem box17503_15_gram478_right_eq : splitChild? row17503Orientation.signs box17503_15_gram478_run104 0 0 1 10 (96727131219248) true = box17503_15_gram478_right := by decide +kernel

private def box17503_15_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_left.bind (run row17503Orientation.signs 8 0x217661947183648284a182a172a142a182312130a2103210))).map Grid.toRows)
private def box17503_15_gram479_run0 : Option (Grid 11) := box17503_15_gram479_run0Rows.map Grid.ofRows
private theorem box17503_15_gram479_run0_eq : (box17503_15_gram478_left.bind (run row17503Orientation.signs 8 0x217661947183648284a182a172a142a182312130a2103210)) = box17503_15_gram479_run0 := by decide +kernel

private def box17503_15_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram479_run0.bind (run row17503Orientation.signs 4 0x2176619471836482))).map Grid.toRows)
private def box17503_15_gram479_run8 : Option (Grid 11) := box17503_15_gram479_run8Rows.map Grid.ofRows
private theorem box17503_15_gram479_run8_eq : (box17503_15_gram479_run0.bind (run row17503Orientation.signs 4 0x2176619471836482)) = box17503_15_gram479_run8 := by decide +kernel

private theorem box17503_15_gram479_run : box17503_15_gram478_left.bind (run row17503Orientation.signs 12 0x217661947183648284a182a172a142a182312130a2103210) = box17503_15_gram479_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x217661947183648284a182a172a142a182312130a2103210 box17503_15_gram479_run0_eq (box17503_15_gram479_run8_eq)

def box17503_15_gram479 : Tree 11 := .close 12 0x217661947183648284a182a172a142a182312130a2103210
private theorem box17503_15_gram479_checked : box17503_15_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram478_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram479_run (by decide +kernel)

private def box17503_15_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram478_right.bind (run row17503Orientation.signs 8 0x217661947183648287a184a182a172a142a12130))).map Grid.toRows)
private def box17503_15_gram480_run0 : Option (Grid 11) := box17503_15_gram480_run0Rows.map Grid.ofRows
private theorem box17503_15_gram480_run0_eq : (box17503_15_gram478_right.bind (run row17503Orientation.signs 8 0x217661947183648287a184a182a172a142a12130)) = box17503_15_gram480_run0 := by decide +kernel

private def box17503_15_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram480_run0.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_15_gram480_run8 : Option (Grid 11) := box17503_15_gram480_run8Rows.map Grid.ofRows
private theorem box17503_15_gram480_run8_eq : (box17503_15_gram480_run0.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_15_gram480_run8 := by decide +kernel

private theorem box17503_15_gram480_run : box17503_15_gram478_right.bind (run row17503Orientation.signs 10 0x217661947183648287a184a182a172a142a12130) = box17503_15_gram480_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x217661947183648287a184a182a172a142a12130 box17503_15_gram480_run0_eq (box17503_15_gram480_run8_eq)

def box17503_15_gram480 : Tree 11 := .close 10 0x217661947183648287a184a182a172a142a12130
private theorem box17503_15_gram480_checked : box17503_15_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram478_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram480_run (by decide +kernel)

def box17503_15_gram478 : Tree 11 := .split 109 0x86a764a74276a28587a38243a69292a172a142a13251a3212130321053a8729692764276a285824392a172a142a13251a3212130321053a872964276a285824392a172a142a13251a3212130321053a872964276a285824392a172a13251a3212130321072964276a285824392a172a142a13251213032107296a285824392a142a1325121303210a2853251823121303210325121a0a285823121a0321053a85198a251a341a041403142a021a095a85198954397a174a154a14381a0414031421053a851a851987183954384a140a1a38193814381a0818031 1 10 (96727131219248) box17503_15_gram479 box17503_15_gram480
private theorem box17503_15_gram478_checked : box17503_15_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram477_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram478_run box17503_15_gram478_left_eq box17503_15_gram478_right_eq box17503_15_gram479_checked box17503_15_gram480_checked

private def box17503_15_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram477_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_15_gram481_run0 : Option (Grid 11) := box17503_15_gram481_run0Rows.map Grid.ofRows
private theorem box17503_15_gram481_run0_eq : (box17503_15_gram477_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_15_gram481_run0 := by decide +kernel

private theorem box17503_15_gram481_run : box17503_15_gram477_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_15_gram481_run0 :=
  box17503_15_gram481_run0_eq

def box17503_15_gram481 : Tree 11 := .close 2 0x41a88431
private theorem box17503_15_gram481_checked : box17503_15_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram477_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram481_run (by decide +kernel)

def box17503_15_gram477 : Tree 11 := .split 4 0x54a195a853a851a8 1 8 (189161105121101) box17503_15_gram478 box17503_15_gram481
private theorem box17503_15_gram477_checked : box17503_15_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram475_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram477_run box17503_15_gram477_left_eq box17503_15_gram477_right_eq box17503_15_gram478_checked box17503_15_gram481_checked

def box17503_15_gram475 : Tree 11 := .split 14 0x321021a0a310a041403164a9a94191a891a451a4748387a184a1a081 8 10 (-139702372770378) box17503_15_gram476 box17503_15_gram477
private theorem box17503_15_gram475_checked : box17503_15_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram467_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram475_run box17503_15_gram475_left_eq box17503_15_gram475_right_eq box17503_15_gram476_checked box17503_15_gram477_checked

def box17503_15_gram467 : Tree 11 := .split 4 0x438184a1a0818431 1 10 (90587810997658) box17503_15_gram468 box17503_15_gram475
theorem box17503_15_gram467_checked : box17503_15_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram467_run box17503_15_gram467_left_eq box17503_15_gram467_right_eq box17503_15_gram468_checked box17503_15_gram475_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

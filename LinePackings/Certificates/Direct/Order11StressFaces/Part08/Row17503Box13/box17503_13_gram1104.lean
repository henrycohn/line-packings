module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1103_left.bind (run row17503Orientation.signs 7 0x938175a853a891a8a28587a1a381))).map Grid.toRows)
private def box17503_13_gram1104_run0 : Option (Grid 11) := box17503_13_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1104_run0_eq : (box17503_13_gram1103_left.bind (run row17503Orientation.signs 7 0x938175a853a891a8a28587a1a381)) = box17503_13_gram1104_run0 := by decide +kernel

private theorem box17503_13_gram1104_run : box17503_13_gram1103_left.bind (run row17503Orientation.signs 7 0x938175a853a891a8a28587a1a381) = box17503_13_gram1104_run0 :=
  box17503_13_gram1104_run0_eq

private def box17503_13_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1104_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1104_left : Option (Grid 11) := box17503_13_gram1104_leftRows.map Grid.ofRows
private theorem box17503_13_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1104_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1104_left := by decide +kernel

private def box17503_13_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1104_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1104_right : Option (Grid 11) := box17503_13_gram1104_rightRows.map Grid.ofRows
private theorem box17503_13_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1104_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1104_right := by decide +kernel

private def box17503_13_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1104_left.bind (run row17503Orientation.signs 8 0x7451a041403195a8954354a1438151a884a1a941))).map Grid.toRows)
private def box17503_13_gram1105_run0 : Option (Grid 11) := box17503_13_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1105_run0_eq : (box17503_13_gram1104_left.bind (run row17503Orientation.signs 8 0x7451a041403195a8954354a1438151a884a1a941)) = box17503_13_gram1105_run0 := by decide +kernel

private def box17503_13_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1105_run0.bind (run row17503Orientation.signs 2 0x7451a041))).map Grid.toRows)
private def box17503_13_gram1105_run8 : Option (Grid 11) := box17503_13_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1105_run8_eq : (box17503_13_gram1105_run0.bind (run row17503Orientation.signs 2 0x7451a041)) = box17503_13_gram1105_run8 := by decide +kernel

private theorem box17503_13_gram1105_run : box17503_13_gram1104_left.bind (run row17503Orientation.signs 10 0x7451a041403195a8954354a1438151a884a1a941) = box17503_13_gram1105_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x7451a041403195a8954354a1438151a884a1a941 box17503_13_gram1105_run0_eq (box17503_13_gram1105_run8_eq)

private def box17503_13_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1105_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1105_left : Option (Grid 11) := box17503_13_gram1105_leftRows.map Grid.ofRows
private theorem box17503_13_gram1105_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1105_run8 0 0 1 8 (188213684013902) false = box17503_13_gram1105_left := by decide +kernel

private def box17503_13_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1105_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1105_right : Option (Grid 11) := box17503_13_gram1105_rightRows.map Grid.ofRows
private theorem box17503_13_gram1105_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1105_run8 0 0 1 8 (188213684013902) true = box17503_13_gram1105_right := by decide +kernel

private def box17503_13_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1105_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403121a04381a04140315198718384a14381a0818031))).map Grid.toRows)
private def box17503_13_gram1106_run0 : Option (Grid 11) := box17503_13_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1106_run0_eq : (box17503_13_gram1105_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403121a04381a04140315198718384a14381a0818031)) = box17503_13_gram1106_run0 := by decide +kernel

private def box17503_13_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1106_run0.bind (run row17503Orientation.signs 7 0xa25121a0a251a041403121a04381))).map Grid.toRows)
private def box17503_13_gram1106_run8 : Option (Grid 11) := box17503_13_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1106_run8_eq : (box17503_13_gram1106_run0.bind (run row17503Orientation.signs 7 0xa25121a0a251a041403121a04381)) = box17503_13_gram1106_run8 := by decide +kernel

private theorem box17503_13_gram1106_run : box17503_13_gram1105_left.bind (run row17503Orientation.signs 15 0xa25121a0a251a041403121a04381a04140315198718384a14381a0818031) = box17503_13_gram1106_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a251a041403121a04381a04140315198718384a14381a0818031 box17503_13_gram1106_run0_eq (box17503_13_gram1106_run8_eq)

private def box17503_13_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1106_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1106_left : Option (Grid 11) := box17503_13_gram1106_leftRows.map Grid.ofRows
private theorem box17503_13_gram1106_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1106_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1106_left := by decide +kernel

private def box17503_13_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1106_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1106_right : Option (Grid 11) := box17503_13_gram1106_rightRows.map Grid.ofRows
private theorem box17503_13_gram1106_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1106_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1106_right := by decide +kernel

private def box17503_13_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1106_left.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a184a174a1a381a251a941a341a04121a0))).map Grid.toRows)
private def box17503_13_gram1107_run0 : Option (Grid 11) := box17503_13_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run0_eq : (box17503_13_gram1106_left.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a184a174a1a381a251a941a341a04121a0)) = box17503_13_gram1107_run0 := by decide +kernel

private def box17503_13_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run0.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a1))).map Grid.toRows)
private def box17503_13_gram1107_run8 : Option (Grid 11) := box17503_13_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run8_eq : (box17503_13_gram1107_run0.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a1)) = box17503_13_gram1107_run8 := by decide +kernel

private def box17503_13_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run8.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381))).map Grid.toRows)
private def box17503_13_gram1107_run16 : Option (Grid 11) := box17503_13_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run16_eq : (box17503_13_gram1107_run8.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381)) = box17503_13_gram1107_run16 := by decide +kernel

private def box17503_13_gram1107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run16.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341))).map Grid.toRows)
private def box17503_13_gram1107_run24 : Option (Grid 11) := box17503_13_gram1107_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run24_eq : (box17503_13_gram1107_run16.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341)) = box17503_13_gram1107_run24 := by decide +kernel

private def box17503_13_gram1107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run24.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a87296))).map Grid.toRows)
private def box17503_13_gram1107_run32 : Option (Grid 11) := box17503_13_gram1107_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run32_eq : (box17503_13_gram1107_run24.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a87296)) = box17503_13_gram1107_run32 := by decide +kernel

private def box17503_13_gram1107_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run32.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253))).map Grid.toRows)
private def box17503_13_gram1107_run40 : Option (Grid 11) := box17503_13_gram1107_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run40_eq : (box17503_13_gram1107_run32.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253)) = box17503_13_gram1107_run40 := by decide +kernel

private def box17503_13_gram1107_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run40.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a2858243))).map Grid.toRows)
private def box17503_13_gram1107_run48 : Option (Grid 11) := box17503_13_gram1107_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run48_eq : (box17503_13_gram1107_run40.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a2858243)) = box17503_13_gram1107_run48 := by decide +kernel

private def box17503_13_gram1107_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run48.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1))).map Grid.toRows)
private def box17503_13_gram1107_run56 : Option (Grid 11) := box17503_13_gram1107_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run56_eq : (box17503_13_gram1107_run48.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1)) = box17503_13_gram1107_run56 := by decide +kernel

private def box17503_13_gram1107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run56.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a172513251))).map Grid.toRows)
private def box17503_13_gram1107_run64 : Option (Grid 11) := box17503_13_gram1107_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run64_eq : (box17503_13_gram1107_run56.bind (run row17503Orientation.signs 8 0x427674a272a142a1a24121303210729692764276a285824392a142a172513251)) = box17503_13_gram1107_run64 := by decide +kernel

private def box17503_13_gram1107_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1107_run64.bind (run row17503Orientation.signs 8 0x427674a272a142a1a241213032107296))).map Grid.toRows)
private def box17503_13_gram1107_run72 : Option (Grid 11) := box17503_13_gram1107_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1107_run72_eq : (box17503_13_gram1107_run64.bind (run row17503Orientation.signs 8 0x427674a272a142a1a241213032107296)) = box17503_13_gram1107_run72 := by decide +kernel

private theorem box17503_13_gram1107_run : box17503_13_gram1106_left.bind (run row17503Orientation.signs 80 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a184a174a1a381a251a941a341a04121a0) = box17503_13_gram1107_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a184a174a1a381a251a941a341a04121a0 box17503_13_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a1 box17503_13_gram1107_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381 box17503_13_gram1107_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341 box17503_13_gram1107_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a87296 box17503_13_gram1107_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253 box17503_13_gram1107_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a2858243 box17503_13_gram1107_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1 box17503_13_gram1107_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x427674a272a142a1a24121303210729692764276a285824392a142a172513251 box17503_13_gram1107_run64_eq (box17503_13_gram1107_run72_eq)))))))))

def box17503_13_gram1107 : Tree 11 := .close 80 0x427674a272a142a1a24121303210729692764276a285824392a142a1725132512130321072964276a285824392a142a1725132512130321072964276a285824392a1325121a0321072964276a2854253824392a1a251725121a0321053a872964276425354a192a142a1a2517251a341a041403121a032105198729692a14381a251425121a064a995a853a897a175a184a174a1a381a251a941a341a04121a0
private theorem box17503_13_gram1107_checked : box17503_13_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1106_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1107_run (by decide +kernel)

private def box17503_13_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1106_right.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a791a4718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1108_run0 : Option (Grid 11) := box17503_13_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run0_eq : (box17503_13_gram1106_right.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a791a4718387a184a140a1a381a081a941)) = box17503_13_gram1108_run0 := by decide +kernel

private def box17503_13_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1108_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a7))).map Grid.toRows)
private def box17503_13_gram1108_run8 : Option (Grid 11) := box17503_13_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run8_eq : (box17503_13_gram1108_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a7)) = box17503_13_gram1108_run8 := by decide +kernel

private def box17503_13_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1108_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0))).map Grid.toRows)
private def box17503_13_gram1108_run16 : Option (Grid 11) := box17503_13_gram1108_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run16_eq : (box17503_13_gram1108_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0)) = box17503_13_gram1108_run16 := by decide +kernel

private def box17503_13_gram1108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1108_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a1))).map Grid.toRows)
private def box17503_13_gram1108_run24 : Option (Grid 11) := box17503_13_gram1108_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run24_eq : (box17503_13_gram1108_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a1)) = box17503_13_gram1108_run24 := by decide +kernel

private def box17503_13_gram1108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1108_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a341403142803210))).map Grid.toRows)
private def box17503_13_gram1108_run32 : Option (Grid 11) := box17503_13_gram1108_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run32_eq : (box17503_13_gram1108_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a341403142803210)) = box17503_13_gram1108_run32 := by decide +kernel

private def box17503_13_gram1108_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1108_run32.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a2856194))).map Grid.toRows)
private def box17503_13_gram1108_run40 : Option (Grid 11) := box17503_13_gram1108_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run40_eq : (box17503_13_gram1108_run32.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a2856194)) = box17503_13_gram1108_run40 := by decide +kernel

private def box17503_13_gram1108_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1108_run40.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251))).map Grid.toRows)
private def box17503_13_gram1108_run48 : Option (Grid 11) := box17503_13_gram1108_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run48_eq : (box17503_13_gram1108_run40.bind (run row17503Orientation.signs 8 0x321032a8217682a5a2856194a27172617251)) = box17503_13_gram1108_run48 := by decide +kernel

private def box17503_13_gram1108_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1108_run48.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram1108_run56 : Option (Grid 11) := box17503_13_gram1108_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1108_run56_eq : (box17503_13_gram1108_run48.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram1108_run56 := by decide +kernel

private theorem box17503_13_gram1108_run : box17503_13_gram1106_right.bind (run row17503Orientation.signs 57 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a791a4718387a184a140a1a381a081a941) = box17503_13_gram1108_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a791a4718387a184a140a1a381a081a941 box17503_13_gram1108_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a7 box17503_13_gram1108_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0 box17503_13_gram1108_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a1 box17503_13_gram1108_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a341403142803210 box17503_13_gram1108_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a2856194 box17503_13_gram1108_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a8217682a5a2856194a27172617251 box17503_13_gram1108_run48_eq (box17503_13_gram1108_run56_eq)))))))

def box17503_13_gram1108 : Tree 11 := .close 57 0x321032a8217682a5a2856194a27172617251a341823164802130612032a8a28561948243605265714351a34140314280321064a951987296429682a56194504397a175a154a192a142a143814251a94121a0a21064a961a995a853a891a8519886a791a4718387a184a140a1a381a081a941
private theorem box17503_13_gram1108_checked : box17503_13_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1106_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1108_run (by decide +kernel)

def box17503_13_gram1106 : Tree 11 := .split 15 0xa25121a0a251a041403121a04381a04140315198718384a14381a0818031 1 10 (107402298732381) box17503_13_gram1107 box17503_13_gram1108
private theorem box17503_13_gram1106_checked : box17503_13_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1105_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1106_run box17503_13_gram1106_left_eq box17503_13_gram1106_right_eq box17503_13_gram1107_checked box17503_13_gram1108_checked

private def box17503_13_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1105_right.bind (run row17503Orientation.signs 8 0x8230321032a882a5a3844381a25121a0a210519884a1a381a08184318031))).map Grid.toRows)
private def box17503_13_gram1109_run0 : Option (Grid 11) := box17503_13_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1109_run0_eq : (box17503_13_gram1105_right.bind (run row17503Orientation.signs 8 0x8230321032a882a5a3844381a25121a0a210519884a1a381a08184318031)) = box17503_13_gram1109_run0 := by decide +kernel

private def box17503_13_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1109_run0.bind (run row17503Orientation.signs 7 0x8230321032a882a5a3844381a251))).map Grid.toRows)
private def box17503_13_gram1109_run8 : Option (Grid 11) := box17503_13_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1109_run8_eq : (box17503_13_gram1109_run0.bind (run row17503Orientation.signs 7 0x8230321032a882a5a3844381a251)) = box17503_13_gram1109_run8 := by decide +kernel

private theorem box17503_13_gram1109_run : box17503_13_gram1105_right.bind (run row17503Orientation.signs 15 0x8230321032a882a5a3844381a25121a0a210519884a1a381a08184318031) = box17503_13_gram1109_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8230321032a882a5a3844381a25121a0a210519884a1a381a08184318031 box17503_13_gram1109_run0_eq (box17503_13_gram1109_run8_eq)

def box17503_13_gram1109 : Tree 11 := .close 15 0x8230321032a882a5a3844381a25121a0a210519884a1a381a08184318031
private theorem box17503_13_gram1109_checked : box17503_13_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1105_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1109_run (by decide +kernel)

def box17503_13_gram1105 : Tree 11 := .split 10 0x7451a041403195a8954354a1438151a884a1a941 1 8 (188213684013902) box17503_13_gram1106 box17503_13_gram1109
private theorem box17503_13_gram1105_checked : box17503_13_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1104_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1105_run box17503_13_gram1105_left_eq box17503_13_gram1105_right_eq box17503_13_gram1106_checked box17503_13_gram1109_checked

private def box17503_13_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1104_right.bind (run row17503Orientation.signs 8 0x435154a164a961a995a853a8a94191a851a891a451a495a387a184a1a381a941))).map Grid.toRows)
private def box17503_13_gram1110_run0 : Option (Grid 11) := box17503_13_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1110_run0_eq : (box17503_13_gram1104_right.bind (run row17503Orientation.signs 8 0x435154a164a961a995a853a8a94191a851a891a451a495a387a184a1a381a941)) = box17503_13_gram1110_run0 := by decide +kernel

private def box17503_13_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1110_run0.bind (run row17503Orientation.signs 8 0x435154a164a961a995a853a8a94191a8))).map Grid.toRows)
private def box17503_13_gram1110_run8 : Option (Grid 11) := box17503_13_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1110_run8_eq : (box17503_13_gram1110_run0.bind (run row17503Orientation.signs 8 0x435154a164a961a995a853a8a94191a8)) = box17503_13_gram1110_run8 := by decide +kernel

private theorem box17503_13_gram1110_run : box17503_13_gram1104_right.bind (run row17503Orientation.signs 16 0x435154a164a961a995a853a8a94191a851a891a451a495a387a184a1a381a941) = box17503_13_gram1110_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x435154a164a961a995a853a8a94191a851a891a451a495a387a184a1a381a941 box17503_13_gram1110_run0_eq (box17503_13_gram1110_run8_eq)

private def box17503_13_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1110_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1110_left : Option (Grid 11) := box17503_13_gram1110_leftRows.map Grid.ofRows
private theorem box17503_13_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1110_run8 0 0 1 8 (188213684013902) false = box17503_13_gram1110_left := by decide +kernel

private def box17503_13_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1110_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1110_right : Option (Grid 11) := box17503_13_gram1110_rightRows.map Grid.ofRows
private theorem box17503_13_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1110_run8 0 0 1 8 (188213684013902) true = box17503_13_gram1110_right := by decide +kernel

private def box17503_13_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1110_left.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a85198718384a140a1a3814381a081a04180314031))).map Grid.toRows)
private def box17503_13_gram1111_run0 : Option (Grid 11) := box17503_13_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1111_run0_eq : (box17503_13_gram1110_left.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a85198718384a140a1a3814381a081a04180314031)) = box17503_13_gram1111_run0 := by decide +kernel

private def box17503_13_gram1111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1111_run0.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a851987183))).map Grid.toRows)
private def box17503_13_gram1111_run8 : Option (Grid 11) := box17503_13_gram1111_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1111_run8_eq : (box17503_13_gram1111_run0.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a851987183)) = box17503_13_gram1111_run8 := by decide +kernel

private def box17503_13_gram1111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1111_run8.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a1))).map Grid.toRows)
private def box17503_13_gram1111_run16 : Option (Grid 11) := box17503_13_gram1111_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1111_run16_eq : (box17503_13_gram1111_run8.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a1)) = box17503_13_gram1111_run16 := by decide +kernel

private def box17503_13_gram1111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1111_run16.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a25172513251403165215021))).map Grid.toRows)
private def box17503_13_gram1111_run24 : Option (Grid 11) := box17503_13_gram1111_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1111_run24_eq : (box17503_13_gram1111_run16.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a271726163514351a25172513251403165215021)) = box17503_13_gram1111_run24 := by decide +kernel

private def box17503_13_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1111_run24.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a2717261))).map Grid.toRows)
private def box17503_13_gram1111_run32 : Option (Grid 11) := box17503_13_gram1111_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1111_run32_eq : (box17503_13_gram1111_run24.bind (run row17503Orientation.signs 8 0x8064865454a386736453a372637260526571a2717261)) = box17503_13_gram1111_run32 := by decide +kernel

private def box17503_13_gram1111_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1111_run32.bind (run row17503Orientation.signs 3 0x8064865454a3))).map Grid.toRows)
private def box17503_13_gram1111_run40 : Option (Grid 11) := box17503_13_gram1111_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1111_run40_eq : (box17503_13_gram1111_run32.bind (run row17503Orientation.signs 3 0x8064865454a3)) = box17503_13_gram1111_run40 := by decide +kernel

private theorem box17503_13_gram1111_run : box17503_13_gram1110_left.bind (run row17503Orientation.signs 43 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a85198718384a140a1a3814381a081a04180314031) = box17503_13_gram1111_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a85198718384a140a1a3814381a081a04180314031 box17503_13_gram1111_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a851987183 box17503_13_gram1111_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a1 box17503_13_gram1111_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8064865454a386736453a372637260526571a271726163514351a25172513251403165215021 box17503_13_gram1111_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x8064865454a386736453a372637260526571a2717261 box17503_13_gram1111_run32_eq (box17503_13_gram1111_run40_eq)))))

def box17503_13_gram1111 : Tree 11 := .close 43 0x8064865454a386736453a372637260526571a271726163514351a251725132514031652150212130321032a882a56194504375a154a14351a251403121a0a21053a85198718384a140a1a3814381a081a04180314031
private theorem box17503_13_gram1111_checked : box17503_13_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1110_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1111_run (by decide +kernel)

private def box17503_13_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1110_right.bind (run row17503Orientation.signs 3 0xa18484a18431))).map Grid.toRows)
private def box17503_13_gram1112_run0 : Option (Grid 11) := box17503_13_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1112_run0_eq : (box17503_13_gram1110_right.bind (run row17503Orientation.signs 3 0xa18484a18431)) = box17503_13_gram1112_run0 := by decide +kernel

private theorem box17503_13_gram1112_run : box17503_13_gram1110_right.bind (run row17503Orientation.signs 3 0xa18484a18431) = box17503_13_gram1112_run0 :=
  box17503_13_gram1112_run0_eq

def box17503_13_gram1112 : Tree 11 := .close 3 0xa18484a18431
private theorem box17503_13_gram1112_checked : box17503_13_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1110_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1112_run (by decide +kernel)

def box17503_13_gram1110 : Tree 11 := .split 16 0x435154a164a961a995a853a8a94191a851a891a451a495a387a184a1a381a941 1 8 (188213684013902) box17503_13_gram1111 box17503_13_gram1112
private theorem box17503_13_gram1110_checked : box17503_13_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1104_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1110_run box17503_13_gram1110_left_eq box17503_13_gram1110_right_eq box17503_13_gram1111_checked box17503_13_gram1112_checked

def box17503_13_gram1104 : Tree 11 := .split 7 0x938175a853a891a8a28587a1a381 1 10 (113591201807175) box17503_13_gram1105 box17503_13_gram1110
theorem box17503_13_gram1104_checked : box17503_13_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1103_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1104_run box17503_13_gram1104_left_eq box17503_13_gram1104_right_eq box17503_13_gram1105_checked box17503_13_gram1110_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

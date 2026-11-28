module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1483_left.bind (run row17503Orientation.signs 5 0x75a154a1903175a851a8))).map Grid.toRows)
private def box17503_14_gram1484_run0 : Option (Grid 11) := box17503_14_gram1484_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1484_run0_eq : (box17503_14_gram1483_left.bind (run row17503Orientation.signs 5 0x75a154a1903175a851a8)) = box17503_14_gram1484_run0 := by decide +kernel

private theorem box17503_14_gram1484_run : box17503_14_gram1483_left.bind (run row17503Orientation.signs 5 0x75a154a1903175a851a8) = box17503_14_gram1484_run0 :=
  box17503_14_gram1484_run0_eq

private def box17503_14_gram1484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1484_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1484_left : Option (Grid 11) := box17503_14_gram1484_leftRows.map Grid.ofRows
private theorem box17503_14_gram1484_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1484_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1484_left := by decide +kernel

private def box17503_14_gram1484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1484_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1484_right : Option (Grid 11) := box17503_14_gram1484_rightRows.map Grid.ofRows
private theorem box17503_14_gram1484_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1484_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1484_right := by decide +kernel

private def box17503_14_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1484_left.bind (run row17503Orientation.signs 5 0x7451a03151a8a3818031))).map Grid.toRows)
private def box17503_14_gram1485_run0 : Option (Grid 11) := box17503_14_gram1485_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1485_run0_eq : (box17503_14_gram1484_left.bind (run row17503Orientation.signs 5 0x7451a03151a8a3818031)) = box17503_14_gram1485_run0 := by decide +kernel

private theorem box17503_14_gram1485_run : box17503_14_gram1484_left.bind (run row17503Orientation.signs 5 0x7451a03151a8a3818031) = box17503_14_gram1485_run0 :=
  box17503_14_gram1485_run0_eq

private def box17503_14_gram1485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1485_run0 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1485_left : Option (Grid 11) := box17503_14_gram1485_leftRows.map Grid.ofRows
private theorem box17503_14_gram1485_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1485_run0 0 0 1 10 (108203419743134) false = box17503_14_gram1485_left := by decide +kernel

private def box17503_14_gram1485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1485_run0 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1485_right : Option (Grid 11) := box17503_14_gram1485_rightRows.map Grid.ofRows
private theorem box17503_14_gram1485_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1485_run0 0 0 1 10 (108203419743134) true = box17503_14_gram1485_right := by decide +kernel

private def box17503_14_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1485_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25121a051a874a1a081a251))).map Grid.toRows)
private def box17503_14_gram1486_run0 : Option (Grid 11) := box17503_14_gram1486_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1486_run0_eq : (box17503_14_gram1485_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25121a051a874a1a081a251)) = box17503_14_gram1486_run0 := by decide +kernel

private def box17503_14_gram1486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1486_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_14_gram1486_run8 : Option (Grid 11) := box17503_14_gram1486_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1486_run8_eq : (box17503_14_gram1486_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_14_gram1486_run8 := by decide +kernel

private theorem box17503_14_gram1486_run : box17503_14_gram1485_left.bind (run row17503Orientation.signs 11 0xa25121a0a25121a075a1a25121a051a874a1a081a251) = box17503_14_gram1486_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a075a1a25121a051a874a1a081a251 box17503_14_gram1486_run0_eq (box17503_14_gram1486_run8_eq)

private def box17503_14_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1486_run8 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1486_left : Option (Grid 11) := box17503_14_gram1486_leftRows.map Grid.ofRows
private theorem box17503_14_gram1486_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1486_run8 0 0 8 10 (-95875114386182) false = box17503_14_gram1486_left := by decide +kernel

private def box17503_14_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1486_run8 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1486_right : Option (Grid 11) := box17503_14_gram1486_rightRows.map Grid.ofRows
private theorem box17503_14_gram1486_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1486_run8 0 0 8 10 (-95875114386182) true = box17503_14_gram1486_right := by decide +kernel

private def box17503_14_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1486_left.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1487_run0 : Option (Grid 11) := box17503_14_gram1487_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1487_run0_eq : (box17503_14_gram1486_left.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a8918484a1a381a081a25121a0)) = box17503_14_gram1487_run0 := by decide +kernel

private def box17503_14_gram1487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1487_run0.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a8))).map Grid.toRows)
private def box17503_14_gram1487_run8 : Option (Grid 11) := box17503_14_gram1487_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1487_run8_eq : (box17503_14_gram1487_run0.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a8)) = box17503_14_gram1487_run8 := by decide +kernel

private def box17503_14_gram1487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1487_run8.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a1))).map Grid.toRows)
private def box17503_14_gram1487_run16 : Option (Grid 11) := box17503_14_gram1487_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1487_run16_eq : (box17503_14_gram1487_run8.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a1)) = box17503_14_gram1487_run16 := by decide +kernel

private def box17503_14_gram1487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1487_run16.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a2517251))).map Grid.toRows)
private def box17503_14_gram1487_run24 : Option (Grid 11) := box17503_14_gram1487_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1487_run24_eq : (box17503_14_gram1487_run16.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a2517251)) = box17503_14_gram1487_run24 := by decide +kernel

private def box17503_14_gram1487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1487_run24.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a25172512130612032104276637272513251))).map Grid.toRows)
private def box17503_14_gram1487_run32 : Option (Grid 11) := box17503_14_gram1487_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1487_run32_eq : (box17503_14_gram1487_run24.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a25172512130612032104276637272513251)) = box17503_14_gram1487_run32 := by decide +kernel

private def box17503_14_gram1487_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1487_run32.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251))).map Grid.toRows)
private def box17503_14_gram1487_run40 : Option (Grid 11) := box17503_14_gram1487_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1487_run40_eq : (box17503_14_gram1487_run32.bind (run row17503Orientation.signs 8 0x3210217661943254643242a14381a251)) = box17503_14_gram1487_run40 := by decide +kernel

private theorem box17503_14_gram1487_run : box17503_14_gram1486_left.bind (run row17503Orientation.signs 48 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a8918484a1a381a081a25121a0) = box17503_14_gram1487_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a8918484a1a381a081a25121a0 box17503_14_gram1487_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a8 box17503_14_gram1487_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a1 box17503_14_gram1487_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a2517251 box17503_14_gram1487_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x3210217661943254643242a14381a25172512130612032104276637272513251 box17503_14_gram1487_run32_eq (box17503_14_gram1487_run40_eq)))))

def box17503_14_gram1487 : Tree 11 := .close 48 0x3210217661943254643242a14381a251725121306120321042766372725132512130321064977296976292a1a251725142513251213032107296927697a175a154a192a1a25172513251a94121a053a891a851a8918484a1a381a081a25121a0
private theorem box17503_14_gram1487_checked : box17503_14_gram1487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1486_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1487_run (by decide +kernel)

private def box17503_14_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1486_right.bind (run row17503Orientation.signs 8 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1488_run0 : Option (Grid 11) := box17503_14_gram1488_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1488_run0_eq : (box17503_14_gram1486_right.bind (run row17503Orientation.signs 8 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0)) = box17503_14_gram1488_run0 := by decide +kernel

private def box17503_14_gram1488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1488_run0.bind (run row17503Orientation.signs 8 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a8))).map Grid.toRows)
private def box17503_14_gram1488_run8 : Option (Grid 11) := box17503_14_gram1488_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1488_run8_eq : (box17503_14_gram1488_run0.bind (run row17503Orientation.signs 8 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a8)) = box17503_14_gram1488_run8 := by decide +kernel

private def box17503_14_gram1488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1488_run8.bind (run row17503Orientation.signs 8 0x532121305120321032a921a993a821a772969276))).map Grid.toRows)
private def box17503_14_gram1488_run16 : Option (Grid 11) := box17503_14_gram1488_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1488_run16_eq : (box17503_14_gram1488_run8.bind (run row17503Orientation.signs 8 0x532121305120321032a921a993a821a772969276)) = box17503_14_gram1488_run16 := by decide +kernel

private def box17503_14_gram1488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1488_run16.bind (run row17503Orientation.signs 2 0x53212130))).map Grid.toRows)
private def box17503_14_gram1488_run24 : Option (Grid 11) := box17503_14_gram1488_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1488_run24_eq : (box17503_14_gram1488_run16.bind (run row17503Orientation.signs 2 0x53212130)) = box17503_14_gram1488_run24 := by decide +kernel

private theorem box17503_14_gram1488_run : box17503_14_gram1486_right.bind (run row17503Orientation.signs 26 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0) = box17503_14_gram1488_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0 box17503_14_gram1488_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a8 box17503_14_gram1488_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x532121305120321032a921a993a821a772969276 box17503_14_gram1488_run16_eq (box17503_14_gram1488_run24_eq)))

def box17503_14_gram1488 : Tree 11 := .close 26 0x532121305120321032a921a993a821a77296927697a192a1a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0
private theorem box17503_14_gram1488_checked : box17503_14_gram1488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1486_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1488_run (by decide +kernel)

def box17503_14_gram1486 : Tree 11 := .split 11 0xa25121a0a25121a075a1a25121a051a874a1a081a251 8 10 (-95875114386182) box17503_14_gram1487 box17503_14_gram1488
private theorem box17503_14_gram1486_checked : box17503_14_gram1486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1485_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1486_run box17503_14_gram1486_left_eq box17503_14_gram1486_right_eq box17503_14_gram1487_checked box17503_14_gram1488_checked

private def box17503_14_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1485_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25151a891a474a190a1a081a941))).map Grid.toRows)
private def box17503_14_gram1489_run0 : Option (Grid 11) := box17503_14_gram1489_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1489_run0_eq : (box17503_14_gram1485_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25151a891a474a190a1a081a941)) = box17503_14_gram1489_run0 := by decide +kernel

private def box17503_14_gram1489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1489_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_14_gram1489_run8 : Option (Grid 11) := box17503_14_gram1489_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1489_run8_eq : (box17503_14_gram1489_run0.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_14_gram1489_run8 := by decide +kernel

private theorem box17503_14_gram1489_run : box17503_14_gram1485_right.bind (run row17503Orientation.signs 11 0xa25121a0a25121a0a25151a891a474a190a1a081a941) = box17503_14_gram1489_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25151a891a474a190a1a081a941 box17503_14_gram1489_run0_eq (box17503_14_gram1489_run8_eq)

private def box17503_14_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1489_run8 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1489_left : Option (Grid 11) := box17503_14_gram1489_leftRows.map Grid.ofRows
private theorem box17503_14_gram1489_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1489_run8 0 0 8 10 (-95875114386182) false = box17503_14_gram1489_left := by decide +kernel

private def box17503_14_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1489_run8 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1489_right : Option (Grid 11) := box17503_14_gram1489_rightRows.map Grid.ofRows
private theorem box17503_14_gram1489_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1489_run8 0 0 8 10 (-95875114386182) true = box17503_14_gram1489_right := by decide +kernel

private def box17503_14_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1489_left.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a891a851a884a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1490_run0 : Option (Grid 11) := box17503_14_gram1490_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run0_eq : (box17503_14_gram1489_left.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a891a851a884a140a1a381a081a25121a0)) = box17503_14_gram1490_run0 := by decide +kernel

private def box17503_14_gram1490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1490_run0.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a8))).map Grid.toRows)
private def box17503_14_gram1490_run8 : Option (Grid 11) := box17503_14_gram1490_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run8_eq : (box17503_14_gram1490_run0.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a8)) = box17503_14_gram1490_run8 := by decide +kernel

private def box17503_14_gram1490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1490_run8.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a25172514251325150212130321032512130321095435043))).map Grid.toRows)
private def box17503_14_gram1490_run16 : Option (Grid 11) := box17503_14_gram1490_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run16_eq : (box17503_14_gram1490_run8.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a25172514251325150212130321032512130321095435043)) = box17503_14_gram1490_run16 := by decide +kernel

private def box17503_14_gram1490_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1490_run16.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a251725142513251))).map Grid.toRows)
private def box17503_14_gram1490_run24 : Option (Grid 11) := box17503_14_gram1490_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run24_eq : (box17503_14_gram1490_run16.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a251725142513251)) = box17503_14_gram1490_run24 := by decide +kernel

private def box17503_14_gram1490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1490_run24.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a94182319180213032107296))).map Grid.toRows)
private def box17503_14_gram1490_run32 : Option (Grid 11) := box17503_14_gram1490_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run32_eq : (box17503_14_gram1490_run24.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a94182319180213032107296)) = box17503_14_gram1490_run32 := by decide +kernel

private def box17503_14_gram1490_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1490_run32.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a251))).map Grid.toRows)
private def box17503_14_gram1490_run40 : Option (Grid 11) := box17503_14_gram1490_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run40_eq : (box17503_14_gram1490_run32.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a251)) = box17503_14_gram1490_run40 := by decide +kernel

private def box17503_14_gram1490_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1490_run40.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a24121306120))).map Grid.toRows)
private def box17503_14_gram1490_run48 : Option (Grid 11) := box17503_14_gram1490_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run48_eq : (box17503_14_gram1490_run40.bind (run row17503Orientation.signs 8 0x217661949142643242a172513251a24121306120)) = box17503_14_gram1490_run48 := by decide +kernel

private def box17503_14_gram1490_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1490_run48.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_14_gram1490_run56 : Option (Grid 11) := box17503_14_gram1490_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1490_run56_eq : (box17503_14_gram1490_run48.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_14_gram1490_run56 := by decide +kernel

private theorem box17503_14_gram1490_run : box17503_14_gram1489_left.bind (run row17503Orientation.signs 58 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a891a851a884a140a1a381a081a25121a0) = box17503_14_gram1490_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a891a851a884a140a1a381a081a25121a0 box17503_14_gram1490_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a8 box17503_14_gram1490_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a25172514251325150212130321032512130321095435043 box17503_14_gram1490_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a251725142513251 box17503_14_gram1490_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a94182319180213032107296 box17503_14_gram1490_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a251 box17503_14_gram1490_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x217661949142643242a172513251a24121306120 box17503_14_gram1490_run48_eq (box17503_14_gram1490_run56_eq)))))))

def box17503_14_gram1490 : Tree 11 := .close 58 0x217661949142643242a172513251a2412130612032104276a28564536592637292a1a25172513251a9418231918021303210729697629052605292a1a2517251425132515021213032103251213032109543504375a154a1438190813251a94121a053a891a851a884a140a1a381a081a25121a0
private theorem box17503_14_gram1490_checked : box17503_14_gram1490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1489_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1490_run (by decide +kernel)

private def box17503_14_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1489_right.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a94121a053a891a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram1491_run0 : Option (Grid 11) := box17503_14_gram1491_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1491_run0_eq : (box17503_14_gram1489_right.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a94121a053a891a851a8918484a1a381a081)) = box17503_14_gram1491_run0 := by decide +kernel

private def box17503_14_gram1491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1491_run0.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a941))).map Grid.toRows)
private def box17503_14_gram1491_run8 : Option (Grid 11) := box17503_14_gram1491_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1491_run8_eq : (box17503_14_gram1491_run0.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a941)) = box17503_14_gram1491_run8 := by decide +kernel

private def box17503_14_gram1491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1491_run8.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130325121303210325121303210325121303210325121303251))).map Grid.toRows)
private def box17503_14_gram1491_run16 : Option (Grid 11) := box17503_14_gram1491_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1491_run16_eq : (box17503_14_gram1491_run8.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130325121303210325121303210325121303210325121303251)) = box17503_14_gram1491_run16 := by decide +kernel

private def box17503_14_gram1491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1491_run16.bind (run row17503Orientation.signs 8 0x325121303210325121303210325121303251213032103251))).map Grid.toRows)
private def box17503_14_gram1491_run24 : Option (Grid 11) := box17503_14_gram1491_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1491_run24_eq : (box17503_14_gram1491_run16.bind (run row17503Orientation.signs 8 0x325121303210325121303210325121303251213032103251)) = box17503_14_gram1491_run24 := by decide +kernel

private def box17503_14_gram1491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1491_run24.bind (run row17503Orientation.signs 4 0x3251213032103251))).map Grid.toRows)
private def box17503_14_gram1491_run32 : Option (Grid 11) := box17503_14_gram1491_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1491_run32_eq : (box17503_14_gram1491_run24.bind (run row17503Orientation.signs 4 0x3251213032103251)) = box17503_14_gram1491_run32 := by decide +kernel

private theorem box17503_14_gram1491_run : box17503_14_gram1489_right.bind (run row17503Orientation.signs 36 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a94121a053a891a851a8918484a1a381a081) = box17503_14_gram1491_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a94121a053a891a851a8918484a1a381a081 box17503_14_gram1491_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a941 box17503_14_gram1491_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x32512130321032512130321032512130325121303210325121303210325121303210325121303251 box17503_14_gram1491_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x325121303210325121303210325121303251213032103251 box17503_14_gram1491_run24_eq (box17503_14_gram1491_run32_eq))))

private def box17503_14_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1491_run32 0 0 1 8 (182698065279661) false).map Grid.toRows)
private def box17503_14_gram1491_left : Option (Grid 11) := box17503_14_gram1491_leftRows.map Grid.ofRows
private theorem box17503_14_gram1491_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1491_run32 0 0 1 8 (182698065279661) false = box17503_14_gram1491_left := by decide +kernel

private def box17503_14_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1491_run32 0 0 1 8 (182698065279661) true).map Grid.toRows)
private def box17503_14_gram1491_right : Option (Grid 11) := box17503_14_gram1491_rightRows.map Grid.ofRows
private theorem box17503_14_gram1491_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1491_run32 0 0 1 8 (182698065279661) true = box17503_14_gram1491_right := by decide +kernel

private def box17503_14_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1491_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a3a943a3814381a2517251))).map Grid.toRows)
private def box17503_14_gram1492_run0 : Option (Grid 11) := box17503_14_gram1492_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1492_run0_eq : (box17503_14_gram1491_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a3a943a3814381a2517251)) = box17503_14_gram1492_run0 := by decide +kernel

private def box17503_14_gram1492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1492_run0.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_14_gram1492_run8 : Option (Grid 11) := box17503_14_gram1492_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1492_run8_eq : (box17503_14_gram1492_run0.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_14_gram1492_run8 := by decide +kernel

private theorem box17503_14_gram1492_run : box17503_14_gram1491_left.bind (run row17503Orientation.signs 11 0x321032a921a993a8927697a3a943a3814381a2517251) = box17503_14_gram1492_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8927697a3a943a3814381a2517251 box17503_14_gram1492_run0_eq (box17503_14_gram1492_run8_eq)

def box17503_14_gram1492 : Tree 11 := .close 11 0x321032a921a993a8927697a3a943a3814381a2517251
private theorem box17503_14_gram1492_checked : box17503_14_gram1492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1491_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1492_run (by decide +kernel)

private def box17503_14_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1491_right.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a921a993a891a851a89276918497a3a94384a192a1a3814381a251725121303210))).map Grid.toRows)
private def box17503_14_gram1493_run0 : Option (Grid 11) := box17503_14_gram1493_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1493_run0_eq : (box17503_14_gram1491_right.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a921a993a891a851a89276918497a3a94384a192a1a3814381a251725121303210)) = box17503_14_gram1493_run0 := by decide +kernel

private def box17503_14_gram1493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1493_run0.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a921a993a891a851a89276918497a3a943))).map Grid.toRows)
private def box17503_14_gram1493_run8 : Option (Grid 11) := box17503_14_gram1493_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1493_run8_eq : (box17503_14_gram1493_run0.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a921a993a891a851a89276918497a3a943)) = box17503_14_gram1493_run8 := by decide +kernel

private def box17503_14_gram1493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1493_run8.bind (run row17503Orientation.signs 6 0xa291a251a9212130321032a9))).map Grid.toRows)
private def box17503_14_gram1493_run16 : Option (Grid 11) := box17503_14_gram1493_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1493_run16_eq : (box17503_14_gram1493_run8.bind (run row17503Orientation.signs 6 0xa291a251a9212130321032a9)) = box17503_14_gram1493_run16 := by decide +kernel

private theorem box17503_14_gram1493_run : box17503_14_gram1491_right.bind (run row17503Orientation.signs 22 0xa291a251a9212130321032a921a993a891a851a89276918497a3a94384a192a1a3814381a251725121303210) = box17503_14_gram1493_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa291a251a9212130321032a921a993a891a851a89276918497a3a94384a192a1a3814381a251725121303210 box17503_14_gram1493_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a251a9212130321032a921a993a891a851a89276918497a3a943 box17503_14_gram1493_run8_eq (box17503_14_gram1493_run16_eq))

def box17503_14_gram1493 : Tree 11 := .close 22 0xa291a251a9212130321032a921a993a891a851a89276918497a3a94384a192a1a3814381a251725121303210
private theorem box17503_14_gram1493_checked : box17503_14_gram1493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1491_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1493_run (by decide +kernel)

def box17503_14_gram1491 : Tree 11 := .split 36 0x3251213032103251213032103251213032512130321032512130321032512130321032512130325121303210325121a093a875a1a251a94121a053a891a851a8918484a1a381a081 1 8 (182698065279661) box17503_14_gram1492 box17503_14_gram1493
private theorem box17503_14_gram1491_checked : box17503_14_gram1491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1489_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1491_run box17503_14_gram1491_left_eq box17503_14_gram1491_right_eq box17503_14_gram1492_checked box17503_14_gram1493_checked

def box17503_14_gram1489 : Tree 11 := .split 11 0xa25121a0a25121a0a25151a891a474a190a1a081a941 8 10 (-95875114386182) box17503_14_gram1490 box17503_14_gram1491
private theorem box17503_14_gram1489_checked : box17503_14_gram1489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1485_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1489_run box17503_14_gram1489_left_eq box17503_14_gram1489_right_eq box17503_14_gram1490_checked box17503_14_gram1491_checked

def box17503_14_gram1485 : Tree 11 := .split 5 0x7451a03151a8a3818031 1 10 (108203419743134) box17503_14_gram1486 box17503_14_gram1489
private theorem box17503_14_gram1485_checked : box17503_14_gram1485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1484_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1485_run box17503_14_gram1485_left_eq box17503_14_gram1485_right_eq box17503_14_gram1486_checked box17503_14_gram1489_checked

private def box17503_14_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1484_right.bind (run row17503Orientation.signs 8 0x51987451403195a85198954393814381a94153a891a884a1a381a08184318031))).map Grid.toRows)
private def box17503_14_gram1494_run0 : Option (Grid 11) := box17503_14_gram1494_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1494_run0_eq : (box17503_14_gram1484_right.bind (run row17503Orientation.signs 8 0x51987451403195a85198954393814381a94153a891a884a1a381a08184318031)) = box17503_14_gram1494_run0 := by decide +kernel

private def box17503_14_gram1494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1494_run0.bind (run row17503Orientation.signs 8 0x51987451403195a85198954393814381))).map Grid.toRows)
private def box17503_14_gram1494_run8 : Option (Grid 11) := box17503_14_gram1494_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1494_run8_eq : (box17503_14_gram1494_run0.bind (run row17503Orientation.signs 8 0x51987451403195a85198954393814381)) = box17503_14_gram1494_run8 := by decide +kernel

private theorem box17503_14_gram1494_run : box17503_14_gram1484_right.bind (run row17503Orientation.signs 16 0x51987451403195a85198954393814381a94153a891a884a1a381a08184318031) = box17503_14_gram1494_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x51987451403195a85198954393814381a94153a891a884a1a381a08184318031 box17503_14_gram1494_run0_eq (box17503_14_gram1494_run8_eq)

private def box17503_14_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1494_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1494_left : Option (Grid 11) := box17503_14_gram1494_leftRows.map Grid.ofRows
private theorem box17503_14_gram1494_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1494_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1494_left := by decide +kernel

private def box17503_14_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1494_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1494_right : Option (Grid 11) := box17503_14_gram1494_rightRows.map Grid.ofRows
private theorem box17503_14_gram1494_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1494_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1494_right := by decide +kernel

private def box17503_14_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1494_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251215051a850a874a1a041))).map Grid.toRows)
private def box17503_14_gram1495_run0 : Option (Grid 11) := box17503_14_gram1495_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1495_run0_eq : (box17503_14_gram1494_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251215051a850a874a1a041)) = box17503_14_gram1495_run0 := by decide +kernel

private def box17503_14_gram1495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1495_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram1495_run8 : Option (Grid 11) := box17503_14_gram1495_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1495_run8_eq : (box17503_14_gram1495_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_14_gram1495_run8 := by decide +kernel

private theorem box17503_14_gram1495_run : box17503_14_gram1494_left.bind (run row17503Orientation.signs 12 0xa25121a0a25121a0a25121a0a251215051a850a874a1a041) = box17503_14_gram1495_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a0a251215051a850a874a1a041 box17503_14_gram1495_run0_eq (box17503_14_gram1495_run8_eq)

private def box17503_14_gram1495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1495_run8 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1495_left : Option (Grid 11) := box17503_14_gram1495_leftRows.map Grid.ofRows
private theorem box17503_14_gram1495_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1495_run8 0 0 8 10 (-95875114386182) false = box17503_14_gram1495_left := by decide +kernel

private def box17503_14_gram1495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1495_run8 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1495_right : Option (Grid 11) := box17503_14_gram1495_rightRows.map Grid.ofRows
private theorem box17503_14_gram1495_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1495_run8 0 0 8 10 (-95875114386182) true = box17503_14_gram1495_right := by decide +kernel

private def box17503_14_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1495_left.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251a94121a053a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1496_run0 : Option (Grid 11) := box17503_14_gram1496_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1496_run0_eq : (box17503_14_gram1495_left.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251a94121a053a891a851a884a1a381a081)) = box17503_14_gram1496_run0 := by decide +kernel

private def box17503_14_gram1496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1496_run0.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251))).map Grid.toRows)
private def box17503_14_gram1496_run8 : Option (Grid 11) := box17503_14_gram1496_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1496_run8_eq : (box17503_14_gram1496_run0.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251)) = box17503_14_gram1496_run8 := by decide +kernel

private def box17503_14_gram1496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1496_run8.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a251425132518231213032103251213032103251))).map Grid.toRows)
private def box17503_14_gram1496_run16 : Option (Grid 11) := box17503_14_gram1496_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1496_run16_eq : (box17503_14_gram1496_run8.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a251425132518231213032103251213032103251)) = box17503_14_gram1496_run16 := by decide +kernel

private def box17503_14_gram1496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1496_run16.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a2514251))).map Grid.toRows)
private def box17503_14_gram1496_run24 : Option (Grid 11) := box17503_14_gram1496_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1496_run24_eq : (box17503_14_gram1496_run16.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a2514251)) = box17503_14_gram1496_run24 := by decide +kernel

private def box17503_14_gram1496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1496_run24.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a321))).map Grid.toRows)
private def box17503_14_gram1496_run32 : Option (Grid 11) := box17503_14_gram1496_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1496_run32_eq : (box17503_14_gram1496_run24.bind (run row17503Orientation.signs 8 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a321)) = box17503_14_gram1496_run32 := by decide +kernel

private def box17503_14_gram1496_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1496_run32.bind (run row17503Orientation.signs 8 0x217661946482645272a142a1823021303210))).map Grid.toRows)
private def box17503_14_gram1496_run40 : Option (Grid 11) := box17503_14_gram1496_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1496_run40_eq : (box17503_14_gram1496_run32.bind (run row17503Orientation.signs 8 0x217661946482645272a142a1823021303210)) = box17503_14_gram1496_run40 := by decide +kernel

private def box17503_14_gram1496_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1496_run40.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_14_gram1496_run48 : Option (Grid 11) := box17503_14_gram1496_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1496_run48_eq : (box17503_14_gram1496_run40.bind (run row17503Orientation.signs 1 0x2176)) = box17503_14_gram1496_run48 := by decide +kernel

private theorem box17503_14_gram1496_run : box17503_14_gram1495_left.bind (run row17503Orientation.signs 49 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251a94121a053a891a851a884a1a381a081) = box17503_14_gram1496_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251a94121a053a891a851a884a1a381a081 box17503_14_gram1496_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251 box17503_14_gram1496_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a251425132518231213032103251213032103251 box17503_14_gram1496_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a2514251 box17503_14_gram1496_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a321 box17503_14_gram1496_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x217661946482645272a142a1823021303210 box17503_14_gram1496_run40_eq (box17503_14_gram1496_run48_eq))))))

def box17503_14_gram1496 : Tree 11 := .close 49 0x217661946482645272a142a182302130321082a932a8a2858692659292a18231a3212130321082a982a5a28592a1a25142513251823121303210325121303210325121a0a251a041403121a054a14381a251a94121a053a891a851a884a1a381a081
private theorem box17503_14_gram1496_checked : box17503_14_gram1496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1495_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1496_run (by decide +kernel)

private def box17503_14_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1495_right.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a891a851a890a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1497_run0 : Option (Grid 11) := box17503_14_gram1497_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run0_eq : (box17503_14_gram1495_right.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a891a851a890a884a1a381a081a25121a0)) = box17503_14_gram1497_run0 := by decide +kernel

private def box17503_14_gram1497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a8))).map Grid.toRows)
private def box17503_14_gram1497_run8 : Option (Grid 11) := box17503_14_gram1497_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run8_eq : (box17503_14_gram1497_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a8)) = box17503_14_gram1497_run8 := by decide +kernel

private def box17503_14_gram1497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a0))).map Grid.toRows)
private def box17503_14_gram1497_run16 : Option (Grid 11) := box17503_14_gram1497_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run16_eq : (box17503_14_gram1497_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a0)) = box17503_14_gram1497_run16 := by decide +kernel

private def box17503_14_gram1497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130))).map Grid.toRows)
private def box17503_14_gram1497_run24 : Option (Grid 11) := box17503_14_gram1497_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run24_eq : (box17503_14_gram1497_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130)) = box17503_14_gram1497_run24 := by decide +kernel

private def box17503_14_gram1497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a28532518231213032107296))).map Grid.toRows)
private def box17503_14_gram1497_run32 : Option (Grid 11) := box17503_14_gram1497_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run32_eq : (box17503_14_gram1497_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a28532518231213032107296)) = box17503_14_gram1497_run32 := by decide +kernel

private def box17503_14_gram1497_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run32.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a32150212130))).map Grid.toRows)
private def box17503_14_gram1497_run40 : Option (Grid 11) := box17503_14_gram1497_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run40_eq : (box17503_14_gram1497_run32.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a32150212130)) = box17503_14_gram1497_run40 := by decide +kernel

private def box17503_14_gram1497_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run40.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592))).map Grid.toRows)
private def box17503_14_gram1497_run48 : Option (Grid 11) := box17503_14_gram1497_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run48_eq : (box17503_14_gram1497_run40.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592)) = box17503_14_gram1497_run48 := by decide +kernel

private def box17503_14_gram1497_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run48.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a1725132518231))).map Grid.toRows)
private def box17503_14_gram1497_run56 : Option (Grid 11) := box17503_14_gram1497_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run56_eq : (box17503_14_gram1497_run48.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a1725132518231)) = box17503_14_gram1497_run56 := by decide +kernel

private def box17503_14_gram1497_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run56.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a2858294429392439043))).map Grid.toRows)
private def box17503_14_gram1497_run64 : Option (Grid 11) := box17503_14_gram1497_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run64_eq : (box17503_14_gram1497_run56.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130321032a84276a2858294429392439043)) = box17503_14_gram1497_run64 := by decide +kernel

private def box17503_14_gram1497_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run64.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130))).map Grid.toRows)
private def box17503_14_gram1497_run72 : Option (Grid 11) := box17503_14_gram1497_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run72_eq : (box17503_14_gram1497_run64.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251a941a2413280918082302130)) = box17503_14_gram1497_run72 := by decide +kernel

private def box17503_14_gram1497_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1497_run72.bind (run row17503Orientation.signs 3 0x9642643292a1))).map Grid.toRows)
private def box17503_14_gram1497_run80 : Option (Grid 11) := box17503_14_gram1497_run80Rows.map Grid.ofRows
private theorem box17503_14_gram1497_run80_eq : (box17503_14_gram1497_run72.bind (run row17503Orientation.signs 3 0x9642643292a1)) = box17503_14_gram1497_run80 := by decide +kernel

private theorem box17503_14_gram1497_run : box17503_14_gram1495_right.bind (run row17503Orientation.signs 83 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a891a851a890a884a1a381a081a25121a0) = box17503_14_gram1497_run80 :=
  run_from_eq row17503Orientation.signs 8 75 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a891a851a890a884a1a381a081a25121a0 box17503_14_gram1497_run0_eq (run_from_eq row17503Orientation.signs 8 67 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a8 box17503_14_gram1497_run8_eq (run_from_eq row17503Orientation.signs 8 59 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a0 box17503_14_gram1497_run16_eq (run_from_eq row17503Orientation.signs 8 51 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130 box17503_14_gram1497_run24_eq (run_from_eq row17503Orientation.signs 8 43 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a28532518231213032107296 box17503_14_gram1497_run32_eq (run_from_eq row17503Orientation.signs 8 35 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a32150212130 box17503_14_gram1497_run40_eq (run_from_eq row17503Orientation.signs 8 27 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592 box17503_14_gram1497_run48_eq (run_from_eq row17503Orientation.signs 8 19 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a1725132518231 box17503_14_gram1497_run56_eq (run_from_eq row17503Orientation.signs 8 11 0x9642643292a142a1a251a941a2413280918082302130321032a84276a2858294429392439043 box17503_14_gram1497_run64_eq (run_from_eq row17503Orientation.signs 8 3 0x9642643292a142a1a251a941a2413280918082302130 box17503_14_gram1497_run72_eq (box17503_14_gram1497_run80_eq))))))))))

def box17503_14_gram1497 : Tree 11 := .close 83 0x9642643292a142a1a251a941a2413280918082302130321032a84276a285829442939243904363726452905292a142a17251325182312130321093a8729682a5a28542936592976292a1a25132518231a3215021213032104276a2853251823121303210729692a1a251725132512130321032512130321032514031213032104351325121a064a993a875a154a1a251a94121a053a891a851a890a884a1a381a081a25121a0
private theorem box17503_14_gram1497_checked : box17503_14_gram1497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1495_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1497_run (by decide +kernel)

def box17503_14_gram1495 : Tree 11 := .split 12 0xa25121a0a25121a0a25121a0a251215051a850a874a1a041 8 10 (-95875114386182) box17503_14_gram1496 box17503_14_gram1497
private theorem box17503_14_gram1495_checked : box17503_14_gram1495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1494_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1495_run box17503_14_gram1495_left_eq box17503_14_gram1495_right_eq box17503_14_gram1496_checked box17503_14_gram1497_checked

private def box17503_14_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1494_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251a04140315198438191a891a487a184a174a1a081))).map Grid.toRows)
private def box17503_14_gram1498_run0 : Option (Grid 11) := box17503_14_gram1498_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1498_run0_eq : (box17503_14_gram1494_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251a04140315198438191a891a487a184a174a1a081)) = box17503_14_gram1498_run0 := by decide +kernel

private def box17503_14_gram1498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1498_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251a0414031))).map Grid.toRows)
private def box17503_14_gram1498_run8 : Option (Grid 11) := box17503_14_gram1498_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1498_run8_eq : (box17503_14_gram1498_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a251a0414031)) = box17503_14_gram1498_run8 := by decide +kernel

private def box17503_14_gram1498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1498_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram1498_run16 : Option (Grid 11) := box17503_14_gram1498_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1498_run16_eq : (box17503_14_gram1498_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram1498_run16 := by decide +kernel

private theorem box17503_14_gram1498_run : box17503_14_gram1494_right.bind (run row17503Orientation.signs 17 0xa25121a0a25121a0a25121a0a251a04140315198438191a891a487a184a174a1a081) = box17503_14_gram1498_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a25121a0a251a04140315198438191a891a487a184a174a1a081 box17503_14_gram1498_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25121a0a251a0414031 box17503_14_gram1498_run8_eq (box17503_14_gram1498_run16_eq))

private def box17503_14_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1498_run16 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1498_left : Option (Grid 11) := box17503_14_gram1498_leftRows.map Grid.ofRows
private theorem box17503_14_gram1498_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1498_run16 0 0 8 10 (-95875114386182) false = box17503_14_gram1498_left := by decide +kernel

private def box17503_14_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1498_run16 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1498_right : Option (Grid 11) := box17503_14_gram1498_rightRows.map Grid.ofRows
private theorem box17503_14_gram1498_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1498_run16 0 0 8 10 (-95875114386182) true = box17503_14_gram1498_right := by decide +kernel

private def box17503_14_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1498_left.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a850a886a787a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1499_run0 : Option (Grid 11) := box17503_14_gram1499_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run0_eq : (box17503_14_gram1498_left.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a850a886a787a184a1a381a081a25121a0)) = box17503_14_gram1499_run0 := by decide +kernel

private def box17503_14_gram1499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1499_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1499_run8 : Option (Grid 11) := box17503_14_gram1499_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run8_eq : (box17503_14_gram1499_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a8)) = box17503_14_gram1499_run8 := by decide +kernel

private def box17503_14_gram1499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1499_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1))).map Grid.toRows)
private def box17503_14_gram1499_run16 : Option (Grid 11) := box17503_14_gram1499_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run16_eq : (box17503_14_gram1499_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1)) = box17503_14_gram1499_run16 := by decide +kernel

private def box17503_14_gram1499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1499_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194))).map Grid.toRows)
private def box17503_14_gram1499_run24 : Option (Grid 11) := box17503_14_gram1499_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run24_eq : (box17503_14_gram1499_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194)) = box17503_14_gram1499_run24 := by decide +kernel

private def box17503_14_gram1499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1499_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a2856052))).map Grid.toRows)
private def box17503_14_gram1499_run32 : Option (Grid 11) := box17503_14_gram1499_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run32_eq : (box17503_14_gram1499_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a2856052)) = box17503_14_gram1499_run32 := by decide +kernel

private def box17503_14_gram1499_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1499_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521))).map Grid.toRows)
private def box17503_14_gram1499_run40 : Option (Grid 11) := box17503_14_gram1499_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run40_eq : (box17503_14_gram1499_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521)) = box17503_14_gram1499_run40 := by decide +kernel

private def box17503_14_gram1499_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1499_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a28586926482))).map Grid.toRows)
private def box17503_14_gram1499_run48 : Option (Grid 11) := box17503_14_gram1499_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run48_eq : (box17503_14_gram1499_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a27172612130321032a864a7429682a5a685a28586926482)) = box17503_14_gram1499_run48 := by decide +kernel

private def box17503_14_gram1499_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1499_run48.bind (run row17503Orientation.signs 7 0x964292a142a1a271726121303210))).map Grid.toRows)
private def box17503_14_gram1499_run56 : Option (Grid 11) := box17503_14_gram1499_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1499_run56_eq : (box17503_14_gram1499_run48.bind (run row17503Orientation.signs 7 0x964292a142a1a271726121303210)) = box17503_14_gram1499_run56 := by decide +kernel

private theorem box17503_14_gram1499_run : box17503_14_gram1498_left.bind (run row17503Orientation.signs 63 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a850a886a787a184a1a381a081a25121a0) = box17503_14_gram1499_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a850a886a787a184a1a381a081a25121a0 box17503_14_gram1499_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a8 box17503_14_gram1499_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1 box17503_14_gram1499_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194 box17503_14_gram1499_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a2856052 box17503_14_gram1499_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521 box17503_14_gram1499_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x964292a142a1a27172612130321032a864a7429682a5a685a28586926482 box17503_14_gram1499_run48_eq (box17503_14_gram1499_run56_eq)))))))

def box17503_14_gram1499 : Tree 11 := .close 63 0x964292a142a1a27172612130321032a864a7429682a5a685a2858692648292a142a1a27172616451a25182316521a32121306120321072964296a285605292a13251823121303210659882956194325121a064a995a832a882a554a192a1a2514251a94121a0a21053a891a851a850a886a787a184a1a381a081a25121a0
private theorem box17503_14_gram1499_checked : box17503_14_gram1499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1498_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1499_run (by decide +kernel)

private def box17503_14_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1498_right.bind (run row17503Orientation.signs 8 0xa285829595a854a192a1a251a94191a851a8))).map Grid.toRows)
private def box17503_14_gram1500_run0 : Option (Grid 11) := box17503_14_gram1500_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1500_run0_eq : (box17503_14_gram1498_right.bind (run row17503Orientation.signs 8 0xa285829595a854a192a1a251a94191a851a8)) = box17503_14_gram1500_run0 := by decide +kernel

private def box17503_14_gram1500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1500_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1500_run8 : Option (Grid 11) := box17503_14_gram1500_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1500_run8_eq : (box17503_14_gram1500_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1500_run8 := by decide +kernel

private theorem box17503_14_gram1500_run : box17503_14_gram1498_right.bind (run row17503Orientation.signs 9 0xa285829595a854a192a1a251a94191a851a8) = box17503_14_gram1500_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa285829595a854a192a1a251a94191a851a8 box17503_14_gram1500_run0_eq (box17503_14_gram1500_run8_eq)

private def box17503_14_gram1500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1500_run8 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1500_left : Option (Grid 11) := box17503_14_gram1500_leftRows.map Grid.ofRows
private theorem box17503_14_gram1500_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1500_run8 0 0 1 8 (194676495040075) false = box17503_14_gram1500_left := by decide +kernel

private def box17503_14_gram1500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1500_run8 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1500_right : Option (Grid 11) := box17503_14_gram1500_rightRows.map Grid.ofRows
private theorem box17503_14_gram1500_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1500_run8 0 0 1 8 (194676495040075) true = box17503_14_gram1500_right := by decide +kernel

private def box17503_14_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1500_left.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3a943a38193814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1501_run0 : Option (Grid 11) := box17503_14_gram1501_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1501_run0_eq : (box17503_14_gram1500_left.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3a943a38193814381a081a251803121a0)) = box17503_14_gram1501_run0 := by decide +kernel

private def box17503_14_gram1501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1501_run0.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3))).map Grid.toRows)
private def box17503_14_gram1501_run8 : Option (Grid 11) := box17503_14_gram1501_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1501_run8_eq : (box17503_14_gram1501_run0.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3)) = box17503_14_gram1501_run8 := by decide +kernel

private def box17503_14_gram1501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1501_run8.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a2517251))).map Grid.toRows)
private def box17503_14_gram1501_run16 : Option (Grid 11) := box17503_14_gram1501_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1501_run16_eq : (box17503_14_gram1501_run8.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a2517251)) = box17503_14_gram1501_run16 := by decide +kernel

private def box17503_14_gram1501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1501_run16.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8))).map Grid.toRows)
private def box17503_14_gram1501_run24 : Option (Grid 11) := box17503_14_gram1501_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1501_run24_eq : (box17503_14_gram1501_run16.bind (run row17503Orientation.signs 8 0x9762973292a172a1a271a251328082302130321082a932a993a8)) = box17503_14_gram1501_run24 := by decide +kernel

private def box17503_14_gram1501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1501_run24.bind (run row17503Orientation.signs 5 0x9762973292a172a1a271))).map Grid.toRows)
private def box17503_14_gram1501_run32 : Option (Grid 11) := box17503_14_gram1501_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1501_run32_eq : (box17503_14_gram1501_run24.bind (run row17503Orientation.signs 5 0x9762973292a172a1a271)) = box17503_14_gram1501_run32 := by decide +kernel

private theorem box17503_14_gram1501_run : box17503_14_gram1500_left.bind (run row17503Orientation.signs 37 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3a943a38193814381a081a251803121a0) = box17503_14_gram1501_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3a943a38193814381a081a251803121a0 box17503_14_gram1501_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3 box17503_14_gram1501_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a2517251 box17503_14_gram1501_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9762973292a172a1a271a251328082302130321082a932a993a8 box17503_14_gram1501_run24_eq (box17503_14_gram1501_run32_eq))))

def box17503_14_gram1501 : Tree 11 := .close 37 0x9762973292a172a1a271a251328082302130321082a932a993a8729692767183a94392a14351a251725182a021a097a875a893a853a851a887a3a943a38193814381a081a251803121a0
private theorem box17503_14_gram1501_checked : box17503_14_gram1501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1500_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1501_run (by decide +kernel)

private def box17503_14_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1500_right.bind (run row17503Orientation.signs 8 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251425121a0a21064a961a851a8a381a081))).map Grid.toRows)
private def box17503_14_gram1502_run0 : Option (Grid 11) := box17503_14_gram1502_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1502_run0_eq : (box17503_14_gram1500_right.bind (run row17503Orientation.signs 8 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251425121a0a21064a961a851a8a381a081)) = box17503_14_gram1502_run0 := by decide +kernel

private def box17503_14_gram1502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1502_run0.bind (run row17503Orientation.signs 8 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251))).map Grid.toRows)
private def box17503_14_gram1502_run8 : Option (Grid 11) := box17503_14_gram1502_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1502_run8_eq : (box17503_14_gram1502_run0.bind (run row17503Orientation.signs 8 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251)) = box17503_14_gram1502_run8 := by decide +kernel

private def box17503_14_gram1502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1502_run8.bind (run row17503Orientation.signs 8 0x2176619464926482865292a142a1a25172518231))).map Grid.toRows)
private def box17503_14_gram1502_run16 : Option (Grid 11) := box17503_14_gram1502_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1502_run16_eq : (box17503_14_gram1502_run8.bind (run row17503Orientation.signs 8 0x2176619464926482865292a142a1a25172518231)) = box17503_14_gram1502_run16 := by decide +kernel

private def box17503_14_gram1502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1502_run16.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_14_gram1502_run24 : Option (Grid 11) := box17503_14_gram1502_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1502_run24_eq : (box17503_14_gram1502_run16.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_14_gram1502_run24 := by decide +kernel

private theorem box17503_14_gram1502_run : box17503_14_gram1500_right.bind (run row17503Orientation.signs 26 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251425121a0a21064a961a851a8a381a081) = box17503_14_gram1502_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251425121a0a21064a961a851a8a381a081 box17503_14_gram1502_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251 box17503_14_gram1502_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619464926482865292a142a1a25172518231 box17503_14_gram1502_run16_eq (box17503_14_gram1502_run24_eq)))

def box17503_14_gram1502 : Tree 11 := .close 26 0x2176619464926482865292a142a1a2517251823165212130321032a882a5619475a1a251425121a0a21064a961a851a8a381a081
private theorem box17503_14_gram1502_checked : box17503_14_gram1502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1500_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1502_run (by decide +kernel)

def box17503_14_gram1500 : Tree 11 := .split 9 0xa285829595a854a192a1a251a94191a851a8 1 8 (194676495040075) box17503_14_gram1501 box17503_14_gram1502
private theorem box17503_14_gram1500_checked : box17503_14_gram1500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1498_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1500_run box17503_14_gram1500_left_eq box17503_14_gram1500_right_eq box17503_14_gram1501_checked box17503_14_gram1502_checked

def box17503_14_gram1498 : Tree 11 := .split 17 0xa25121a0a25121a0a25121a0a251a04140315198438191a891a487a184a174a1a081 8 10 (-95875114386182) box17503_14_gram1499 box17503_14_gram1500
private theorem box17503_14_gram1498_checked : box17503_14_gram1498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1494_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1498_run box17503_14_gram1498_left_eq box17503_14_gram1498_right_eq box17503_14_gram1499_checked box17503_14_gram1500_checked

def box17503_14_gram1494 : Tree 11 := .split 16 0x51987451403195a85198954393814381a94153a891a884a1a381a08184318031 1 10 (108203419743134) box17503_14_gram1495 box17503_14_gram1498
private theorem box17503_14_gram1494_checked : box17503_14_gram1494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1484_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1494_run box17503_14_gram1494_left_eq box17503_14_gram1494_right_eq box17503_14_gram1495_checked box17503_14_gram1498_checked

def box17503_14_gram1484 : Tree 11 := .split 5 0x75a154a1903175a851a8 1 8 (188687280159868) box17503_14_gram1485 box17503_14_gram1494
theorem box17503_14_gram1484_checked : box17503_14_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1483_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1484_run box17503_14_gram1484_left_eq box17503_14_gram1484_right_eq box17503_14_gram1485_checked box17503_14_gram1494_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

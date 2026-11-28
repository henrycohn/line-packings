module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram428_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_0_gram470_run0 : Option (Grid 11) := box17503_0_gram470_run0Rows.map Grid.ofRows
private theorem box17503_0_gram470_run0_eq : (box17503_0_gram428_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_0_gram470_run0 := by decide +kernel

private theorem box17503_0_gram470_run : box17503_0_gram428_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_0_gram470_run0 :=
  box17503_0_gram470_run0_eq

private def box17503_0_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram470_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram470_left : Option (Grid 11) := box17503_0_gram470_leftRows.map Grid.ofRows
private theorem box17503_0_gram470_left_eq : splitChild? row17503Orientation.signs box17503_0_gram470_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram470_left := by decide +kernel

private def box17503_0_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram470_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram470_right : Option (Grid 11) := box17503_0_gram470_rightRows.map Grid.ofRows
private theorem box17503_0_gram470_right_eq : splitChild? row17503Orientation.signs box17503_0_gram470_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram470_right := by decide +kernel

private def box17503_0_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram470_left.bind (run row17503Orientation.signs 3 0x53a891a8a285))).map Grid.toRows)
private def box17503_0_gram471_run0 : Option (Grid 11) := box17503_0_gram471_run0Rows.map Grid.ofRows
private theorem box17503_0_gram471_run0_eq : (box17503_0_gram470_left.bind (run row17503Orientation.signs 3 0x53a891a8a285)) = box17503_0_gram471_run0 := by decide +kernel

private theorem box17503_0_gram471_run : box17503_0_gram470_left.bind (run row17503Orientation.signs 3 0x53a891a8a285) = box17503_0_gram471_run0 :=
  box17503_0_gram471_run0_eq

private def box17503_0_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram471_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram471_left : Option (Grid 11) := box17503_0_gram471_leftRows.map Grid.ofRows
private theorem box17503_0_gram471_left_eq : splitChild? row17503Orientation.signs box17503_0_gram471_run0 0 0 1 8 (169508286910362) false = box17503_0_gram471_left := by decide +kernel

private def box17503_0_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram471_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram471_right : Option (Grid 11) := box17503_0_gram471_rightRows.map Grid.ofRows
private theorem box17503_0_gram471_right_eq : splitChild? row17503Orientation.signs box17503_0_gram471_run0 0 0 1 8 (169508286910362) true = box17503_0_gram471_right := by decide +kernel

private def box17503_0_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram471_left.bind (run row17503Orientation.signs 6 0x438175a851a884a193818031))).map Grid.toRows)
private def box17503_0_gram472_run0 : Option (Grid 11) := box17503_0_gram472_run0Rows.map Grid.ofRows
private theorem box17503_0_gram472_run0_eq : (box17503_0_gram471_left.bind (run row17503Orientation.signs 6 0x438175a851a884a193818031)) = box17503_0_gram472_run0 := by decide +kernel

private theorem box17503_0_gram472_run : box17503_0_gram471_left.bind (run row17503Orientation.signs 6 0x438175a851a884a193818031) = box17503_0_gram472_run0 :=
  box17503_0_gram472_run0_eq

private def box17503_0_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram472_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram472_left : Option (Grid 11) := box17503_0_gram472_leftRows.map Grid.ofRows
private theorem box17503_0_gram472_left_eq : splitChild? row17503Orientation.signs box17503_0_gram472_run0 0 0 1 10 (129615691845372) false = box17503_0_gram472_left := by decide +kernel

private def box17503_0_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram472_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram472_right : Option (Grid 11) := box17503_0_gram472_rightRows.map Grid.ofRows
private theorem box17503_0_gram472_right_eq : splitChild? row17503Orientation.signs box17503_0_gram472_run0 0 0 1 10 (129615691845372) true = box17503_0_gram472_right := by decide +kernel

private def box17503_0_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram472_left.bind (run row17503Orientation.signs 2 0x438184a1))).map Grid.toRows)
private def box17503_0_gram473_run0 : Option (Grid 11) := box17503_0_gram473_run0Rows.map Grid.ofRows
private theorem box17503_0_gram473_run0_eq : (box17503_0_gram472_left.bind (run row17503Orientation.signs 2 0x438184a1)) = box17503_0_gram473_run0 := by decide +kernel

private theorem box17503_0_gram473_run : box17503_0_gram472_left.bind (run row17503Orientation.signs 2 0x438184a1) = box17503_0_gram473_run0 :=
  box17503_0_gram473_run0_eq

private def box17503_0_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram473_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram473_left : Option (Grid 11) := box17503_0_gram473_leftRows.map Grid.ofRows
private theorem box17503_0_gram473_left_eq : splitChild? row17503Orientation.signs box17503_0_gram473_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram473_left := by decide +kernel

private def box17503_0_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram473_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram473_right : Option (Grid 11) := box17503_0_gram473_rightRows.map Grid.ofRows
private theorem box17503_0_gram473_right_eq : splitChild? row17503Orientation.signs box17503_0_gram473_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram473_right := by decide +kernel

private def box17503_0_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram473_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381a37153a891a851a87483718387a184a1))).map Grid.toRows)
private def box17503_0_gram474_run0 : Option (Grid 11) := box17503_0_gram474_run0Rows.map Grid.ofRows
private theorem box17503_0_gram474_run0_eq : (box17503_0_gram473_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381a37153a891a851a87483718387a184a1)) = box17503_0_gram474_run0 := by decide +kernel

private def box17503_0_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram474_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381))).map Grid.toRows)
private def box17503_0_gram474_run8 : Option (Grid 11) := box17503_0_gram474_run8Rows.map Grid.ofRows
private theorem box17503_0_gram474_run8_eq : (box17503_0_gram474_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381)) = box17503_0_gram474_run8 := by decide +kernel

private def box17503_0_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram474_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a2517251a94191a85198))).map Grid.toRows)
private def box17503_0_gram474_run16 : Option (Grid 11) := box17503_0_gram474_run16Rows.map Grid.ofRows
private theorem box17503_0_gram474_run16_eq : (box17503_0_gram474_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a2517251a94191a85198)) = box17503_0_gram474_run16 := by decide +kernel

private def box17503_0_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram474_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_0_gram474_run24 : Option (Grid 11) := box17503_0_gram474_run24Rows.map Grid.ofRows
private theorem box17503_0_gram474_run24_eq : (box17503_0_gram474_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_0_gram474_run24 := by decide +kernel

private theorem box17503_0_gram474_run : box17503_0_gram473_left.bind (run row17503Orientation.signs 27 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381a37153a891a851a87483718387a184a1) = box17503_0_gram474_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381a37153a891a851a87483718387a184a1 box17503_0_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381 box17503_0_gram474_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9927697a491a4a2517251a94191a85198 box17503_0_gram474_run16_eq (box17503_0_gram474_run24_eq)))

def box17503_0_gram474 : Tree 11 := .close 27 0x321032a921a9927697a491a4a2517251a94191a85198a98571a4954375a174a154a193814381a37153a891a851a87483718387a184a1
private theorem box17503_0_gram474_checked : box17503_0_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram473_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram474_run (by decide +kernel)

private def box17503_0_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram473_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985954354a19381a94153a891a851a8a381))).map Grid.toRows)
private def box17503_0_gram475_run0 : Option (Grid 11) := box17503_0_gram475_run0Rows.map Grid.ofRows
private theorem box17503_0_gram475_run0_eq : (box17503_0_gram473_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985954354a19381a94153a891a851a8a381)) = box17503_0_gram475_run0 := by decide +kernel

private def box17503_0_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram475_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985))).map Grid.toRows)
private def box17503_0_gram475_run8 : Option (Grid 11) := box17503_0_gram475_run8Rows.map Grid.ofRows
private theorem box17503_0_gram475_run8_eq : (box17503_0_gram475_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985)) = box17503_0_gram475_run8 := by decide +kernel

private def box17503_0_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram475_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a8))).map Grid.toRows)
private def box17503_0_gram475_run16 : Option (Grid 11) := box17503_0_gram475_run16Rows.map Grid.ofRows
private theorem box17503_0_gram475_run16_eq : (box17503_0_gram475_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a8)) = box17503_0_gram475_run16 := by decide +kernel

private def box17503_0_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram475_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_0_gram475_run24 : Option (Grid 11) := box17503_0_gram475_run24Rows.map Grid.ofRows
private theorem box17503_0_gram475_run24_eq : (box17503_0_gram475_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_0_gram475_run24 := by decide +kernel

private theorem box17503_0_gram475_run : box17503_0_gram473_right.bind (run row17503Orientation.signs 26 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985954354a19381a94153a891a851a8a381) = box17503_0_gram475_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985954354a19381a94153a891a851a8a381 box17503_0_gram475_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985 box17503_0_gram475_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927697a19381a2517251a94191a8 box17503_0_gram475_run16_eq (box17503_0_gram475_run24_eq)))

def box17503_0_gram475 : Tree 11 := .close 26 0x321032a921a9927697a19381a2517251a94191a85198a98591a475a195a891a85198a985954354a19381a94153a891a851a8a381
private theorem box17503_0_gram475_checked : box17503_0_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram473_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram475_run (by decide +kernel)

def box17503_0_gram473 : Tree 11 := .split 2 0x438184a1 8 10 (-129615691845373) box17503_0_gram474 box17503_0_gram475
private theorem box17503_0_gram473_checked : box17503_0_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram472_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram473_run box17503_0_gram473_left_eq box17503_0_gram473_right_eq box17503_0_gram474_checked box17503_0_gram475_checked

private def box17503_0_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram472_right.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a451a47183954387a184a154a1a381a081))).map Grid.toRows)
private def box17503_0_gram476_run0 : Option (Grid 11) := box17503_0_gram476_run0Rows.map Grid.ofRows
private theorem box17503_0_gram476_run0_eq : (box17503_0_gram472_right.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a451a47183954387a184a154a1a381a081)) = box17503_0_gram476_run0 := by decide +kernel

private def box17503_0_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram476_run0.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a4))).map Grid.toRows)
private def box17503_0_gram476_run8 : Option (Grid 11) := box17503_0_gram476_run8Rows.map Grid.ofRows
private theorem box17503_0_gram476_run8_eq : (box17503_0_gram476_run0.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a4)) = box17503_0_gram476_run8 := by decide +kernel

private def box17503_0_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram476_run8.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a193814381))).map Grid.toRows)
private def box17503_0_gram476_run16 : Option (Grid 11) := box17503_0_gram476_run16Rows.map Grid.ofRows
private theorem box17503_0_gram476_run16_eq : (box17503_0_gram476_run8.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a193814381)) = box17503_0_gram476_run16 := by decide +kernel

private def box17503_0_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram476_run16.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a985))).map Grid.toRows)
private def box17503_0_gram476_run24 : Option (Grid 11) := box17503_0_gram476_run24Rows.map Grid.ofRows
private theorem box17503_0_gram476_run24_eq : (box17503_0_gram476_run16.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a985)) = box17503_0_gram476_run24 := by decide +kernel

private def box17503_0_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram476_run24.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183))).map Grid.toRows)
private def box17503_0_gram476_run32 : Option (Grid 11) := box17503_0_gram476_run32Rows.map Grid.ofRows
private theorem box17503_0_gram476_run32_eq : (box17503_0_gram476_run24.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183)) = box17503_0_gram476_run32 := by decide +kernel

private def box17503_0_gram476_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram476_run32.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150))).map Grid.toRows)
private def box17503_0_gram476_run40 : Option (Grid 11) := box17503_0_gram476_run40Rows.map Grid.ofRows
private theorem box17503_0_gram476_run40_eq : (box17503_0_gram476_run32.bind (run row17503Orientation.signs 8 0x90769762605297a192a16571a2517251903170312150)) = box17503_0_gram476_run40 := by decide +kernel

private def box17503_0_gram476_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram476_run40.bind (run row17503Orientation.signs 3 0x907697626052))).map Grid.toRows)
private def box17503_0_gram476_run48 : Option (Grid 11) := box17503_0_gram476_run48Rows.map Grid.ofRows
private theorem box17503_0_gram476_run48_eq : (box17503_0_gram476_run40.bind (run row17503Orientation.signs 3 0x907697626052)) = box17503_0_gram476_run48 := by decide +kernel

private theorem box17503_0_gram476_run : box17503_0_gram472_right.bind (run row17503Orientation.signs 51 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a451a47183954387a184a154a1a381a081) = box17503_0_gram476_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a451a47183954387a184a154a1a381a081 box17503_0_gram476_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a4 box17503_0_gram476_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a193814381 box17503_0_gram476_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a985 box17503_0_gram476_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183 box17503_0_gram476_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x90769762605297a192a16571a2517251903170312150 box17503_0_gram476_run40_eq (box17503_0_gram476_run48_eq))))))

def box17503_0_gram476 : Tree 11 := .close 51 0x90769762605297a192a16571a2517251903170312150519850987296a98597a491a461947183905287a175a164a995a850a85198a98571a4954374a154a192a150a1938143817451a941903175a853a891a8519891a451a47183954387a184a154a1a381a081
private theorem box17503_0_gram476_checked : box17503_0_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram472_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram476_run (by decide +kernel)

def box17503_0_gram472 : Tree 11 := .split 6 0x438175a851a884a193818031 1 10 (129615691845372) box17503_0_gram473 box17503_0_gram476
private theorem box17503_0_gram472_checked : box17503_0_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram471_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram472_run box17503_0_gram472_left_eq box17503_0_gram472_right_eq box17503_0_gram473_checked box17503_0_gram476_checked

private def box17503_0_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram471_right.bind (run row17503Orientation.signs 8 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8a98595a39381a941a310a21091a8a081))).map Grid.toRows)
private def box17503_0_gram477_run0 : Option (Grid 11) := box17503_0_gram477_run0Rows.map Grid.ofRows
private theorem box17503_0_gram477_run0_eq : (box17503_0_gram471_right.bind (run row17503Orientation.signs 8 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8a98595a39381a941a310a21091a8a081)) = box17503_0_gram477_run0 := by decide +kernel

private def box17503_0_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram477_run0.bind (run row17503Orientation.signs 8 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8))).map Grid.toRows)
private def box17503_0_gram477_run8 : Option (Grid 11) := box17503_0_gram477_run8Rows.map Grid.ofRows
private theorem box17503_0_gram477_run8_eq : (box17503_0_gram477_run0.bind (run row17503Orientation.signs 8 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8)) = box17503_0_gram477_run8 := by decide +kernel

private def box17503_0_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram477_run8.bind (run row17503Orientation.signs 8 0xa291a251a94192312130a210321021a991a8a19851983295))).map Grid.toRows)
private def box17503_0_gram477_run16 : Option (Grid 11) := box17503_0_gram477_run16Rows.map Grid.ofRows
private theorem box17503_0_gram477_run16_eq : (box17503_0_gram477_run8.bind (run row17503Orientation.signs 8 0xa291a251a94192312130a210321021a991a8a19851983295)) = box17503_0_gram477_run16 := by decide +kernel

private def box17503_0_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram477_run16.bind (run row17503Orientation.signs 4 0xa291a251a9419231))).map Grid.toRows)
private def box17503_0_gram477_run24 : Option (Grid 11) := box17503_0_gram477_run24Rows.map Grid.ofRows
private theorem box17503_0_gram477_run24_eq : (box17503_0_gram477_run16.bind (run row17503Orientation.signs 4 0xa291a251a9419231)) = box17503_0_gram477_run24 := by decide +kernel

private theorem box17503_0_gram477_run : box17503_0_gram471_right.bind (run row17503Orientation.signs 28 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8a98595a39381a941a310a21091a8a081) = box17503_0_gram477_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8a98595a39381a941a310a21091a8a081 box17503_0_gram477_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8 box17503_0_gram477_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a251a94192312130a210321021a991a8a19851983295 box17503_0_gram477_run16_eq (box17503_0_gram477_run24_eq)))

def box17503_0_gram477 : Tree 11 := .close 28 0xa291a251a94192312130a210321021a991a8a19851983295a98591a492a39381a94195a853a891a8a98595a39381a941a310a21091a8a081
private theorem box17503_0_gram477_checked : box17503_0_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram471_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram477_run (by decide +kernel)

def box17503_0_gram471 : Tree 11 := .split 3 0x53a891a8a285 1 8 (169508286910362) box17503_0_gram472 box17503_0_gram477
private theorem box17503_0_gram471_checked : box17503_0_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram470_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram471_run box17503_0_gram471_left_eq box17503_0_gram471_right_eq box17503_0_gram472_checked box17503_0_gram477_checked

private def box17503_0_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram470_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_0_gram478_run0 : Option (Grid 11) := box17503_0_gram478_run0Rows.map Grid.ofRows
private theorem box17503_0_gram478_run0_eq : (box17503_0_gram470_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_0_gram478_run0 := by decide +kernel

private theorem box17503_0_gram478_run : box17503_0_gram470_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_0_gram478_run0 :=
  box17503_0_gram478_run0_eq

private def box17503_0_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram478_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram478_left : Option (Grid 11) := box17503_0_gram478_leftRows.map Grid.ofRows
private theorem box17503_0_gram478_left_eq : splitChild? row17503Orientation.signs box17503_0_gram478_run0 0 0 1 8 (169508286910362) false = box17503_0_gram478_left := by decide +kernel

private def box17503_0_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram478_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram478_right : Option (Grid 11) := box17503_0_gram478_rightRows.map Grid.ofRows
private theorem box17503_0_gram478_right_eq : splitChild? row17503Orientation.signs box17503_0_gram478_run0 0 0 1 8 (169508286910362) true = box17503_0_gram478_right := by decide +kernel

private def box17503_0_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram478_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram479_run0 : Option (Grid 11) := box17503_0_gram479_run0Rows.map Grid.ofRows
private theorem box17503_0_gram479_run0_eq : (box17503_0_gram478_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram479_run0 := by decide +kernel

private theorem box17503_0_gram479_run : box17503_0_gram478_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram479_run0 :=
  box17503_0_gram479_run0_eq

private def box17503_0_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram479_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram479_left : Option (Grid 11) := box17503_0_gram479_leftRows.map Grid.ofRows
private theorem box17503_0_gram479_left_eq : splitChild? row17503Orientation.signs box17503_0_gram479_run0 0 0 1 10 (129615691845372) false = box17503_0_gram479_left := by decide +kernel

private def box17503_0_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram479_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram479_right : Option (Grid 11) := box17503_0_gram479_rightRows.map Grid.ofRows
private theorem box17503_0_gram479_right_eq : splitChild? row17503Orientation.signs box17503_0_gram479_run0 0 0 1 10 (129615691845372) true = box17503_0_gram479_right := by decide +kernel

private def box17503_0_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram479_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram480_run0 : Option (Grid 11) := box17503_0_gram480_run0Rows.map Grid.ofRows
private theorem box17503_0_gram480_run0_eq : (box17503_0_gram479_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram480_run0 := by decide +kernel

private theorem box17503_0_gram480_run : box17503_0_gram479_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram480_run0 :=
  box17503_0_gram480_run0_eq

private def box17503_0_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram480_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram480_left : Option (Grid 11) := box17503_0_gram480_leftRows.map Grid.ofRows
private theorem box17503_0_gram480_left_eq : splitChild? row17503Orientation.signs box17503_0_gram480_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram480_left := by decide +kernel

private def box17503_0_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram480_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram480_right : Option (Grid 11) := box17503_0_gram480_rightRows.map Grid.ofRows
private theorem box17503_0_gram480_right_eq : splitChild? row17503Orientation.signs box17503_0_gram480_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram480_right := by decide +kernel

private def box17503_0_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram480_left.bind (run row17503Orientation.signs 6 0x54a1503153a891a851a884a1))).map Grid.toRows)
private def box17503_0_gram481_run0 : Option (Grid 11) := box17503_0_gram481_run0Rows.map Grid.ofRows
private theorem box17503_0_gram481_run0_eq : (box17503_0_gram480_left.bind (run row17503Orientation.signs 6 0x54a1503153a891a851a884a1)) = box17503_0_gram481_run0 := by decide +kernel

private theorem box17503_0_gram481_run : box17503_0_gram480_left.bind (run row17503Orientation.signs 6 0x54a1503153a891a851a884a1) = box17503_0_gram481_run0 :=
  box17503_0_gram481_run0_eq

private def box17503_0_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram481_run0 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram481_left : Option (Grid 11) := box17503_0_gram481_leftRows.map Grid.ofRows
private theorem box17503_0_gram481_left_eq : splitChild? row17503Orientation.signs box17503_0_gram481_run0 0 0 1 8 (156938630867369) false = box17503_0_gram481_left := by decide +kernel

private def box17503_0_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram481_run0 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram481_right : Option (Grid 11) := box17503_0_gram481_rightRows.map Grid.ofRows
private theorem box17503_0_gram481_right_eq : splitChild? row17503Orientation.signs box17503_0_gram481_run0 0 0 1 8 (156938630867369) true = box17503_0_gram481_right := by decide +kernel

private def box17503_0_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram481_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8a98587a39543a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram482_run0 : Option (Grid 11) := box17503_0_gram482_run0Rows.map Grid.ofRows
private theorem box17503_0_gram482_run0_eq : (box17503_0_gram481_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8a98587a39543a38193814381a0818031)) = box17503_0_gram482_run0 := by decide +kernel

private def box17503_0_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram482_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8))).map Grid.toRows)
private def box17503_0_gram482_run8 : Option (Grid 11) := box17503_0_gram482_run8Rows.map Grid.ofRows
private theorem box17503_0_gram482_run8_eq : (box17503_0_gram482_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8)) = box17503_0_gram482_run8 := by decide +kernel

private def box17503_0_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram482_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a497a192a1a2517251))).map Grid.toRows)
private def box17503_0_gram482_run16 : Option (Grid 11) := box17503_0_gram482_run16Rows.map Grid.ofRows
private theorem box17503_0_gram482_run16_eq : (box17503_0_gram482_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a497a192a1a2517251)) = box17503_0_gram482_run16 := by decide +kernel

private def box17503_0_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram482_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_0_gram482_run24 : Option (Grid 11) := box17503_0_gram482_run24Rows.map Grid.ofRows
private theorem box17503_0_gram482_run24_eq : (box17503_0_gram482_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_0_gram482_run24 := by decide +kernel

private theorem box17503_0_gram482_run : box17503_0_gram481_left.bind (run row17503Orientation.signs 26 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8a98587a39543a38193814381a0818031) = box17503_0_gram482_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8a98587a39543a38193814381a0818031 box17503_0_gram482_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8 box17503_0_gram482_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28591a497a192a1a2517251 box17503_0_gram482_run16_eq (box17503_0_gram482_run24_eq)))

def box17503_0_gram482 : Tree 11 := .close 26 0x21a7219772969276a28591a497a192a1a2517251a94182a0a250215075a891a851a850a8a98587a39543a38193814381a0818031
private theorem box17503_0_gram482_checked : box17503_0_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram481_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram482_run (by decide +kernel)

private def box17503_0_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram481_right.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985954384a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_0_gram483_run0 : Option (Grid 11) := box17503_0_gram483_run0Rows.map Grid.ofRows
private theorem box17503_0_gram483_run0_eq : (box17503_0_gram481_right.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985954384a1a38193814381a08184318031)) = box17503_0_gram483_run0 := by decide +kernel

private def box17503_0_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram483_run0.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985))).map Grid.toRows)
private def box17503_0_gram483_run8 : Option (Grid 11) := box17503_0_gram483_run8Rows.map Grid.ofRows
private theorem box17503_0_gram483_run8_eq : (box17503_0_gram483_run0.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985)) = box17503_0_gram483_run8 := by decide +kernel

private def box17503_0_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram483_run8.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121505198a98591a49543))).map Grid.toRows)
private def box17503_0_gram483_run16 : Option (Grid 11) := box17503_0_gram483_run16Rows.map Grid.ofRows
private theorem box17503_0_gram483_run16_eq : (box17503_0_gram483_run8.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121505198a98591a49543)) = box17503_0_gram483_run16 := by decide +kernel

private def box17503_0_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram483_run16.bind (run row17503Orientation.signs 3 0x905292a19081))).map Grid.toRows)
private def box17503_0_gram483_run24 : Option (Grid 11) := box17503_0_gram483_run24Rows.map Grid.ofRows
private theorem box17503_0_gram483_run24_eq : (box17503_0_gram483_run16.bind (run row17503Orientation.signs 3 0x905292a19081)) = box17503_0_gram483_run24 := by decide +kernel

private theorem box17503_0_gram483_run : box17503_0_gram481_right.bind (run row17503Orientation.signs 27 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985954384a1a38193814381a08184318031) = box17503_0_gram483_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985954384a1a38193814381a08184318031 box17503_0_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985 box17503_0_gram483_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a19081a251a941903121505198a98591a49543 box17503_0_gram483_run16_eq (box17503_0_gram483_run24_eq)))

def box17503_0_gram483 : Tree 11 := .close 27 0x905292a19081a251a941903121505198a98591a4954354a19381438153a891a851a850a8a985954384a1a38193814381a08184318031
private theorem box17503_0_gram483_checked : box17503_0_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram481_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram483_run (by decide +kernel)

def box17503_0_gram481 : Tree 11 := .split 6 0x54a1503153a891a851a884a1 1 8 (156938630867369) box17503_0_gram482 box17503_0_gram483
private theorem box17503_0_gram481_checked : box17503_0_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram480_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram481_run box17503_0_gram481_left_eq box17503_0_gram481_right_eq box17503_0_gram482_checked box17503_0_gram483_checked

private def box17503_0_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram480_right.bind (run row17503Orientation.signs 8 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a193814381a25175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram484_run0 : Option (Grid 11) := box17503_0_gram484_run0Rows.map Grid.ofRows
private theorem box17503_0_gram484_run0_eq : (box17503_0_gram480_right.bind (run row17503Orientation.signs 8 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a193814381a25175a853a891a851a884a1a381)) = box17503_0_gram484_run0 := by decide +kernel

private def box17503_0_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram484_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a19381))).map Grid.toRows)
private def box17503_0_gram484_run8 : Option (Grid 11) := box17503_0_gram484_run8Rows.map Grid.ofRows
private theorem box17503_0_gram484_run8_eq : (box17503_0_gram484_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a19381)) = box17503_0_gram484_run8 := by decide +kernel

private def box17503_0_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram484_run8.bind (run row17503Orientation.signs 8 0x312021a9927697a491a474a17251a941))).map Grid.toRows)
private def box17503_0_gram484_run16 : Option (Grid 11) := box17503_0_gram484_run16Rows.map Grid.ofRows
private theorem box17503_0_gram484_run16_eq : (box17503_0_gram484_run8.bind (run row17503Orientation.signs 8 0x312021a9927697a491a474a17251a941)) = box17503_0_gram484_run16 := by decide +kernel

private theorem box17503_0_gram484_run : box17503_0_gram480_right.bind (run row17503Orientation.signs 24 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a193814381a25175a853a891a851a884a1a381) = box17503_0_gram484_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a193814381a25175a853a891a851a884a1a381 box17503_0_gram484_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a19381 box17503_0_gram484_run8_eq (box17503_0_gram484_run16_eq))

def box17503_0_gram484 : Tree 11 := .close 24 0x312021a9927697a491a474a17251a94191a8a98571a47453954375a154a193814381a25175a853a891a851a884a1a381
private theorem box17503_0_gram484_checked : box17503_0_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram480_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram484_run (by decide +kernel)

def box17503_0_gram480 : Tree 11 := .split 1 0xa371 8 10 (-103602928984983) box17503_0_gram481 box17503_0_gram484
private theorem box17503_0_gram480_checked : box17503_0_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram479_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram480_run box17503_0_gram480_left_eq box17503_0_gram480_right_eq box17503_0_gram481_checked box17503_0_gram484_checked

private def box17503_0_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram479_right.bind (run row17503Orientation.signs 8 0x504354a19381438151a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_0_gram485_run0 : Option (Grid 11) := box17503_0_gram485_run0Rows.map Grid.ofRows
private theorem box17503_0_gram485_run0_eq : (box17503_0_gram479_right.bind (run row17503Orientation.signs 8 0x504354a19381438151a891a451a484a140a1a081a371)) = box17503_0_gram485_run0 := by decide +kernel

private def box17503_0_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram485_run0.bind (run row17503Orientation.signs 3 0x504354a19381))).map Grid.toRows)
private def box17503_0_gram485_run8 : Option (Grid 11) := box17503_0_gram485_run8Rows.map Grid.ofRows
private theorem box17503_0_gram485_run8_eq : (box17503_0_gram485_run0.bind (run row17503Orientation.signs 3 0x504354a19381)) = box17503_0_gram485_run8 := by decide +kernel

private theorem box17503_0_gram485_run : box17503_0_gram479_right.bind (run row17503Orientation.signs 11 0x504354a19381438151a891a451a484a140a1a081a371) = box17503_0_gram485_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504354a19381438151a891a451a484a140a1a081a371 box17503_0_gram485_run0_eq (box17503_0_gram485_run8_eq)

private def box17503_0_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram485_run8 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram485_left : Option (Grid 11) := box17503_0_gram485_leftRows.map Grid.ofRows
private theorem box17503_0_gram485_left_eq : splitChild? row17503Orientation.signs box17503_0_gram485_run8 0 0 8 10 (-103602928984983) false = box17503_0_gram485_left := by decide +kernel

private def box17503_0_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram485_run8 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram485_right : Option (Grid 11) := box17503_0_gram485_rightRows.map Grid.ofRows
private theorem box17503_0_gram485_right_eq : splitChild? row17503Orientation.signs box17503_0_gram485_run8 0 0 8 10 (-103602928984983) true = box17503_0_gram485_right := by decide +kernel

private def box17503_0_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram485_left.bind (run row17503Orientation.signs 8 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381))).map Grid.toRows)
private def box17503_0_gram486_run0 : Option (Grid 11) := box17503_0_gram486_run0Rows.map Grid.ofRows
private theorem box17503_0_gram486_run0_eq : (box17503_0_gram485_left.bind (run row17503Orientation.signs 8 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381)) = box17503_0_gram486_run0 := by decide +kernel

private def box17503_0_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram486_run0.bind (run row17503Orientation.signs 8 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941))).map Grid.toRows)
private def box17503_0_gram486_run8 : Option (Grid 11) := box17503_0_gram486_run8Rows.map Grid.ofRows
private theorem box17503_0_gram486_run8_eq : (box17503_0_gram486_run0.bind (run row17503Orientation.signs 8 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941)) = box17503_0_gram486_run8 := by decide +kernel

private def box17503_0_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram486_run8.bind (run row17503Orientation.signs 8 0x309193819031931091a4905292a19081a941))).map Grid.toRows)
private def box17503_0_gram486_run16 : Option (Grid 11) := box17503_0_gram486_run16Rows.map Grid.ofRows
private theorem box17503_0_gram486_run16_eq : (box17503_0_gram486_run8.bind (run row17503Orientation.signs 8 0x309193819031931091a4905292a19081a941)) = box17503_0_gram486_run16 := by decide +kernel

private def box17503_0_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram486_run16.bind (run row17503Orientation.signs 1 0x3091))).map Grid.toRows)
private def box17503_0_gram486_run24 : Option (Grid 11) := box17503_0_gram486_run24Rows.map Grid.ofRows
private theorem box17503_0_gram486_run24_eq : (box17503_0_gram486_run16.bind (run row17503Orientation.signs 1 0x3091)) = box17503_0_gram486_run24 := by decide +kernel

private theorem box17503_0_gram486_run : box17503_0_gram485_left.bind (run row17503Orientation.signs 25 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381) = box17503_0_gram486_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381 box17503_0_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941 box17503_0_gram486_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x309193819031931091a4905292a19081a941 box17503_0_gram486_run16_eq (box17503_0_gram486_run24_eq)))

def box17503_0_gram486 : Tree 11 := .close 25 0x309193819031931091a4905292a19081a94195a891a8a985954354a193814381a941903153a891a851a850a8a28584a1a381
private theorem box17503_0_gram486_checked : box17503_0_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram485_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram486_run (by decide +kernel)

private def box17503_0_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram485_right.bind (run row17503Orientation.signs 8 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8a985954354a1938153a891a851a850a8))).map Grid.toRows)
private def box17503_0_gram487_run0 : Option (Grid 11) := box17503_0_gram487_run0Rows.map Grid.ofRows
private theorem box17503_0_gram487_run0_eq : (box17503_0_gram485_right.bind (run row17503Orientation.signs 8 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8a985954354a1938153a891a851a850a8)) = box17503_0_gram487_run0 := by decide +kernel

private def box17503_0_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram487_run0.bind (run row17503Orientation.signs 8 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8))).map Grid.toRows)
private def box17503_0_gram487_run8 : Option (Grid 11) := box17503_0_gram487_run8Rows.map Grid.ofRows
private theorem box17503_0_gram487_run8_eq : (box17503_0_gram487_run0.bind (run row17503Orientation.signs 8 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8)) = box17503_0_gram487_run8 := by decide +kernel

private def box17503_0_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram487_run8.bind (run row17503Orientation.signs 8 0x931091a8a98591a4905293819271903195a87296a98591a4954397a1))).map Grid.toRows)
private def box17503_0_gram487_run16 : Option (Grid 11) := box17503_0_gram487_run16Rows.map Grid.ofRows
private theorem box17503_0_gram487_run16_eq : (box17503_0_gram487_run8.bind (run row17503Orientation.signs 8 0x931091a8a98591a4905293819271903195a87296a98591a4954397a1)) = box17503_0_gram487_run16 := by decide +kernel

private def box17503_0_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram487_run16.bind (run row17503Orientation.signs 6 0x931091a8a98591a490529381))).map Grid.toRows)
private def box17503_0_gram487_run24 : Option (Grid 11) := box17503_0_gram487_run24Rows.map Grid.ofRows
private theorem box17503_0_gram487_run24_eq : (box17503_0_gram487_run16.bind (run row17503Orientation.signs 6 0x931091a8a98591a490529381)) = box17503_0_gram487_run24 := by decide +kernel

private theorem box17503_0_gram487_run : box17503_0_gram485_right.bind (run row17503Orientation.signs 30 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8a985954354a1938153a891a851a850a8) = box17503_0_gram487_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8a985954354a1938153a891a851a850a8 box17503_0_gram487_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8 box17503_0_gram487_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x931091a8a98591a4905293819271903195a87296a98591a4954397a1 box17503_0_gram487_run16_eq (box17503_0_gram487_run24_eq)))

def box17503_0_gram487 : Tree 11 := .close 30 0x931091a8a98591a4905293819271903195a87296a98591a4954397a192a19381a941a98591a49543938191a8a985954354a1938153a891a851a850a8
private theorem box17503_0_gram487_checked : box17503_0_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram485_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram487_run (by decide +kernel)

def box17503_0_gram485 : Tree 11 := .split 11 0x504354a19381438151a891a451a484a140a1a081a371 8 10 (-103602928984983) box17503_0_gram486 box17503_0_gram487
private theorem box17503_0_gram485_checked : box17503_0_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram479_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram485_run box17503_0_gram485_left_eq box17503_0_gram485_right_eq box17503_0_gram486_checked box17503_0_gram487_checked

def box17503_0_gram479 : Tree 11 := .split 1 0x8031 1 10 (129615691845372) box17503_0_gram480 box17503_0_gram485
private theorem box17503_0_gram479_checked : box17503_0_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram478_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram479_run box17503_0_gram479_left_eq box17503_0_gram479_right_eq box17503_0_gram480_checked box17503_0_gram485_checked

private def box17503_0_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram478_right.bind (run row17503Orientation.signs 8 0x745154a153a85198954354a193814381a31075a891a851a887a184a1a08184318031))).map Grid.toRows)
private def box17503_0_gram488_run0 : Option (Grid 11) := box17503_0_gram488_run0Rows.map Grid.ofRows
private theorem box17503_0_gram488_run0_eq : (box17503_0_gram478_right.bind (run row17503Orientation.signs 8 0x745154a153a85198954354a193814381a31075a891a851a887a184a1a08184318031)) = box17503_0_gram488_run0 := by decide +kernel

private def box17503_0_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram488_run0.bind (run row17503Orientation.signs 8 0x745154a153a85198954354a193814381a310))).map Grid.toRows)
private def box17503_0_gram488_run8 : Option (Grid 11) := box17503_0_gram488_run8Rows.map Grid.ofRows
private theorem box17503_0_gram488_run8_eq : (box17503_0_gram488_run0.bind (run row17503Orientation.signs 8 0x745154a153a85198954354a193814381a310)) = box17503_0_gram488_run8 := by decide +kernel

private def box17503_0_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram488_run8.bind (run row17503Orientation.signs 1 0x7451))).map Grid.toRows)
private def box17503_0_gram488_run16 : Option (Grid 11) := box17503_0_gram488_run16Rows.map Grid.ofRows
private theorem box17503_0_gram488_run16_eq : (box17503_0_gram488_run8.bind (run row17503Orientation.signs 1 0x7451)) = box17503_0_gram488_run16 := by decide +kernel

private theorem box17503_0_gram488_run : box17503_0_gram478_right.bind (run row17503Orientation.signs 17 0x745154a153a85198954354a193814381a31075a891a851a887a184a1a08184318031) = box17503_0_gram488_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x745154a153a85198954354a193814381a31075a891a851a887a184a1a08184318031 box17503_0_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x745154a153a85198954354a193814381a310 box17503_0_gram488_run8_eq (box17503_0_gram488_run16_eq))

private def box17503_0_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram488_run16 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram488_left : Option (Grid 11) := box17503_0_gram488_leftRows.map Grid.ofRows
private theorem box17503_0_gram488_left_eq : splitChild? row17503Orientation.signs box17503_0_gram488_run16 0 0 1 10 (129615691845372) false = box17503_0_gram488_left := by decide +kernel

private def box17503_0_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram488_run16 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram488_right : Option (Grid 11) := box17503_0_gram488_rightRows.map Grid.ofRows
private theorem box17503_0_gram488_right_eq : splitChild? row17503Orientation.signs box17503_0_gram488_run16 0 0 1 10 (129615691845372) true = box17503_0_gram488_right := by decide +kernel

private def box17503_0_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram488_left.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8a98571a49543504374a154a140a1a941))).map Grid.toRows)
private def box17503_0_gram489_run0 : Option (Grid 11) := box17503_0_gram489_run0Rows.map Grid.ofRows
private theorem box17503_0_gram489_run0_eq : (box17503_0_gram488_left.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8a98571a49543504374a154a140a1a941)) = box17503_0_gram489_run0 := by decide +kernel

private def box17503_0_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram489_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8))).map Grid.toRows)
private def box17503_0_gram489_run8 : Option (Grid 11) := box17503_0_gram489_run8Rows.map Grid.ofRows
private theorem box17503_0_gram489_run8_eq : (box17503_0_gram489_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8)) = box17503_0_gram489_run8 := by decide +kernel

private def box17503_0_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram489_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a9419031))).map Grid.toRows)
private def box17503_0_gram489_run16 : Option (Grid 11) := box17503_0_gram489_run16Rows.map Grid.ofRows
private theorem box17503_0_gram489_run16_eq : (box17503_0_gram489_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a9419031)) = box17503_0_gram489_run16 := by decide +kernel

private def box17503_0_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram489_run16.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098))).map Grid.toRows)
private def box17503_0_gram489_run24 : Option (Grid 11) := box17503_0_gram489_run24Rows.map Grid.ofRows
private theorem box17503_0_gram489_run24_eq : (box17503_0_gram489_run16.bind (run row17503Orientation.signs 8 0x905292a1a271a251a941903195a851985098)) = box17503_0_gram489_run24 := by decide +kernel

private def box17503_0_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram489_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_0_gram489_run32 : Option (Grid 11) := box17503_0_gram489_run32Rows.map Grid.ofRows
private theorem box17503_0_gram489_run32_eq : (box17503_0_gram489_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_0_gram489_run32 := by decide +kernel

private theorem box17503_0_gram489_run : box17503_0_gram488_left.bind (run row17503Orientation.signs 33 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8a98571a49543504374a154a140a1a941) = box17503_0_gram489_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8a98571a49543504374a154a140a1a941 box17503_0_gram489_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8 box17503_0_gram489_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a9419031 box17503_0_gram489_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a271a251a941903195a851985098 box17503_0_gram489_run24_eq (box17503_0_gram489_run32_eq))))

def box17503_0_gram489 : Tree 11 := .close 33 0x905292a1a271a251a941903195a851985098729691a4905297a192a19381a941903195a891a8a98591a4a94195a891a850a8a98571a49543504374a154a140a1a941
private theorem box17503_0_gram489_checked : box17503_0_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram488_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram489_run (by decide +kernel)

private def box17503_0_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram488_right.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938191a451a4))).map Grid.toRows)
private def box17503_0_gram490_run0 : Option (Grid 11) := box17503_0_gram490_run0Rows.map Grid.ofRows
private theorem box17503_0_gram490_run0_eq : (box17503_0_gram488_right.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938191a451a4)) = box17503_0_gram490_run0 := by decide +kernel

private theorem box17503_0_gram490_run : box17503_0_gram488_right.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938191a451a4) = box17503_0_gram490_run0 :=
  box17503_0_gram490_run0_eq

def box17503_0_gram490 : Tree 11 := .close 8 0xa19491a8a985954354a1938191a451a4
private theorem box17503_0_gram490_checked : box17503_0_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram488_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram490_run (by decide +kernel)

def box17503_0_gram488 : Tree 11 := .split 17 0x745154a153a85198954354a193814381a31075a891a851a887a184a1a08184318031 1 10 (129615691845372) box17503_0_gram489 box17503_0_gram490
private theorem box17503_0_gram488_checked : box17503_0_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram478_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram488_run box17503_0_gram488_left_eq box17503_0_gram488_right_eq box17503_0_gram489_checked box17503_0_gram490_checked

def box17503_0_gram478 : Tree 11 := .split 1 0x53a8 1 8 (169508286910362) box17503_0_gram479 box17503_0_gram488
private theorem box17503_0_gram478_checked : box17503_0_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram470_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram478_run box17503_0_gram478_left_eq box17503_0_gram478_right_eq box17503_0_gram479_checked box17503_0_gram488_checked

def box17503_0_gram470 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-116609310415178) box17503_0_gram471 box17503_0_gram478
theorem box17503_0_gram470_checked : box17503_0_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram428_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram470_run box17503_0_gram470_left_eq box17503_0_gram470_right_eq box17503_0_gram471_checked box17503_0_gram478_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

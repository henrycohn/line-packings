module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1263_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_7_gram1307_run0 : Option (Grid 11) := box17503_7_gram1307_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1307_run0_eq : (box17503_7_gram1263_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_7_gram1307_run0 := by decide +kernel

private theorem box17503_7_gram1307_run : box17503_7_gram1263_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_7_gram1307_run0 :=
  box17503_7_gram1307_run0_eq

private def box17503_7_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1307_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram1307_left : Option (Grid 11) := box17503_7_gram1307_leftRows.map Grid.ofRows
private theorem box17503_7_gram1307_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1307_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram1307_left := by decide +kernel

private def box17503_7_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1307_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram1307_right : Option (Grid 11) := box17503_7_gram1307_rightRows.map Grid.ofRows
private theorem box17503_7_gram1307_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1307_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram1307_right := by decide +kernel

private def box17503_7_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1307_left.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a1839381a941a31053a891a891a4a981a081))).map Grid.toRows)
private def box17503_7_gram1308_run0 : Option (Grid 11) := box17503_7_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1308_run0_eq : (box17503_7_gram1307_left.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a1839381a941a31053a891a891a4a981a081)) = box17503_7_gram1308_run0 := by decide +kernel

private def box17503_7_gram1308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1308_run0.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a183))).map Grid.toRows)
private def box17503_7_gram1308_run8 : Option (Grid 11) := box17503_7_gram1308_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1308_run8_eq : (box17503_7_gram1308_run0.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a183)) = box17503_7_gram1308_run8 := by decide +kernel

private def box17503_7_gram1308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1308_run8.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a4))).map Grid.toRows)
private def box17503_7_gram1308_run16 : Option (Grid 11) := box17503_7_gram1308_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1308_run16_eq : (box17503_7_gram1308_run8.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a4)) = box17503_7_gram1308_run16 := by decide +kernel

private def box17503_7_gram1308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1308_run16.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4))).map Grid.toRows)
private def box17503_7_gram1308_run24 : Option (Grid 11) := box17503_7_gram1308_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1308_run24_eq : (box17503_7_gram1308_run16.bind (run row17503Orientation.signs 8 0x86a791a4a18384a140a18491a391a94197a893a891a4)) = box17503_7_gram1308_run24 := by decide +kernel

private def box17503_7_gram1308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1308_run24.bind (run row17503Orientation.signs 3 0x86a791a4a183))).map Grid.toRows)
private def box17503_7_gram1308_run32 : Option (Grid 11) := box17503_7_gram1308_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1308_run32_eq : (box17503_7_gram1308_run24.bind (run row17503Orientation.signs 3 0x86a791a4a183)) = box17503_7_gram1308_run32 := by decide +kernel

private theorem box17503_7_gram1308_run : box17503_7_gram1307_left.bind (run row17503Orientation.signs 35 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a1839381a941a31053a891a891a4a981a081) = box17503_7_gram1308_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a1839381a941a31053a891a891a4a981a081 box17503_7_gram1308_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a183 box17503_7_gram1308_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a4 box17503_7_gram1308_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x86a791a4a18384a140a18491a391a94197a893a891a4 box17503_7_gram1308_run24_eq (box17503_7_gram1308_run32_eq))))

private def box17503_7_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1308_run32 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1308_left : Option (Grid 11) := box17503_7_gram1308_leftRows.map Grid.ofRows
private theorem box17503_7_gram1308_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1308_run32 0 0 1 8 (173097215861337) false = box17503_7_gram1308_left := by decide +kernel

private def box17503_7_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1308_run32 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1308_right : Option (Grid 11) := box17503_7_gram1308_rightRows.map Grid.ofRows
private theorem box17503_7_gram1308_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1308_run32 0 0 1 8 (173097215861337) true = box17503_7_gram1308_right := by decide +kernel

private def box17503_7_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1308_left.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a184a18491a39193814381a081a9418031))).map Grid.toRows)
private def box17503_7_gram1309_run0 : Option (Grid 11) := box17503_7_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run0_eq : (box17503_7_gram1308_left.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a184a18491a39193814381a081a9418031)) = box17503_7_gram1309_run0 := by decide +kernel

private def box17503_7_gram1309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run0.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a1))).map Grid.toRows)
private def box17503_7_gram1309_run8 : Option (Grid 11) := box17503_7_gram1309_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run8_eq : (box17503_7_gram1309_run0.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a1)) = box17503_7_gram1309_run8 := by decide +kernel

private def box17503_7_gram1309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run8.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a85198))).map Grid.toRows)
private def box17503_7_gram1309_run16 : Option (Grid 11) := box17503_7_gram1309_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run16_eq : (box17503_7_gram1309_run8.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a85198)) = box17503_7_gram1309_run16 := by decide +kernel

private def box17503_7_gram1309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run16.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a031))).map Grid.toRows)
private def box17503_7_gram1309_run24 : Option (Grid 11) := box17503_7_gram1309_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run24_eq : (box17503_7_gram1309_run16.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a031)) = box17503_7_gram1309_run24 := by decide +kernel

private def box17503_7_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run24.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a1836052))).map Grid.toRows)
private def box17503_7_gram1309_run32 : Option (Grid 11) := box17503_7_gram1309_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run32_eq : (box17503_7_gram1309_run24.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a1836052)) = box17503_7_gram1309_run32 := by decide +kernel

private def box17503_7_gram1309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run32.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a697))).map Grid.toRows)
private def box17503_7_gram1309_run40 : Option (Grid 11) := box17503_7_gram1309_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run40_eq : (box17503_7_gram1309_run32.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a697)) = box17503_7_gram1309_run40 := by decide +kernel

private def box17503_7_gram1309_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run40.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a9419031))).map Grid.toRows)
private def box17503_7_gram1309_run48 : Option (Grid 11) := box17503_7_gram1309_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run48_eq : (box17503_7_gram1309_run40.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a9419031)) = box17503_7_gram1309_run48 := by decide +kernel

private def box17503_7_gram1309_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run48.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3))).map Grid.toRows)
private def box17503_7_gram1309_run56 : Option (Grid 11) := box17503_7_gram1309_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run56_eq : (box17503_7_gram1309_run48.bind (run row17503Orientation.signs 8 0x9052504240a19231a031903132402130321095a850984296329591a454a3)) = box17503_7_gram1309_run56 := by decide +kernel

private def box17503_7_gram1309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1309_run56.bind (run row17503Orientation.signs 7 0x9052504240a19231a03190313240))).map Grid.toRows)
private def box17503_7_gram1309_run64 : Option (Grid 11) := box17503_7_gram1309_run64Rows.map Grid.ofRows
private theorem box17503_7_gram1309_run64_eq : (box17503_7_gram1309_run56.bind (run row17503Orientation.signs 7 0x9052504240a19231a03190313240)) = box17503_7_gram1309_run64 := by decide +kernel

private theorem box17503_7_gram1309_run : box17503_7_gram1308_left.bind (run row17503Orientation.signs 71 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a184a18491a39193814381a081a9418031) = box17503_7_gram1309_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a184a18491a39193814381a081a9418031 box17503_7_gram1309_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a1 box17503_7_gram1309_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a85198 box17503_7_gram1309_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a031 box17503_7_gram1309_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a1836052 box17503_7_gram1309_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a697 box17503_7_gram1309_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a9419031 box17503_7_gram1309_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x9052504240a19231a031903132402130321095a850984296329591a454a3 box17503_7_gram1309_run56_eq (box17503_7_gram1309_run64_eq))))))))

def box17503_7_gram1309 : Tree 11 := .close 71 0x9052504240a19231a031903132402130321095a850984296329591a454a3924390529381438192714251a941903164802130a310321095a853a886a7a6974296329591a451a4608454a3a183605284a140a1978143819271a9419231a03164802150a31097a895a853a850a8519886a7a69751a4608454a3a183718387a184a18491a39193814381a081a9418031
private theorem box17503_7_gram1309_checked : box17503_7_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1308_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1309_run (by decide +kernel)

private def box17503_7_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1308_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_7_gram1310_run0 : Option (Grid 11) := box17503_7_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1310_run0_eq : (box17503_7_gram1308_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_7_gram1310_run0 := by decide +kernel

private theorem box17503_7_gram1310_run : box17503_7_gram1308_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_7_gram1310_run0 :=
  box17503_7_gram1310_run0_eq

def box17503_7_gram1310 : Tree 11 := .close 1 0xa081
private theorem box17503_7_gram1310_checked : box17503_7_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1308_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1310_run (by decide +kernel)

def box17503_7_gram1308 : Tree 11 := .split 35 0x86a791a4a18384a140a18491a391a94197a893a891a4a18387a1a391a941a03193a853a891a454a1a9415031519891a451a495a3a1839381a941a31053a891a891a4a981a081 1 8 (173097215861337) box17503_7_gram1309 box17503_7_gram1310
private theorem box17503_7_gram1308_checked : box17503_7_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1307_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1308_run box17503_7_gram1308_left_eq box17503_7_gram1308_right_eq box17503_7_gram1309_checked box17503_7_gram1310_checked

private def box17503_7_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1307_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a191a451a454a1a94191a451a454a1a94191a451a4a941519891a4a94191a8))).map Grid.toRows)
private def box17503_7_gram1311_run0 : Option (Grid 11) := box17503_7_gram1311_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1311_run0_eq : (box17503_7_gram1307_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a191a451a454a1a94191a451a454a1a94191a451a4a941519891a4a94191a8)) = box17503_7_gram1311_run0 := by decide +kernel

private def box17503_7_gram1311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1311_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a191a451a454a1a94191a451a454a1))).map Grid.toRows)
private def box17503_7_gram1311_run8 : Option (Grid 11) := box17503_7_gram1311_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1311_run8_eq : (box17503_7_gram1311_run0.bind (run row17503Orientation.signs 8 0x51a454a151a454a191a451a454a1a94191a451a454a1)) = box17503_7_gram1311_run8 := by decide +kernel

private def box17503_7_gram1311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1311_run8.bind (run row17503Orientation.signs 3 0x51a454a151a4))).map Grid.toRows)
private def box17503_7_gram1311_run16 : Option (Grid 11) := box17503_7_gram1311_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1311_run16_eq : (box17503_7_gram1311_run8.bind (run row17503Orientation.signs 3 0x51a454a151a4)) = box17503_7_gram1311_run16 := by decide +kernel

private theorem box17503_7_gram1311_run : box17503_7_gram1307_right.bind (run row17503Orientation.signs 19 0x51a454a151a454a191a451a454a1a94191a451a454a1a94191a451a4a941519891a4a94191a8) = box17503_7_gram1311_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x51a454a151a454a191a451a454a1a94191a451a454a1a94191a451a4a941519891a4a94191a8 box17503_7_gram1311_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x51a454a151a454a191a451a454a1a94191a451a454a1 box17503_7_gram1311_run8_eq (box17503_7_gram1311_run16_eq))

private def box17503_7_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1311_run16 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1311_left : Option (Grid 11) := box17503_7_gram1311_leftRows.map Grid.ofRows
private theorem box17503_7_gram1311_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1311_run16 0 0 1 8 (173097215861337) false = box17503_7_gram1311_left := by decide +kernel

private def box17503_7_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1311_run16 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1311_right : Option (Grid 11) := box17503_7_gram1311_rightRows.map Grid.ofRows
private theorem box17503_7_gram1311_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1311_run16 0 0 1 8 (173097215861337) true = box17503_7_gram1311_right := by decide +kernel

private def box17503_7_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1311_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_7_gram1312_run0 : Option (Grid 11) := box17503_7_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1312_run0_eq : (box17503_7_gram1311_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_7_gram1312_run0 := by decide +kernel

private theorem box17503_7_gram1312_run : box17503_7_gram1311_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_7_gram1312_run0 :=
  box17503_7_gram1312_run0_eq

private def box17503_7_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1312_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1312_left : Option (Grid 11) := box17503_7_gram1312_leftRows.map Grid.ofRows
private theorem box17503_7_gram1312_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1312_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1312_left := by decide +kernel

private def box17503_7_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1312_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1312_right : Option (Grid 11) := box17503_7_gram1312_rightRows.map Grid.ofRows
private theorem box17503_7_gram1312_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1312_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1312_right := by decide +kernel

private def box17503_7_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1312_left.bind (run row17503Orientation.signs 8 0x50a1a37191a451a4718387a184a154a1a941a031))).map Grid.toRows)
private def box17503_7_gram1313_run0 : Option (Grid 11) := box17503_7_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1313_run0_eq : (box17503_7_gram1312_left.bind (run row17503Orientation.signs 8 0x50a1a37191a451a4718387a184a154a1a941a031)) = box17503_7_gram1313_run0 := by decide +kernel

private def box17503_7_gram1313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1313_run0.bind (run row17503Orientation.signs 2 0x50a1a371))).map Grid.toRows)
private def box17503_7_gram1313_run8 : Option (Grid 11) := box17503_7_gram1313_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1313_run8_eq : (box17503_7_gram1313_run0.bind (run row17503Orientation.signs 2 0x50a1a371)) = box17503_7_gram1313_run8 := by decide +kernel

private theorem box17503_7_gram1313_run : box17503_7_gram1312_left.bind (run row17503Orientation.signs 10 0x50a1a37191a451a4718387a184a154a1a941a031) = box17503_7_gram1313_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x50a1a37191a451a4718387a184a154a1a941a031 box17503_7_gram1313_run0_eq (box17503_7_gram1313_run8_eq)

private def box17503_7_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1313_run8 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1313_left : Option (Grid 11) := box17503_7_gram1313_leftRows.map Grid.ofRows
private theorem box17503_7_gram1313_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1313_run8 0 0 8 10 (-58271646482077) false = box17503_7_gram1313_left := by decide +kernel

private def box17503_7_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1313_run8 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1313_right : Option (Grid 11) := box17503_7_gram1313_rightRows.map Grid.ofRows
private theorem box17503_7_gram1313_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1313_run8 0 0 8 10 (-58271646482077) true = box17503_7_gram1313_right := by decide +kernel

private def box17503_7_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1313_left.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a851a850a891a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_7_gram1314_run0 : Option (Grid 11) := box17503_7_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run0_eq : (box17503_7_gram1313_left.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a851a850a891a4718387a184a1a981a081)) = box17503_7_gram1314_run0 := by decide +kernel

private def box17503_7_gram1314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run0.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a8))).map Grid.toRows)
private def box17503_7_gram1314_run8 : Option (Grid 11) := box17503_7_gram1314_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run8_eq : (box17503_7_gram1314_run0.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a8)) = box17503_7_gram1314_run8 := by decide +kernel

private def box17503_7_gram1314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run8.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a39543))).map Grid.toRows)
private def box17503_7_gram1314_run16 : Option (Grid 11) := box17503_7_gram1314_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run16_eq : (box17503_7_gram1314_run8.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a39543)) = box17503_7_gram1314_run16 := by decide +kernel

private def box17503_7_gram1314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run16.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a8))).map Grid.toRows)
private def box17503_7_gram1314_run24 : Option (Grid 11) := box17503_7_gram1314_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run24_eq : (box17503_7_gram1314_run16.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a8)) = box17503_7_gram1314_run24 := by decide +kernel

private def box17503_7_gram1314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run24.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a4))).map Grid.toRows)
private def box17503_7_gram1314_run32 : Option (Grid 11) := box17503_7_gram1314_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run32_eq : (box17503_7_gram1314_run24.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a4)) = box17503_7_gram1314_run32 := by decide +kernel

private def box17503_7_gram1314_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run32.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a9419031))).map Grid.toRows)
private def box17503_7_gram1314_run40 : Option (Grid 11) := box17503_7_gram1314_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run40_eq : (box17503_7_gram1314_run32.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a9419031)) = box17503_7_gram1314_run40 := by decide +kernel

private def box17503_7_gram1314_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run40.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a8))).map Grid.toRows)
private def box17503_7_gram1314_run48 : Option (Grid 11) := box17503_7_gram1314_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run48_eq : (box17503_7_gram1314_run40.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a8)) = box17503_7_gram1314_run48 := by decide +kernel

private def box17503_7_gram1314_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run48.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251))).map Grid.toRows)
private def box17503_7_gram1314_run56 : Option (Grid 11) := box17503_7_gram1314_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run56_eq : (box17503_7_gram1314_run48.bind (run row17503Orientation.signs 8 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251)) = box17503_7_gram1314_run56 := by decide +kernel

private def box17503_7_gram1314_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1314_run56.bind (run row17503Orientation.signs 7 0x32919321329091302130321093a8))).map Grid.toRows)
private def box17503_7_gram1314_run64 : Option (Grid 11) := box17503_7_gram1314_run64Rows.map Grid.ofRows
private theorem box17503_7_gram1314_run64_eq : (box17503_7_gram1314_run56.bind (run row17503Orientation.signs 7 0x32919321329091302130321093a8)) = box17503_7_gram1314_run64 := by decide +kernel

private theorem box17503_7_gram1314_run : box17503_7_gram1313_left.bind (run row17503Orientation.signs 71 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a851a850a891a4718387a184a1a981a081) = box17503_7_gram1314_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a851a850a891a4718387a184a1a981a081 box17503_7_gram1314_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a8 box17503_7_gram1314_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a39543 box17503_7_gram1314_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a8 box17503_7_gram1314_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a4 box17503_7_gram1314_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a9419031 box17503_7_gram1314_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a8 box17503_7_gram1314_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251 box17503_7_gram1314_run56_eq (box17503_7_gram1314_run64_eq))))))))

def box17503_7_gram1314 : Tree 11 := .close 71 0x32919321329091302130321093a832a8829591a482a3a293905292a1a251a941903191802130321095a893a832a882a582959052a3719271a251a94190312130321097a895a893a8329591a451a492a3718354a1a251a9412150321095a893a853a891a8a98591a451a487a3954354a14381a371a941215093a853a891a851a850a891a4718387a184a1a981a081
private theorem box17503_7_gram1314_checked : box17503_7_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1313_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1314_run (by decide +kernel)

private def box17503_7_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1313_right.bind (run row17503Orientation.signs 8 0x87a3a25184a551a454a193a851a4954354a14381a94193a853a891a851a8))).map Grid.toRows)
private def box17503_7_gram1315_run0 : Option (Grid 11) := box17503_7_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1315_run0_eq : (box17503_7_gram1313_right.bind (run row17503Orientation.signs 8 0x87a3a25184a551a454a193a851a4954354a14381a94193a853a891a851a8)) = box17503_7_gram1315_run0 := by decide +kernel

private def box17503_7_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1315_run0.bind (run row17503Orientation.signs 7 0x87a3a25184a551a454a193a851a4))).map Grid.toRows)
private def box17503_7_gram1315_run8 : Option (Grid 11) := box17503_7_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1315_run8_eq : (box17503_7_gram1315_run0.bind (run row17503Orientation.signs 7 0x87a3a25184a551a454a193a851a4)) = box17503_7_gram1315_run8 := by decide +kernel

private theorem box17503_7_gram1315_run : box17503_7_gram1313_right.bind (run row17503Orientation.signs 15 0x87a3a25184a551a454a193a851a4954354a14381a94193a853a891a851a8) = box17503_7_gram1315_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x87a3a25184a551a454a193a851a4954354a14381a94193a853a891a851a8 box17503_7_gram1315_run0_eq (box17503_7_gram1315_run8_eq)

private def box17503_7_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1315_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1315_left : Option (Grid 11) := box17503_7_gram1315_leftRows.map Grid.ofRows
private theorem box17503_7_gram1315_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1315_run8 0 0 1 8 (160817496562848) false = box17503_7_gram1315_left := by decide +kernel

private def box17503_7_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1315_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1315_right : Option (Grid 11) := box17503_7_gram1315_rightRows.map Grid.ofRows
private theorem box17503_7_gram1315_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1315_run8 0 0 1 8 (160817496562848) true = box17503_7_gram1315_right := by decide +kernel

private def box17503_7_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1315_left.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a37183a083a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1316_run0 : Option (Grid 11) := box17503_7_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1316_run0_eq : (box17503_7_gram1315_left.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a37183a083a94384a1a3814381a0818031)) = box17503_7_gram1316_run0 := by decide +kernel

private def box17503_7_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1316_run0.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a3))).map Grid.toRows)
private def box17503_7_gram1316_run8 : Option (Grid 11) := box17503_7_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1316_run8_eq : (box17503_7_gram1316_run0.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a3)) = box17503_7_gram1316_run8 := by decide +kernel

private def box17503_7_gram1316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1316_run8.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031))).map Grid.toRows)
private def box17503_7_gram1316_run16 : Option (Grid 11) := box17503_7_gram1316_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1316_run16_eq : (box17503_7_gram1316_run8.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031)) = box17503_7_gram1316_run16 := by decide +kernel

private def box17503_7_gram1316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1316_run16.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a58295))).map Grid.toRows)
private def box17503_7_gram1316_run24 : Option (Grid 11) := box17503_7_gram1316_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1316_run24_eq : (box17503_7_gram1316_run16.bind (run row17503Orientation.signs 8 0xa932a291a92192a0a28091802130321032a8a09882a58295)) = box17503_7_gram1316_run24 := by decide +kernel

private def box17503_7_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1316_run24.bind (run row17503Orientation.signs 4 0xa932a291a92192a0))).map Grid.toRows)
private def box17503_7_gram1316_run32 : Option (Grid 11) := box17503_7_gram1316_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1316_run32_eq : (box17503_7_gram1316_run24.bind (run row17503Orientation.signs 4 0xa932a291a92192a0)) = box17503_7_gram1316_run32 := by decide +kernel

private theorem box17503_7_gram1316_run : box17503_7_gram1315_left.bind (run row17503Orientation.signs 36 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a37183a083a94384a1a3814381a0818031) = box17503_7_gram1316_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a37183a083a94384a1a3814381a0818031 box17503_7_gram1316_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a3 box17503_7_gram1316_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031 box17503_7_gram1316_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a291a92192a0a28091802130321032a8a09882a58295 box17503_7_gram1316_run24_eq (box17503_7_gram1316_run32_eq))))

def box17503_7_gram1316 : Tree 11 := .close 36 0xa932a291a92192a0a28091802130321032a8a09882a5829592a3a293a943905243819271a2519031215097a895a893a851a850a891a492a37183a083a94384a1a3814381a0818031
private theorem box17503_7_gram1316_checked : box17503_7_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1315_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1316_run (by decide +kernel)

private def box17503_7_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1315_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1317_run0 : Option (Grid 11) := box17503_7_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1317_run0_eq : (box17503_7_gram1315_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031)) = box17503_7_gram1317_run0 := by decide +kernel

private def box17503_7_gram1317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1317_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a8))).map Grid.toRows)
private def box17503_7_gram1317_run8 : Option (Grid 11) := box17503_7_gram1317_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1317_run8_eq : (box17503_7_gram1317_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a8)) = box17503_7_gram1317_run8 := by decide +kernel

private def box17503_7_gram1317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1317_run8.bind (run row17503Orientation.signs 5 0x321032a882a521a551a4))).map Grid.toRows)
private def box17503_7_gram1317_run16 : Option (Grid 11) := box17503_7_gram1317_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1317_run16_eq : (box17503_7_gram1317_run8.bind (run row17503Orientation.signs 5 0x321032a882a521a551a4)) = box17503_7_gram1317_run16 := by decide +kernel

private theorem box17503_7_gram1317_run : box17503_7_gram1315_right.bind (run row17503Orientation.signs 21 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031) = box17503_7_gram1317_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031 box17503_7_gram1317_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a882a521a551a4a293a94354a14381a251215093a851a8 box17503_7_gram1317_run8_eq (box17503_7_gram1317_run16_eq))

def box17503_7_gram1317 : Tree 11 := .close 21 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031
private theorem box17503_7_gram1317_checked : box17503_7_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1315_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1317_run (by decide +kernel)

def box17503_7_gram1315 : Tree 11 := .split 15 0x87a3a25184a551a454a193a851a4954354a14381a94193a853a891a851a8 1 8 (160817496562848) box17503_7_gram1316 box17503_7_gram1317
private theorem box17503_7_gram1315_checked : box17503_7_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1313_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1315_run box17503_7_gram1315_left_eq box17503_7_gram1315_right_eq box17503_7_gram1316_checked box17503_7_gram1317_checked

def box17503_7_gram1313 : Tree 11 := .split 10 0x50a1a37191a451a4718387a184a154a1a941a031 8 10 (-58271646482077) box17503_7_gram1314 box17503_7_gram1315
private theorem box17503_7_gram1313_checked : box17503_7_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1312_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1313_run box17503_7_gram1313_left_eq box17503_7_gram1313_right_eq box17503_7_gram1314_checked box17503_7_gram1315_checked

private def box17503_7_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1312_right.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a487a184a154a150a140a1a081a941a031))).map Grid.toRows)
private def box17503_7_gram1318_run0 : Option (Grid 11) := box17503_7_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run0_eq : (box17503_7_gram1312_right.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a487a184a154a150a140a1a081a941a031)) = box17503_7_gram1318_run0 := by decide +kernel

private def box17503_7_gram1318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1318_run0.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a4))).map Grid.toRows)
private def box17503_7_gram1318_run8 : Option (Grid 11) := box17503_7_gram1318_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run8_eq : (box17503_7_gram1318_run0.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a4)) = box17503_7_gram1318_run8 := by decide +kernel

private def box17503_7_gram1318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1318_run8.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a941))).map Grid.toRows)
private def box17503_7_gram1318_run16 : Option (Grid 11) := box17503_7_gram1318_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run16_eq : (box17503_7_gram1318_run8.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a941)) = box17503_7_gram1318_run16 := by decide +kernel

private def box17503_7_gram1318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1318_run16.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a4))).map Grid.toRows)
private def box17503_7_gram1318_run24 : Option (Grid 11) := box17503_7_gram1318_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run24_eq : (box17503_7_gram1318_run16.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a4)) = box17503_7_gram1318_run24 := by decide +kernel

private def box17503_7_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1318_run24.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a8))).map Grid.toRows)
private def box17503_7_gram1318_run32 : Option (Grid 11) := box17503_7_gram1318_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run32_eq : (box17503_7_gram1318_run24.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a8)) = box17503_7_gram1318_run32 := by decide +kernel

private def box17503_7_gram1318_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1318_run32.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a9439052))).map Grid.toRows)
private def box17503_7_gram1318_run40 : Option (Grid 11) := box17503_7_gram1318_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run40_eq : (box17503_7_gram1318_run32.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a9439052)) = box17503_7_gram1318_run40 := by decide +kernel

private def box17503_7_gram1318_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1318_run40.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a943438142518490))).map Grid.toRows)
private def box17503_7_gram1318_run48 : Option (Grid 11) := box17503_7_gram1318_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run48_eq : (box17503_7_gram1318_run40.bind (run row17503Orientation.signs 8 0x4280824042308420429682a532a592a3a293a943438142518490)) = box17503_7_gram1318_run48 := by decide +kernel

private def box17503_7_gram1318_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1318_run48.bind (run row17503Orientation.signs 5 0x42808240423084204296))).map Grid.toRows)
private def box17503_7_gram1318_run56 : Option (Grid 11) := box17503_7_gram1318_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1318_run56_eq : (box17503_7_gram1318_run48.bind (run row17503Orientation.signs 5 0x42808240423084204296)) = box17503_7_gram1318_run56 := by decide +kernel

private theorem box17503_7_gram1318_run : box17503_7_gram1312_right.bind (run row17503Orientation.signs 61 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a487a184a154a150a140a1a081a941a031) = box17503_7_gram1318_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a487a184a154a150a140a1a081a941a031 box17503_7_gram1318_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a4 box17503_7_gram1318_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a941 box17503_7_gram1318_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a4 box17503_7_gram1318_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a8 box17503_7_gram1318_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a9439052 box17503_7_gram1318_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x4280824042308420429682a532a592a3a293a943438142518490 box17503_7_gram1318_run48_eq (box17503_7_gram1318_run56_eq)))))))

def box17503_7_gram1318 : Tree 11 := .close 61 0x4280824042308420429682a532a592a3a293a9434381425184906480321064a993a884a354a3a943905243819271a251725192319031215097a895a875a893a853a8519886a791a451a495a384a37183605254a193814381a9418410a31053a891a851a850a891a451a487a184a154a150a140a1a081a941a031
private theorem box17503_7_gram1318_checked : box17503_7_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1312_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1318_run (by decide +kernel)

def box17503_7_gram1312 : Tree 11 := .split 2 0xa0818031 1 10 (184985290096838) box17503_7_gram1313 box17503_7_gram1318
private theorem box17503_7_gram1312_checked : box17503_7_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1311_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1312_run box17503_7_gram1312_left_eq box17503_7_gram1312_right_eq box17503_7_gram1313_checked box17503_7_gram1318_checked

private def box17503_7_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1311_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a850a8a19891a4a981a381a08150818031))).map Grid.toRows)
private def box17503_7_gram1319_run0 : Option (Grid 11) := box17503_7_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1319_run0_eq : (box17503_7_gram1311_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a850a8a19891a4a981a381a08150818031)) = box17503_7_gram1319_run0 := by decide +kernel

private def box17503_7_gram1319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1319_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a8))).map Grid.toRows)
private def box17503_7_gram1319_run8 : Option (Grid 11) := box17503_7_gram1319_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1319_run8_eq : (box17503_7_gram1319_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a8)) = box17503_7_gram1319_run8 := by decide +kernel

private def box17503_7_gram1319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1319_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a34391))).map Grid.toRows)
private def box17503_7_gram1319_run16 : Option (Grid 11) := box17503_7_gram1319_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1319_run16_eq : (box17503_7_gram1319_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a34391)) = box17503_7_gram1319_run16 := by decide +kernel

private def box17503_7_gram1319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1319_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a8))).map Grid.toRows)
private def box17503_7_gram1319_run24 : Option (Grid 11) := box17503_7_gram1319_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1319_run24_eq : (box17503_7_gram1319_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a8)) = box17503_7_gram1319_run24 := by decide +kernel

private def box17503_7_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1319_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293))).map Grid.toRows)
private def box17503_7_gram1319_run32 : Option (Grid 11) := box17503_7_gram1319_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1319_run32_eq : (box17503_7_gram1319_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a15454a3a293)) = box17503_7_gram1319_run32 := by decide +kernel

private theorem box17503_7_gram1319_run : box17503_7_gram1311_right.bind (run row17503Orientation.signs 40 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a850a8a19891a4a981a381a08150818031) = box17503_7_gram1319_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a850a8a19891a4a981a381a08150818031 box17503_7_gram1319_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a8 box17503_7_gram1319_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a34391 box17503_7_gram1319_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a8 box17503_7_gram1319_run24_eq (box17503_7_gram1319_run32_eq))))

def box17503_7_gram1319 : Tree 11 := .close 40 0x321032a882a521a551a4a15454a3a293a9434351a25182512150a310321093a853a850a8a198519891a451a454a343919381a941a0312150a31053a891a851a850a8a19891a4a981a381a08150818031
private theorem box17503_7_gram1319_checked : box17503_7_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1311_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1319_run (by decide +kernel)

def box17503_7_gram1311 : Tree 11 := .split 19 0x51a454a151a454a191a451a454a1a94191a451a454a1a94191a451a4a941519891a4a94191a8 1 8 (173097215861337) box17503_7_gram1312 box17503_7_gram1319
private theorem box17503_7_gram1311_checked : box17503_7_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1307_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1311_run box17503_7_gram1311_left_eq box17503_7_gram1311_right_eq box17503_7_gram1312_checked box17503_7_gram1319_checked

def box17503_7_gram1307 : Tree 11 := .split 1 0xa371 8 10 (-70943010843553) box17503_7_gram1308 box17503_7_gram1311
theorem box17503_7_gram1307_checked : box17503_7_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1263_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1307_run box17503_7_gram1307_left_eq box17503_7_gram1307_right_eq box17503_7_gram1308_checked box17503_7_gram1311_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
